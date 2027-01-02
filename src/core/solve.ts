/*
 * solve: the solutions of an equation or an inequality in one unknown,
 * among the values the unknown can take.
 *
 *   - x := 42          the value is tested: {42} or ∅
 *   - x ∈ {1, 2}       each element is tested, exactly
 *   - x ∈ ℝ, ℤ, ℕ…     a polynomial (in)equation is solved by Giac; each root
 *                      is checked by substitution, then kept only if it lies in
 *                      the number set and satisfies the hypotheses on x
 *                      (Assume x > 0 removes the negative roots)
 *
 * An inequality is solved on ℝ with a sign table: the real roots (and the
 * numbers the hypotheses compare x with) cut ℝ into intervals, and one exact
 * test value per interval gives the sign there.
 *
 * Only exact solutions are given: when Giac has no exact roots (degree 5…),
 * solve refuses, and approx() gives decimal values.
 */
import { approximateNumber, exactRoots, factoredOverQ, fractionOf, isRealValue, polynomialIn, roundExact } from '../cas/giac';
import { decide as decideExactly } from './deciders';
import { normalizeRealSet } from './setcompare';
import { enclose } from './intervals';
import { boundsOf, solveTrig } from './trig';
import { boundFromEquation, certifiedRoots, NSolveError, type Root } from './nsolve';
import { isInfinite, type Interval } from './periodic';
import { compareByBounds } from './intervals';
import { realRoots, type IsolatedRoot, type Q } from './realroots';
import type { Fact, KB, Proof } from './kb';
import type { Answer } from './prover';
import { canonical, fold, isPolynomial, key, op, show, symbolsOf, type Term } from './terms';

export class SolveError extends Error {}

const INTERVAL_OPS = ['icc', 'ioo', 'ico', 'ioc'];

/**
 * approx applied to a set: each element and each finite bound replaced by its
 * decimal value with `digits` significant digits; ∓∞, ℝ, ℤ… are kept.
 * Like approx(π), the result is another set, made of exact decimals.
 * Throws if an element is not a closed real expression.
 */
export async function approximateSet(t: Term, digits: number): Promise<Term> {
  if (t.t !== 'op' || t.op === 'inf' || (t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf')) return t;
  const number = (e: Term): Promise<Term> => approximateNumber(e, digits); // a + b·ⅈ for a complex number
  if (t.op === 'finite') return op('finite', ...(await Promise.all(t.args.map(number))));
  if (INTERVAL_OPS.includes(t.op)) {
    const isInf = (b: Term) => b.t === 'op' && (b.op === 'inf' || (b.op === 'neg' && b.args[0].t === 'op' && b.args[0].op === 'inf'));
    return op(t.op, ...(await Promise.all(t.args.map((b) => (isInf(b) ? b : number(b))))));
  }
  if (['union', 'inter', 'setminus'].includes(t.op)) return op(t.op, ...(await Promise.all(t.args.map((a) => approximateSet(a, digits)))));
  return t;
}

/** Whether a set has a bound or an element that is not a plain number: √5, π… */
function hasIrrational(t: Term): boolean {
  if (t.t !== 'op') return false;
  if (t.op === 'finite' || INTERVAL_OPS.includes(t.op)) {
    return t.args.some((b) => b.t !== 'num' && !(b.t === 'op' && (b.op === 'inf' || b.op === 'neg' && b.args[0].t === 'op' && b.args[0].op === 'inf')));
  }
  return t.args.some(hasIrrational);
}

/** "≈ ]-∞, -1.618[ ∪ ]0.618, +∞[", for a result with irrational values; null if none, or not real. */
export async function approximationOf(set: Term): Promise<string | null> {
  if (!hasIrrational(set)) return null;
  // A family of solutions (2πℤ + π/6, ]π/6, 5π/6[ + 2πℤ) is read better exactly.
  const family = (t: Term): boolean => t.t === 'op' && (t.op === 'affset' || t.op === 'periodic' || t.args.some(family));
  if (family(set)) return null;
  try {
    return `≈ ${show(await approximateSet(set, 4))}`;
  } catch {
    return null; // a value Giac cannot evaluate
  }
}

export interface SolveContext {
  kb: KB;
  /** Decides a closed proposition with every step of the engine (Giac included). */
  decide(p: Term): Promise<Answer>;
}

export interface Solutions {
  /** The set of solutions, as a term: {−2, 2}, ]1, +∞[, ℝ ∖ {1}, ∅… */
  set: Term;
  /** How it was found, to print under the result. */
  proof: Proof;
}

const RANK: Record<string, number> = { N: 0, Z: 1, Q: 2, R: 3, C: 4 };
const NAMES = ['N', 'Z', 'Q', 'R', 'C'] as const;
const SYMBOL: Record<string, string> = { N: 'ℕ', Z: 'ℤ', Q: 'ℚ', R: 'ℝ', C: 'ℂ' };

const n = (p: bigint, q = 1n): Term => fold({ t: 'num', p, q });
const ZERO = n(0n);
const TWO = n(2n);
const INF: Term = op('inf');
const MINUS_INF: Term = op('neg', INF);

function subst(t: Term, x: string, v: Term): Term {
  if (t.t === 'sym') return t.name === x ? v : t;
  if (t.t === 'op') return { t: 'op', op: t.op, args: t.args.map((a) => subst(a, x, v)) };
  return t;
}

/** 0 ≤ m is written m ≥ 0. */
function readable(t: Term): Term {
  if (t.t === 'op' && (t.op === 'lt' || t.op === 'le') && t.args[0].t === 'num' && t.args[1].t !== 'num') {
    return op(t.op === 'lt' ? 'gt' : 'ge', t.args[1], t.args[0]);
  }
  return t;
}

const note = (text: string, label: string, children: Proof[] = []): Proof =>
  ({ prop: ZERO, text, kind: 'decider', label, children });

/**
 * Solves `prop` for x. `shown` is the proposition as the user wrote it, for the explanation.
 * `digits`: nsolve, certified decimal solutions with that many significant digits.
 */
export async function solve(ctx: SolveContext, prop: Term, shown: Term, x: string, value: Term | null, digits?: number): Promise<Solutions> {
  if (digits !== undefined) {
    // nsolve where solve is exact already (a value, a finite set): the exact result, approximated.
    const exactFirst = value !== null || hasFiniteDomain(ctx, x);
    if (!exactFirst) return solveNumerically(ctx, prop, shown, x, digits);
    const r = await solve(ctx, prop, shown, x, value);
    const set = await approximateSet(r.set, digits);
    return { set, proof: { ...r.proof, text: `${x} ∈ ${show(set)}` } };
  }
  const X: Term = { t: 'sym', name: x };
  // x := 42: the value is tested.
  if (value) {
    const a = await ctx.decide(prop);
    if (a.value !== 'True' && a.value !== 'False') throw new SolveError(`solve: cannot decide whether ${x} = ${show(value)} is a solution`);
    const set = a.value === 'True' ? op('finite', value) : op('finite');
    const why = a.proof ? [a.proof] : [];
    return { set, proof: note(`${x} ∈ ${show(set)}`, `${x} = ${show(value)} ${a.value === 'True' ? 'is' : 'is not'} a solution`, why) };
  }
  const memberships = [...ctx.kb.facts.values()].filter((f) => f.prop.t === 'op' && f.prop.op === 'in' && key(f.prop.args[0]) === x);
  // x ∈ {1, 2}: each element is tested.
  const finite = memberships.find((f) => (f.prop as { args: Term[] }).args[1].t === 'op' && ((f.prop as { args: Term[] }).args[1] as { op: string }).op === 'finite');
  if (finite) return solveInFinite(ctx, prop, shown, x, finite);
  // x ∈ ℝ (ℕ, ℤ, ℚ, ℂ): the smallest number set x is known to belong to.
  let rank = -1;
  for (const f of memberships) {
    const s = (f.prop as { args: Term[] }).args[1];
    if (s.t === 'set' && s.name in RANK && (rank < 0 || RANK[s.name] < rank)) rank = RANK[s.name];
    // x ∈ [a, b[: a real number, whose bounds are hypotheses (a ≤ x, x < b) that restrict the solutions.
    if (s.t === 'op' && INTERVAL_OPS.includes(s.op) && (rank < 0 || RANK.R < rank)) rank = RANK.R;
  }
  if (rank < 0) throw new SolveError(`solve: ${x} must belong to a number set (ℕ, ℤ, ℚ, ℝ, ℂ) or to a finite set`);
  return solveInNumbers(ctx, prop, shown, X, rank);
}

/**
 * An equation reduced to a simpler one, on ℝ: c·g(u) + d = e with c, d, e constant
 * becomes g(u) = (e - d)/c, then ln(u) = k ⇔ u = ⅇ^k, exp(u) = k ⇔ u = ln(k)
 * (none if k ≤ 0), √u = k ⇔ u = k² (none if k < 0); a product equal to 0 loses
 * its factors that never vanish (exp, a nonzero number) and is split into its
 * factors. The simpler equation is solved again. Null when none applies.
 */
async function solveByInverse(ctx: SolveContext, left: Term, right: Term, shown: Term, x: string): Promise<Solutions | null> {
  const has = (t: Term) => symbolsOf(t).has(x);
  let [l, r] = has(left) ? [left, right] : [right, left];
  if (has(r) || !has(l)) return null;
  const steps: Proof[] = [];
  const rewrite = (to: Term, label: string) => {
    steps.push(note(`${show(l)} = ${show(r)} ⇔ ${show(to)}`, label));
  };
  // c·g + d = e: g = (e - d)/c.
  for (let k = 0; k < 8; k++) {
    if (l.t !== 'op') break;
    const [a, b] = l.args;
    if ((l.op === 'add' || l.op === 'sub') && !has(b)) { const nr = fold(op(l.op === 'add' ? 'sub' : 'add', r, b)); rewrite(op('eq', a, nr), 'Rearranged'); [l, r] = [a, nr]; continue; }
    if (l.op === 'add' && !has(a)) { const nr = fold(op('sub', r, a)); rewrite(op('eq', b, nr), 'Rearranged'); [l, r] = [b, nr]; continue; }
    if (l.op === 'sub' && !has(a)) { const nr = fold(op('sub', a, r)); rewrite(op('eq', b, nr), 'Rearranged'); [l, r] = [b, nr]; continue; }
    if (l.op === 'neg') { const nr = fold(op('neg', r)); rewrite(op('eq', a, nr), 'Rearranged'); [l, r] = [a, nr]; continue; }
    if ((l.op === 'mul' || l.op === 'jmul') && !has(a) && a.t === 'num' && a.p !== 0n) { const nr = fold(op('div', r, a)); rewrite(op('eq', b, nr), 'Both sides divided by a nonzero number'); [l, r] = [b, nr]; continue; }
    if (l.op === 'div' && !has(b) && b.t === 'num' && b.p !== 0n) { const nr = fold(op('mul', r, b)); rewrite(op('eq', a, nr), 'Both sides multiplied by a nonzero number'); [l, r] = [a, nr]; continue; }
    break;
  }
  const again = async (eq: Term, label: string): Promise<Solutions> => {
    rewrite(eq, label);
    const [el, er] = (eq as Extract<Term, { t: 'op' }>).args;
    const inner = (await solveByInverse(ctx, el, er, eq, x)) ?? (await solve(ctx, eq, eq, x, null));
    return { set: inner.set, proof: note(`${x} ∈ ${show(inner.set)}`, `Solutions in ℝ of ${show(shown)}`, [...steps, inner.proof]) };
  };
  const none = (why: string): Solutions => {
    steps.push(note(`${show(l)} = ${show(r)} has no solution`, why));
    return { set: op('finite'), proof: note(`${x} ∈ ∅`, `Solutions in ℝ of ${show(shown)}`, steps) };
  };
  // x alone: its value (a closed number such as ⅇ^(1/2) or ln(3)/2), ⅇ^0, ln(1)… written simply.
  if (l.t === 'sym' && l.name === x) {
    r = tidy(r);
    return { set: op('finite', r), proof: note(`${x} ∈ {${show(r)}}`, `Solutions in ℝ of ${show(shown)}`, steps) };
  }
  if (l.t !== 'op') return null;
  const sign = async (t: Term): Promise<number | null> => {
    const c = compareByBounds(t, { t: 'num', p: 0n, q: 1n });
    if (c !== null) return c;
    if (t.t === 'num') return t.p === 0n ? 0 : t.p > 0n ? 1 : -1;
    return null;
  };
  const u = l.args[0];
  if (l.op === 'fn:ln') return again(op('eq', u, fold(op('pow', op('euler'), r))), 'Inverse of ln: ln(u) = k ⇔ u = ⅇ^k');
  if (l.op === 'fn:exp' || (l.op === 'pow' && l.args[0].t === 'op' && l.args[0].op === 'euler')) {
    const v = l.op === 'fn:exp' ? u : l.args[1];
    const s = await sign(r);
    if (s === null) return null;
    if (s <= 0) return none(`ⅇ^u > 0 for every u, and ${show(r)} ≤ 0`);
    return again(op('eq', v, fold(op('fn:ln', r))), 'Inverse of exp: ⅇ^u = k ⇔ u = ln(k), for k > 0');
  }
  if (l.op === 'fn:sqrt') {
    const s = await sign(r);
    if (s === null) return null;
    if (s < 0) return none(`√u ≥ 0, and ${show(r)} < 0`);
    return again(op('eq', u, fold(op('pow', r, { t: 'num', p: 2n, q: 1n }))), 'Inverse of √: √u = k ⇔ u = k², for k ≥ 0');
  }
  // A product equal to 0: its factors that never vanish set aside, each other factor equal to 0.
  if ((l.op === 'mul' || l.op === 'jmul') && r.t === 'num' && r.p === 0n) {
    const factors: Term[] = [];
    const flat = (t: Term) => { if (t.t === 'op' && (t.op === 'mul' || t.op === 'jmul')) t.args.forEach(flat); else factors.push(t); };
    flat(l);
    const never = (t: Term) => !has(t) ? t.t === 'num' && t.p !== 0n : (t.t === 'op' && (t.op === 'fn:exp' || (t.op === 'pow' && t.args[0].t === 'op' && t.args[0].op === 'euler')));
    const kept = factors.filter((f) => !never(f));
    if (kept.length === factors.length || kept.some((f) => !has(f))) return null;
    const dropped = factors.filter(never);
    steps.push(note(`${show(l)} = 0 ⇔ ${kept.map((f) => `${show(f)} = 0`).join(' ∨ ')}`, `Zero product rule; ${dropped.map(show).join(', ')} ${dropped.length > 1 ? 'do' : 'does'} not vanish`));
    let set: Term = op('finite');
    const children: Proof[] = [];
    for (const f of kept) {
      const inner = await solve(ctx, op('eq', f, { t: 'num', p: 0n, q: 1n }), op('eq', f, { t: 'num', p: 0n, q: 1n }), x, null);
      children.push(inner.proof);
      const both = [set, inner.set];
      set = both.every((t) => t.t === 'op' && t.op === 'finite')
        ? op('finite', ...both.flatMap((t) => (t as Extract<Term, { t: 'op' }>).args).filter((e, i, all) => all.findIndex((g) => key(g) === key(e)) === i))
        : op('union', set, inner.set);
    }
    return { set, proof: note(`${x} ∈ ${show(set)}`, `Solutions in ℝ of ${show(shown)}`, [...steps, ...children]) };
  }
  return null;
}

/** ⅇ^0 = 1, ⅇ^1 = ⅇ, ln(1) = 0, ln(ⅇ) = 1, inside a number. */
function tidy(t: Term): Term {
  if (t.t !== 'op') return t;
  const args = t.args.map(tidy);
  const u = fold({ ...t, args });
  if (u.t !== 'op') return u;
  const [a, b] = u.args;
  if (u.op === 'pow' && a.t === 'op' && a.op === 'euler' && b.t === 'num') {
    if (b.p === 0n) return { t: 'num', p: 1n, q: 1n };
    if (b.p === b.q) return a;
  }
  if (u.op === 'fn:ln' && a.t === 'num' && a.p === 1n && a.q === 1n) return { t: 'num', p: 0n, q: 1n };
  if (u.op === 'fn:ln' && a.t === 'op' && a.op === 'euler') return { t: 'num', p: 1n, q: 1n };
  if (u.op === 'fn:ln' && a.t === 'op' && a.op === 'pow' && a.args[0].t === 'op' && a.args[0].op === 'euler') return a.args[1];
  return u;
}

function hasFiniteDomain(ctx: SolveContext, x: string): boolean {
  return [...ctx.kb.facts.values()].some((f) => f.prop.t === 'op' && f.prop.op === 'in' && key(f.prop.args[0]) === x
    && f.prop.args[1].t === 'op' && f.prop.args[1].op === 'finite');
}

async function solveInFinite(ctx: SolveContext, prop: Term, shown: Term, x: string, fact: Fact): Promise<Solutions> {
  const elements = ((fact.prop as { args: Term[] }).args[1] as { args: Term[] }).args;
  const kept: Term[] = [];
  const steps: Proof[] = [];
  for (const e of elements) {
    const a = await ctx.decide(subst(prop, x, e));
    if (a.value !== 'True' && a.value !== 'False') throw new SolveError(`solve: cannot decide whether ${x} = ${show(e)} is a solution`);
    if (a.value === 'True') kept.push(e);
    const tested = subst(shown, x, e);
    steps.push(note(`${x} = ${show(e)}: ${show(tested)} is ${a.value === 'True' ? 'true' : 'false'}`, a.proof ? a.proof.label : 'Exact computation'));
  }
  const set = op('finite', ...kept);
  const domain = (fact.prop as { args: Term[] }).args[1];
  return { set, proof: note(`${x} ∈ ${show(set)}`, `Solutions in ${show(domain)}, each element tested`, [fact.proof, ...steps]) };
}


/**
 * The intersection of intervals (ℝ, ∅) with ends such as ⅇ or ln(3), which
 * normalizeRealSet does not compare: the greater lower end, the smaller upper
 * end. Null for anything else, or ends that cannot be compared.
 */
function meet(t: Term): Term | null {
  type I = { lo: Term | null; loClosed: boolean; hi: Term | null; hiClosed: boolean } | 'empty';
  const isInf = (e: Term) => e.t === 'op' && (e.op === 'inf' || (e.op === 'neg' && e.args[0].t === 'op' && e.args[0].op === 'inf'));
  const read = (u: Term): I | null => {
    if (u.t === 'set' && u.name === 'R') return { lo: null, loClosed: false, hi: null, hiClosed: false };
    if (u.t === 'op' && u.op === 'finite' && !u.args.length) return 'empty';
    if (u.t === 'op' && u.op === 'inter') {
      let acc: I | null = read(u.args[0]);
      for (const v of u.args.slice(1)) {
        const w = read(v);
        if (!acc || !w) return null;
        if (acc === 'empty' || w === 'empty') { acc = 'empty'; continue; }
        const cmp = (a: Term, b: Term) => compareByBounds(a, b);
        let lo = acc.lo, loClosed = acc.loClosed, hi = acc.hi, hiClosed = acc.hiClosed;
        if (w.lo) {
          const c = lo ? cmp(w.lo, lo) : 1;
          if (c === null) return null;
          if (c > 0) [lo, loClosed] = [w.lo, w.loClosed]; else if (c === 0) loClosed = loClosed && w.loClosed;
        }
        if (w.hi) {
          const c = hi ? cmp(w.hi, hi) : -1;
          if (c === null) return null;
          if (c < 0) [hi, hiClosed] = [w.hi, w.hiClosed]; else if (c === 0) hiClosed = hiClosed && w.hiClosed;
        }
        if (lo && hi) {
          const c = cmp(lo, hi);
          if (c === null) return null;
          if (c > 0 || (c === 0 && !(loClosed && hiClosed))) { acc = 'empty'; continue; }
        }
        acc = { lo, loClosed, hi, hiClosed };
      }
      return acc;
    }
    if (u.t === 'op' && INTERVAL_OPS.includes(u.op)) {
      const [a, b] = u.args;
      return { lo: isInf(a) ? null : a, loClosed: u.op === 'icc' || u.op === 'ico', hi: isInf(b) ? null : b, hiClosed: u.op === 'icc' || u.op === 'ioc' };
    }
    return null;
  };
  const r = read(t);
  if (!r) return null;
  if (r === 'empty') return op('finite');
  if (!r.lo && !r.hi) return { t: 'set', name: 'R' };
  if (r.lo && r.hi && compareByBounds(r.lo, r.hi) === 0) return op('finite', r.lo);
  const o = r.loClosed ? (r.hiClosed ? 'icc' : 'ico') : r.hiClosed ? 'ioc' : 'ioo';
  return op(o, r.lo ?? op('neg', op('inf')), r.hi ?? op('inf'));
}

type Rel = 'lt' | 'le' | 'gt' | 'ge';
const REL_TEXT: Record<Rel, string> = { lt: '<', le: '≤', gt: '>', ge: '≥' };
const FLIP: Record<Rel, Rel> = { lt: 'gt', le: 'ge', gt: 'lt', ge: 'le' };

/**
 * An inequality u ⋚ k with exp, ln or √ around x, solved by their inverses
 * (all three are increasing): ⅇ^u < k ⇔ u < ln(k) for k > 0, and never for
 * k ≤ 0; ln(u) < k ⇔ 0 < u < ⅇ^k; √u < k ⇔ 0 ≤ u < k² for k > 0… The
 * conditions found are solved in turn (the same way, or as polynomial or
 * rational inequalities), and their solutions intersected. Null when none of
 * these applies.
 */
async function solveInequalityByInverse(ctx: SolveContext, rel0: Rel, left: Term, right: Term, shown: Term, x: string): Promise<Solutions | null> {
  const has = (t: Term) => symbolsOf(t).has(x);
  let [l, r, rel] = has(left) ? [left, right, rel0] : [right, left, FLIP[rel0]];
  if (has(r) || !has(l)) return null;
  const steps: Proof[] = [];
  const text = (a: Term, b: Term, q: Rel) => `${show(a)} ${REL_TEXT[q]} ${show(b)}`;
  const rewrite = (to: string, label: string) => steps.push(note(`${text(l, r, rel)} ⇔ ${to}`, label));
  const sign = (t: Term): number | null => {
    const c = compareByBounds(t, ZERO);
    if (c !== null) return c;
    return t.t === 'num' ? (t.p === 0n ? 0 : t.p > 0n ? 1 : -1) : null;
  };
  // c·u + d ⋚ e: u ⋚ (e - d)/c, the direction turned over by a negative c.
  for (let k = 0; k < 8; k++) {
    if (l.t !== 'op') break;
    const [a, b] = l.args;
    const move = (nl: Term, nr: Term, nrel: Rel, label: string) => { rewrite(text(nl, nr, nrel), label); [l, r, rel] = [nl, nr, nrel]; };
    if ((l.op === 'add' || l.op === 'sub') && !has(b)) { move(a, fold(op(l.op === 'add' ? 'sub' : 'add', r, b)), rel, 'Rearranged'); continue; }
    if (l.op === 'add' && !has(a)) { move(b, fold(op('sub', r, a)), rel, 'Rearranged'); continue; }
    if (l.op === 'sub' && !has(a)) { move(b, fold(op('sub', a, r)), FLIP[rel], 'Rearranged'); continue; }
    if (l.op === 'neg') { move(a, fold(op('neg', r)), FLIP[rel], 'Both sides multiplied by -1: the direction turns over'); continue; }
    if ((l.op === 'mul' || l.op === 'jmul') && !has(a) && a.t === 'num' && a.p !== 0n) {
      move(b, fold(op('div', r, a)), a.p > 0n ? rel : FLIP[rel], a.p > 0n ? 'Both sides divided by a positive number' : 'Both sides divided by a negative number: the direction turns over');
      continue;
    }
    if (l.op === 'div' && !has(b) && b.t === 'num' && b.p !== 0n) {
      move(a, fold(op('mul', r, b)), b.p > 0n ? rel : FLIP[rel], b.p > 0n ? 'Both sides multiplied by a positive number' : 'Both sides multiplied by a negative number: the direction turns over');
      continue;
    }
    break;
  }
  const all = (why: string): Solutions => {
    steps.push(note(`${text(l, r, rel)} for every ${x}`, why));
    const set: Term = { t: 'set', name: 'R' };
    return { set, proof: note(`${x} ∈ ℝ`, `Solutions in ℝ of ${show(shown)}`, steps) };
  };
  const none = (why: string): Solutions => {
    steps.push(note(`${text(l, r, rel)} has no solution`, why));
    return { set: op('finite'), proof: note(`${x} ∈ ∅`, `Solutions in ℝ of ${show(shown)}`, steps) };
  };
  // The conditions, each solved, then intersected.
  const both = async (conds: [Term, Rel | 'eq', Term][], to: string, label: string): Promise<Solutions> => {
    rewrite(to, label);
    let set: Term | null = null;
    for (const [a, q, b] of conds) {
      const prop = op(q, a, b);
      const inner = q === 'eq'
        ? (await solveByInverse(ctx, a, b, prop, x)) ?? (await solve(ctx, prop, prop, x, null))
        : (await solveInequalityByInverse(ctx, q, a, b, prop, x)) ?? (await solve(ctx, prop, prop, x, null));
      steps.push(inner.proof);
      set = set ? op('inter', set, inner.set) : inner.set;
    }
    const member = (n: Term, S: Term) => decideExactly(op('in', n, S))?.value ?? null;
    const result = normalizeRealSet(set!, member as never) ?? meet(set!) ?? set!;
    return { set: result, proof: note(`${x} ∈ ${show(result)}`, `Solutions in ℝ of ${show(shown)}`, steps) };
  };
  // x alone: an interval.
  if (l.t === 'sym' && l.name === x) {
    const k = tidy(r);
    const inf = rel === 'lt' || rel === 'le' ? op('neg', op('inf')) : op('inf');
    const set = rel === 'lt' ? op('ioo', inf, k) : rel === 'le' ? op('ioc', inf, k) : rel === 'gt' ? op('ioo', k, inf) : op('ico', k, inf);
    return { set, proof: note(`${x} ∈ ${show(set)}`, `Solutions in ℝ of ${show(shown)}`, steps) };
  }
  if (l.t !== 'op') return null;
  const u = l.args[0];
  const strict = rel === 'lt' || rel === 'gt';
  const below = rel === 'lt' || rel === 'le';
  // ⅇ^u ⋚ k.
  if (l.op === 'fn:exp' || (l.op === 'pow' && l.args[0].t === 'op' && l.args[0].op === 'euler')) {
    const v = l.op === 'fn:exp' ? u : l.args[1];
    const s = sign(r);
    if (s === null) return null;
    if (s <= 0) return below ? none(`ⅇ^u > 0 for every u, and ${show(r)} ≤ 0`) : all(`ⅇ^u > 0 ≥ ${show(r)} for every u`);
    const k = tidy(fold(op('fn:ln', r)));
    return both([[v, rel, k]], text(v, k, rel), 'Inverse of exp, increasing: ⅇ^u ⋚ k ⇔ u ⋚ ln(k), for k > 0');
  }
  // ln(u) ⋚ k: u > 0 as well, when u is bounded above.
  if (l.op === 'fn:ln') {
    const k = tidy(fold(op('pow', op('euler'), r)));
    if (below) return both([[u, 'gt', ZERO], [u, rel, k]], `0 < ${text(u, k, rel)}`, 'Inverse of ln, increasing on ℝ₊*: ln(u) ⋚ k ⇔ u ⋚ ⅇ^k, with u > 0');
    return both([[u, rel, k]], text(u, k, rel), 'Inverse of ln, increasing on ℝ₊*: ln(u) ⋚ k ⇔ u ⋚ ⅇ^k (then u > 0)');
  }
  // √u ⋚ k: u ≥ 0 as well.
  if (l.op === 'fn:sqrt') {
    const s = sign(r);
    if (s === null) return null;
    if (below) {
      if (s < 0 || (s === 0 && strict)) return none(`√u ≥ 0, and ${show(r)} ${s < 0 ? '<' : '≤'} 0`);
      if (s === 0) return both([[u, 'eq', ZERO]], `${show(u)} = 0`, '√u ≤ 0 ⇔ u = 0');
      const k2 = fold(op('pow', r, TWO));
      return both([[u, 'ge', ZERO], [u, rel, k2]], `0 ≤ ${text(u, k2, rel)}`, 'Inverse of √, increasing on ℝ₊: √u ⋚ k ⇔ 0 ≤ u ⋚ k², for k > 0');
    }
    if (s < 0 || (s === 0 && !strict)) return both([[u, 'ge', ZERO]], `${show(u)} ≥ 0`, `√u ≥ 0 ${s < 0 ? '>' : '≥'} ${show(r)}: true wherever √u has a value`);
    const k2 = fold(op('pow', r, TWO));
    return both([[u, rel, k2]], text(u, k2, rel), 'Inverse of √, increasing on ℝ₊: √u ⋚ k ⇔ u ⋚ k², for k ≥ 0 (then u ≥ 0)');
  }
  return null;
}

type Kind = 'eq' | 'ne' | 'pos' | 'nonneg' | 'neg' | 'nonpos';

async function solveInNumbers(ctx: SolveContext, prop: Term, shown: Term, X: Term, rank: number): Promise<Solutions> {
  const x = (X as { name: string }).name;
  const S = SYMBOL[NAMES[rank]];
  // The relation as "P ⋈ 0", P being left side minus right side, as written: A ≤ B is A - B ≤ 0.
  const written = prop.t === 'op' && prop.op === 'not' && prop.args[0].t === 'op' && prop.args[0].op === 'eq'
    ? op('neq', ...(prop.args[0] as { args: Term[] }).args) : prop;
  const KINDS: Record<string, Kind> = { eq: 'eq', neq: 'ne', gt: 'pos', ge: 'nonneg', lt: 'neg', le: 'nonpos' };
  if (written.t !== 'op' || !(written.op in KINDS) || written.args.length !== 2) {
    throw new SolveError('solve: an equation or an inequality is expected (=, ≠, <, ≤, >, ≥)');
  }
  const kind = KINDS[written.op];
  const P = op('sub', written.args[0], written.args[1]);
  void canonical;
  if (!isPolynomial(P)) {
    // sin, cos, tan of an affine expression in x: solved exactly, on ℝ.
    if (rank === RANK.R) {
      const trig = await solveTrig(ctx.kb, written, shown, x);
      if (trig) return trig;
    }
    const rational = await solveRational(ctx, P, kind, shown, X, rank);
    if (rational) return rational;
    if (kind === 'eq' && rank === RANK.R) {
      const inverse = await solveByInverse(ctx, written.args[0], written.args[1], shown, x);
      if (inverse) return inverse;
    }
    if ((written.op === 'lt' || written.op === 'le' || written.op === 'gt' || written.op === 'ge') && rank === RANK.R) {
      const inverse = await solveInequalityByInverse(ctx, written.op, written.args[0], written.args[1], shown, x);
      if (inverse) return inverse;
    }
    throw new SolveError(`solve: only polynomial and rational equations and inequalities are solved exactly for now; nsolve ${show(shown)} gives certified decimal solutions`);
  }
  const params = [...symbolsOf(P)].filter((s) => s !== x);
  if (kind !== 'eq' && kind !== 'ne' && rank === RANK.C) throw new SolveError(`solve: an inequality needs ${x} ∈ ℝ (there is no order on ℂ)`);
  if (params.length && (kind !== 'eq' || rank < RANK.R)) {
    throw new SolveError(`solve: with other objects (${params.join(', ')}), only equations in ℝ or ℂ are solved for now`);
  }
  const poly = await polynomialIn(P, x);
  if (!poly) throw new SolveError('solve: Giac could not expand the polynomial');
  if (params.length && poly.degree > 1) throw new SolveError(`solve: with other objects (${params.join(', ')}), only equations of degree 1 in ${x} are solved for now`);
  const relText: Record<Kind, string> = { eq: '=', ne: '≠', pos: '>', nonneg: '≥', neg: '<', nonpos: '≤' };
  const steps: Proof[] = [];
  // "P ⋈ 0" written out, unless that is already how the user wrote it.
  const plainShown = shown.t === 'op' && shown.op === 'not' ? shown.args[0] : shown; // x ≠ 0 is not(x = 0)
  const writtenAsP = plainShown.t === 'op' && plainShown.args.length === 2 && key(plainShown.args[1]) === '0' && key(fold(plainShown.args[0])) === key(poly.expanded);
  if (!writtenAsP) steps.push(note(`${show(shown)} ⇔ ${show(poly.expanded)} ${relText[kind]} 0`, 'Rearranged: everything on one side'));
  // The roots.
  let roots: Term[] = [];
  if (poly.degree > 0) {
    const found = await exactRoots(P, x);
    if (!found) throw new SolveError(`solve: Giac finds no exact solution; nsolve gives certified decimal values`);
    roots = found;
    steps.push(note(`${show(poly.expanded)} = 0 ⇔ ${x} ∈ ${show(op('finite', ...roots))}`, await rootsMethod(poly, roots)));
  } else if (!symbolsOf(poly.expanded).size) {
    steps.push(note(`${show(poly.expanded)} is a constant`, 'Exact computation'));
  } else {
    throw new SolveError(`solve: ${x} does not appear in the equation once simplified`);
  }
  // The roots that lie in the number set.
  const inSet: Term[] = [];
  for (const r of roots) {
    const reason = await outsideOf(r, rank, params.length > 0);
    // For an equation, a root outside the set is set aside, and said so; for an inequality the
    // roots are only cutting points of the sign table.
    if (reason && (kind === 'eq')) steps.push(note(`${show(r)} ∉ ${S}`, reason));
    if (!reason) inSet.push(r);
  }
  // Hypotheses on x alone (x > 0, x ≠ 1, x ≤ 5…): they restrict the solutions too.
  // Only the user's hypotheses and what follows from them by the rules on sets (x ≠ 1 from x ∈ ℝ ∖ {1}):
  // facts such as 0 ≤ x², derived for every real, restrict nothing.
  const hyps = [...ctx.kb.facts.values()].filter((f) => {
    const syms = symbolsOf(f.prop);
    if (syms.size !== 1 || !syms.has(x) || (f.prop.t === 'op' && f.prop.op === 'in')) return false;
    return f.proof.kind === 'hyp' || comparedNumber(f.prop, x) !== null;
  });
  const holds = async (v: Term): Promise<Fact | null> => {
    for (const h of hyps) {
      const a = await ctx.decide(subst(h.prop, x, v));
      if (a.value === 'False') return h;
    }
    return null;
  };
  if (kind === 'eq' && poly.degree <= 0 && key(poly.expanded) === '0') {
    // 0 = 0: every number is a solution.
    const set = { t: 'set', name: NAMES[rank] } as Term;
    return { set, proof: note(`${x} ∈ ${show(set)}`, `Solutions in ${S} of ${show(shown)}: it holds for every ${x}`, steps) };
  }
  if (kind === 'eq') {
    const kept: Term[] = [];
    for (const r of inSet) {
      const broken = await holds(r);
      if (broken) steps.push(note(`${show(r)} is excluded: ${show(subst(readable(broken.proof.prop), x, r))} is false`, 'Hypothesis on ' + x, [broken.proof]));
      else kept.push(r);
    }
    const set = op('finite', ...(await sorted(kept)));
    return { set, proof: note(`${x} ∈ ${show(set)}`, `Solutions in ${S} of ${show(shown)}`, steps) };
  }
  if (rank === RANK.C) {
    // x ≠ … in ℂ: everything but the roots.
    const C: Term = { t: 'set', name: 'C' };
    const set = inSet.length ? op('setminus', C, op('finite', ...inSet)) : C;
    return { set, proof: note(`${x} ∈ ${show(set)}`, `Solutions in ℂ of ${show(shown)}`, steps) };
  }
  // ≠, >, ≥ on ℝ: a sign table on the real roots and the numbers the hypotheses compare x with.
  const real: Term[] = [];
  for (const r of roots) if (await isRealValue(r)) real.push(r);
  // Cut ℝ at the real roots and at the numbers the hypotheses compare x with (x > 0 gives 0).
  const bounds = hyps.map((h) => comparedNumber(h.prop, x)).filter((t): t is Term => t !== null);
  const rootKeys = new Set(real.map(key));
  const cuts = await sorted(uniq([...real, ...bounds]));
  /** The sign of P at v: at a root it is 0 (checked when the roots were found). */
  const signAt = async (v: Term): Promise<-1 | 0 | 1> => {
    if (rootKeys.has(key(v))) return 0;
    const value = subst(P, x, v);
    const pos = await ctx.decide(op('lt', ZERO, value));
    if (pos.value === 'True') return 1;
    const zero = await ctx.decide(op('eq', value, ZERO));
    if (zero.value === 'True') return 0;
    if (pos.value === 'False' && zero.value === 'False') return -1;
    throw new SolveError(`solve: cannot decide the sign for ${x} = ${show(v)}`);
  };
  const wanted: Record<Kind, (s: number) => boolean> = {
    eq: (s) => s === 0, ne: (s) => s !== 0, pos: (s) => s > 0, nonneg: (s) => s >= 0, neg: (s) => s < 0, nonpos: (s) => s <= 0,
  };
  const signs: string[] = [];
  const test = async (v: Term, label: string): Promise<boolean> => {
    const sign = await signAt(v);
    const broken = await holds(v);
    signs.push(`${label}: ${sign > 0 ? '+' : sign < 0 ? '−' : '0'}${broken ? ` (excluded by ${show(readable(broken.proof.prop))})` : ''}`);
    return wanted[kind](sign) && !broken;
  };
  const pieces = await signTable(cuts, test);
  steps.push(note(`sign of ${show(poly.expanded)}: ${signs.join(', ')}`, 'Sign table: one exact test value per interval'));
  let set = setOfPieces(pieces);
  if (rank < RANK.R) {
    const inReals = set;
    set = await integersOrRationals(set, pieces, rank);
    if (set.t === 'op' && set.op === 'finite') {
      steps.push(note(`${show(inReals)} ∩ ${S} = ${show(set)}`, `The ${rank === RANK.N ? 'natural numbers' : 'integers'} of the solutions in ℝ (bounds rounded exactly)`));
    }
  }
  return { set, proof: note(`${x} ∈ ${show(set)}`, `Solutions in ${S} of ${show(shown)}`, steps) };
}

/**
 * A rational relation A/B ⋈ 0 (once on one fraction): for an equation, A = 0
 * with B ≠ 0; for an inequality, A·B ⋈ 0 (A/B and A·B have the same sign where
 * B ≠ 0), the roots of B then taken out. Null if A and B are not polynomials.
 */
async function solveRational(ctx: SolveContext, P: Term, kind: Kind, shown: Term, X: Term, rank: number): Promise<Solutions | null> {
  const x = (X as { name: string }).name;
  const parts = await fractionOf(P).catch(() => null);
  if (!parts) return null;
  const [A, B] = parts;
  if (!isPolynomial(A) || !isPolynomial(B)) return null;
  const relText: Record<Kind, string> = { eq: '=', ne: '≠', pos: '>', nonneg: '≥', neg: '<', nonpos: '≤' };
  const REL: Record<Kind, string> = { eq: 'eq', ne: 'neq', pos: 'gt', nonneg: 'ge', neg: 'lt', nonpos: 'le' };
  const steps: Proof[] = [];
  const fraction = symbolsOf(B).has(x) ? op('div', A, B) : A;
  const oneFraction = `${show(fraction)} ${relText[kind]} 0`;
  // The numbers with no value: the roots of the denominators as written ((x² - 1)/(x - 1) needs x ≠ 1,
  // even though it simplifies to x + 1).
  const denominators: Term[] = [];
  const collect = (t: Term): void => {
    if (t.t !== 'op') return;
    t.args.forEach(collect);
    if (t.op === 'div' && symbolsOf(t.args[1]).has(x) && !denominators.some((d) => key(d) === key(t.args[1]))) denominators.push(t.args[1]);
  };
  collect(P);
  const poles: Term[] = [];
  for (const d of denominators) {
    if (!isPolynomial(d)) return null;
    const found = await exactRoots(d, x);
    if (!found) throw new SolveError(`solve: Giac finds no exact root of the denominator ${show(d)}`);
    for (const r of found) if (!poles.some((p) => key(p) === key(r))) poles.push(r);
    steps.push(note(`${show(d)} ≠ 0 ⇔ ${x} ∉ ${show(op('finite', ...found))}`, 'A fraction has no value where its denominator is 0'));
  }
  // Then on one fraction (or simplified, when the denominator goes away: (x² - 1)/(x - 1) is x + 1 for x ≠ 1).
  const how = symbolsOf(B).has(x) ? 'On one fraction' : 'Simplified (Giac), where the denominators are not 0';
  if (oneFraction !== show(shown)) steps.push(note(`${show(shown)} ⇔ ${oneFraction}`, how));
  const sameSign = kind === 'eq' || kind === 'ne' ? A : op('mul', A, B);
  const relation = REL[kind] === 'neq' ? op('not', op('eq', sameSign, ZERO)) : op(REL[kind], sameSign, ZERO);
  const label = kind === 'eq' || kind === 'ne'
    ? `Rational equation: A/B ${relText[kind]} 0 ⇔ A ${relText[kind]} 0 ∧ B ≠ 0`
    : `Rational inequality: A/B ${relText[kind]} 0 ⇔ A·B ${relText[kind]} 0 ∧ B ≠ 0`;
  if (symbolsOf(B).has(x)) steps.push(note(`${oneFraction} ⇔ ${show(sameSign)} ${relText[kind]} 0 ∧ ${show(B)} ≠ 0`, label));
  const inner = await solveInNumbers(ctx, relation, relation, X, rank);
  steps.push(...inner.proof.children);
  // The poles taken out of the solutions.
  let set = inner.set;
  if (poles.length) {
    if (set.t === 'op' && set.op === 'finite') {
      const kept: Term[] = [];
      for (const s of set.args) {
        const pole = await (async () => { for (const p of poles) if ((await ctx.decide(op('eq', s, p))).value === 'True') return true; return false; })();
        if (!pole) kept.push(s);
      }
      set = op('finite', ...kept);
    } else {
      const without = op('setminus', set, op('finite', ...poles));
      const member = (n: Term, S: Term) => decideExactly(op('in', n, S))?.value ?? null;
      set = normalizeRealSet(without, member as never) ?? without;
    }
  }
  const S = SYMBOL[NAMES[rank]];
  return { set, proof: note(`${x} ∈ ${show(set)}`, `Solutions in ${S} of ${show(shown)}`, steps) };
}

/** How the roots were found, in words. */
async function rootsMethod(poly: { degree: number; coefficients: Term[]; expanded: Term }, roots: Term[]): Promise<string> {
  if (poly.degree === 1) return 'Linear equation: a·x + b = 0 ⇔ x = -b/a';
  if (roots.every((r) => r.t === 'num')) {
    const f = await factoredOverQ(poly.expanded);
    if (f) return `Factorization (Giac): ${show(poly.expanded)} = ${show(f)}, then zero product rule: a·b = 0 ⇔ a = 0 ∨ b = 0`;
  }
  if (poly.degree === 2 && poly.coefficients.every((t) => t.t === 'num')) {
    const [a, b, c] = poly.coefficients;
    const delta = fold(op('sub', op('pow', b, n(2n)), op('mul', n(4n), op('mul', a, c))));
    const sign = delta.t === 'num' ? (delta.p > 0n ? '> 0: two real roots' : delta.p === 0n ? '= 0: one double root' : '< 0: two complex roots') : '';
    return `Quadratic formula: Δ = b² - 4ac = ${show(delta)} ${sign}, x = (-b ± √Δ)/(2a)`;
  }
  return 'Roots of a polynomial (Giac), each checked by substitution';
}

/** Why a root is not in the number set of this rank, or null if it is (or cannot be told apart). */
async function outsideOf(r: Term, rank: number, parametric: boolean): Promise<string | null> {
  if (parametric || rank === RANK.C) return null;
  if (!(await isRealValue(r))) return 'Computer algebra (Giac): not a real number';
  if (rank === RANK.R) return null;
  if (r.t !== 'num') return 'Computer algebra (Giac): an irrational number';
  if (rank === RANK.Q) return null;
  if (r.q !== 1n) return `${show(r)} is not an integer`;
  if (rank === RANK.N && r.p < 0n) return `${show(r)} is negative`;
  return null;
}

function uniq(ts: Term[]): Term[] {
  const seen = new Set<string>();
  return ts.filter((t) => !seen.has(key(t)) && seen.add(key(t)));
}

/** Real values in increasing order (by exact enclosures). */
async function sorted(ts: Term[]): Promise<Term[]> {
  const withBounds = ts.map((t) => ({ t, b: enclose(t) }));
  if (withBounds.some((w) => !w.b)) return ts;
  const mid = (w: (typeof withBounds)[number]) => Number(w.b!.lo.p) / Number(w.b!.lo.q);
  return withBounds.sort((u, v) => mid(u) - mid(v)).map((w) => w.t);
}

/** The number a hypothesis compares x with: x > 0 gives 0, x ≠ 1 gives 1; null otherwise. */
function comparedNumber(t: Term, x: string): Term | null {
  const p = t.t === 'op' && t.op === 'not' ? t.args[0] : t;
  if (p.t !== 'op' || !['lt', 'le', 'gt', 'ge', 'eq'].includes(p.op)) return null;
  const [a, b] = p.args;
  if (a.t === 'sym' && a.name === x && b.t === 'num') return b;
  if (b.t === 'sym' && b.name === x && a.t === 'num') return a;
  return null;
}

interface Piece {
  /** An open interval ]lo, hi[ (lo, hi may be ∓∞), or a point. */
  lo: Term;
  hi: Term;
  point: boolean;
  included: boolean;
  text: string;
}

/** Cuts ℝ at the given increasing values and tests each part. */
async function signTable(cuts: Term[], test: (v: Term, label: string) => Promise<boolean>): Promise<Piece[]> {
  const pieces: Piece[] = [];
  const bounds = cuts.map((c) => enclose(c));
  if (bounds.some((b) => !b)) throw new SolveError('solve: the roots could not be ordered');
  const q = (b: { p: bigint; q: bigint }) => n(b.p, b.q);
  const half = (a: { p: bigint; q: bigint }, b: { p: bigint; q: bigint }) => n(a.p * b.q + b.p * a.q, 2n * a.q * b.q);
  for (let i = 0; i <= cuts.length; i++) {
    const lo = i === 0 ? MINUS_INF : cuts[i - 1];
    const hi = i === cuts.length ? INF : cuts[i];
    // An exact value strictly inside: below the first cut, between two cuts, above the last.
    const value = !cuts.length ? ZERO
      : i === 0 ? n(floor(bounds[0]!.lo) - 1n)
      : i === cuts.length ? n(ceil(bounds[i - 1]!.hi) + 1n)
      : half(bounds[i - 1]!.hi, bounds[i]!.lo);
    void q;
    const text = `]${show(lo)}, ${show(hi)}[`;
    pieces.push({ lo, hi, point: false, included: await test(value, text), text });
    if (i < cuts.length) pieces.push({ lo: cuts[i], hi: cuts[i], point: true, included: await test(cuts[i], show(cuts[i])), text: show(cuts[i]) });
  }
  return pieces;
}

const floor = (a: { p: bigint; q: bigint }): bigint => (a.p >= 0n ? a.p / a.q : -((-a.p + a.q - 1n) / a.q));
const ceil = (a: { p: bigint; q: bigint }): bigint => -floor({ p: -a.p, q: a.q });

/** The included pieces, merged: intervals, isolated points; ∅ or ℝ at the extremes. */
function setOfPieces(pieces: Piece[]): Term {
  const parts: Term[] = [];
  const points: Term[] = [];
  let i = 0;
  while (i < pieces.length) {
    if (!pieces[i].included) {
      i++;
      continue;
    }
    let j = i;
    while (j + 1 < pieces.length && pieces[j + 1].included) j++;
    const first = pieces[i];
    const last = pieces[j];
    if (i === j && first.point) points.push(first.lo);
    else {
      const loClosed = first.point;
      const hiClosed = last.point;
      const lo = first.lo;
      const hi = last.hi;
      if (lo === MINUS_INF && hi === INF) return { t: 'set', name: 'R' };
      parts.push(op((loClosed ? 'ic' : 'io') + (hiClosed ? 'c' : 'o'), lo, hi));
    }
    i = j + 1;
  }
  // ℝ minus some points (x ≠ 1): written ℝ ∖ {1}.
  const excluded = pieces.filter((p) => p.point && !p.included).map((p) => p.lo);
  if (pieces.every((p) => p.included || p.point) && !points.length) return excluded.length ? op('setminus', { t: 'set', name: 'R' }, op('finite', ...excluded)) : { t: 'set', name: 'R' };
  const all = [...parts, ...(points.length ? [op('finite', ...points)] : [])];
  if (!all.length) return op('finite');
  return all.reduce((u, p) => op('union', u, p));
}

/** In ℤ (ℕ, ℚ): the integers of a bounded set, listed; otherwise the intersection. */
async function integersOrRationals(set: Term, pieces: Piece[], rank: number): Promise<Term> {
  const S = { t: 'set', name: NAMES[rank] } as Term;
  if (rank === RANK.Q) return op('inter', S, set);
  const unbounded = pieces.some((p) => p.included && !p.point && (p.lo === MINUS_INF || p.hi === INF));
  if (unbounded) return op('inter', S, set);
  const ints: bigint[] = [];
  for (const p of pieces) {
    if (!p.included) continue;
    if (p.point) {
      if (p.lo.t === 'num' && p.lo.q === 1n) ints.push(p.lo.p);
      continue;
    }
    // Integers strictly inside ]lo, hi[.
    const lo = await roundExact(p.lo, 'floor', 0);
    const hi = await roundExact(p.hi, 'ceil', 0);
    for (let k = (lo as { p: bigint }).p + 1n; k < (hi as { p: bigint }).p; k++) ints.push(k);
  }
  const kept = [...new Set(ints)].filter((k) => rank !== RANK.N || k >= 0n).sort((a, b) => (a < b ? -1 : 1));
  return op('finite', ...kept.map((k) => n(k)));
}

// ------------------------------------------------------------------ nsolve

const toQ = (t: Term): Q | null => (t.t === 'num' ? { p: t.p, q: t.q } : null);
const fromQ = (x: Q, places?: number): Term => ({ ...(n(x.p, x.q) as { t: 'num'; p: bigint; q: bigint }), ...(places === undefined ? {} : { decimals: places }) });
const lt = (a: Q, b: Q) => a.p * b.q < b.p * a.q;

/**
 * nsolve on a number set: the real roots are isolated exactly (Sturm's theorem,
 * rational arithmetic), then rounded to `digits` significant digits, each
 * rounding certified (both ends of an interval holding the root round alike).
 */
async function solveNumerically(ctx: SolveContext, prop: Term, shown: Term, x: string, digits: number): Promise<Solutions> {
  const memberships = [...ctx.kb.facts.values()].filter((f) => f.prop.t === 'op' && f.prop.op === 'in' && key(f.prop.args[0]) === x);
  let rank = -1;
  for (const f of memberships) {
    const set = (f.prop as { args: Term[] }).args[1];
    if (set.t === 'set' && set.name in RANK && (rank < 0 || RANK[set.name] < rank)) rank = RANK[set.name];
    if (set.t === 'op' && INTERVAL_OPS.includes(set.op) && (rank < 0 || RANK.R < rank)) rank = RANK.R;
  }
  if (rank < 0) throw new SolveError(`nsolve: ${x} must belong to a number set (ℕ, ℤ, ℚ, ℝ) or to a finite set`);
  if (rank === RANK.C) throw new SolveError('nsolve: only real solutions are computed for now (ℕ, ℤ, ℚ, ℝ)');
  const S = SYMBOL[NAMES[rank]];
  const written = prop.t === 'op' && prop.op === 'not' && prop.args[0].t === 'op' && prop.args[0].op === 'eq'
    ? op('neq', ...(prop.args[0] as { args: Term[] }).args) : prop;
  const KINDS: Record<string, Kind> = { eq: 'eq', neq: 'ne', gt: 'pos', ge: 'nonneg', lt: 'neg', le: 'nonpos' };
  if (written.t !== 'op' || !(written.op in KINDS) || written.args.length !== 2) {
    throw new SolveError('nsolve: an equation or an inequality is expected (=, ≠, <, ≤, >, ≥)');
  }
  const kind = KINDS[written.op];
  const P = op('sub', written.args[0], written.args[1]);
  if (!isPolynomial(P)) return solveTranscendental(ctx, prop, written, shown, x, kind, rank, digits);
  const others = [...symbolsOf(P)].filter((s) => s !== x);
  if (others.length) throw new SolveError(`nsolve: the polynomial must have numbers as coefficients (${others.join(', ')} has no value)`);
  const poly = await polynomialIn(P, x);
  if (!poly) throw new SolveError('nsolve: Giac could not expand the polynomial');
  const coefficients = poly.coefficients.map(toQ);
  if (coefficients.some((c) => !c)) throw new SolveError('nsolve: the coefficients must be rational numbers');
  if (poly.degree < 1) throw new SolveError(`nsolve: ${x} does not appear once simplified; solve gives the answer`);
  const rr = realRoots(coefficients as Q[]);
  const steps: Proof[] = [];
  const relText: Record<Kind, string> = { eq: '=', ne: '≠', pos: '>', nonneg: '≥', neg: '<', nonpos: '≤' };
  const writtenAsP = shown.t === 'op' && shown.args.length === 2 && key(shown.args[1]) === '0' && key(fold(shown.args[0])) === key(poly.expanded);
  if (!writtenAsP) steps.push(note(`${show(shown)} ⇔ ${show(poly.expanded)} ${relText[kind]} 0`, 'Rearranged: everything on one side'));
  steps.push(note(`${show(poly.expanded)} has ${rr.count} distinct real root${rr.count === 1 ? '' : 's'}`, "Sturm's theorem, in exact rational arithmetic"));
  // Hypotheses comparing x with a number (x > 0, x ≠ 1): each root is separated from those numbers.
  const hyps = [...ctx.kb.facts.values()].filter((f) => {
    const syms = symbolsOf(f.prop);
    return syms.size === 1 && syms.has(x) && comparedNumber(f.prop, x) !== null;
  });
  const cutsQ = uniq(hyps.map((h) => comparedNumber(h.prop, x)!)).map(toQ).filter((c): c is Q => c !== null);
  for (const r of rr.roots) for (const c of cutsQ) rr.separate(r, c);
  const inside = (r: IsolatedRoot): Q => r.exact ?? { ...q2(r.lo, r.hi) };
  const holdsAt = async (v: Q): Promise<Fact | null> => {
    for (const h of hyps) {
      const a = await ctx.decide(subst(h.prop, x, fromQ(v)));
      if (a.value === 'False') return h;
    }
    return null;
  };
  // The rounded value of each root, certified.
  const rounded = new Map<IsolatedRoot, Term>();
  for (const r of rr.roots) {
    const v = rr.round(r, digits);
    if (!v) throw new SolveError(`nsolve: a root could not be rounded to ${digits} digits with certainty; try fewer digits`);
    rounded.set(r, fromQ(v.value, v.places));
  }
  const rootNote = (r: IsolatedRoot) => note(`a root, rounded to ${show(rounded.get(r)!)}`,
    r.exact ? 'Exact root, found by the computation' : `Sturm's theorem: exactly one root in an interval whose two ends round to ${show(rounded.get(r)!)}`);
  if (kind === 'eq') {
    const kept: Term[] = [];
    for (const r of rr.roots) {
      steps.push(rootNote(r));
      const value = rounded.get(r)!;
      if (rank < RANK.R) {
        // In ℚ, ℤ, ℕ only an exact root can be a solution.
        const e = r.exact;
        const ok = e && (rank === RANK.Q || (e.q === 1n && (rank !== RANK.N || e.p >= 0n)));
        if (!ok) {
          steps.push(note(`${show(value)}… ∉ ${S}`, e ? `${show(fromQ(e))} is not ${rank === RANK.N ? 'a natural number' : 'an integer'}` : `Not a rational number: no rational value of ${x} cancels the polynomial in this interval`));
          continue;
        }
      }
      const broken = await holdsAt(inside(r));
      if (broken) steps.push(note(`${show(value)} is excluded: ${show(readable(broken.proof.prop))} is false there`, 'Hypothesis on ' + x, [broken.proof]));
      else kept.push(r.exact && rank < RANK.R ? fromQ(r.exact) : value);
    }
    const set = op('finite', ...kept);
    return { set, proof: note(`${x} ∈ ${show(set)}`, `Approximate solutions in ${S} of ${show(shown)}, ${digits} significant digit${digits === 1 ? '' : 's'}`, steps) };
  }
  for (const r of rr.roots) steps.push(rootNote(r));
  // A sign table on the roots and the numbers of the hypotheses, every test value exact.
  type Cut = { root: IsolatedRoot | null; c: Q; left: Q; right: Q; shown: Term };
  const cuts: Cut[] = [];
  for (const r of rr.roots) cuts.push({ root: r, c: inside(r), left: r.exact ?? r.lo, right: r.exact ?? r.hi, shown: rounded.get(r)! });
  for (const c of cutsQ) {
    if (rr.roots.some((r) => r.exact && r.exact.p === c.p && r.exact.q === c.q)) continue; // that number is a root
    cuts.push({ root: null, c, left: c, right: c, shown: fromQ(c) });
  }
  cuts.sort((u, v) => (lt(u.left, v.left) ? -1 : 1));
  const wanted: Record<Kind, (s: number) => boolean> = {
    eq: (s) => s === 0, ne: (s) => s !== 0, pos: (s) => s > 0, nonneg: (s) => s >= 0, neg: (s) => s < 0, nonpos: (s) => s <= 0,
  };
  const signs: string[] = [];
  const pieces: Piece[] = [];
  const test = async (t: Q, sign: number, label: string): Promise<boolean> => {
    const broken = await holdsAt(t);
    signs.push(`${label}: ${sign > 0 ? '+' : sign < 0 ? '−' : '0'}${broken ? ` (excluded by ${show(readable(broken.proof.prop))})` : ''}`);
    return wanted[kind](sign) && !broken;
  };
  for (let i = 0; i <= cuts.length; i++) {
    const lo = i === 0 ? MINUS_INF : cuts[i - 1].shown;
    const hi = i === cuts.length ? INF : cuts[i].shown;
    // An exact value strictly between two cuts (a root lies in ]left, right], or is exact).
    const t = !cuts.length ? q2(ZQ, ZQ)
      : i === 0 ? { p: cuts[0].left.p - cuts[0].left.q, q: cuts[0].left.q }
      : i === cuts.length ? { p: cuts[i - 1].right.p + cuts[i - 1].right.q, q: cuts[i - 1].right.q }
      : lt(cuts[i - 1].right, cuts[i].left) ? q2(cuts[i - 1].right, cuts[i].left) : cuts[i - 1].right;
    const text = `]${show(lo)}, ${show(hi)}[`;
    pieces.push({ lo, hi, point: false, included: await test(t, rr.signAt(t), text), text });
    if (i < cuts.length) {
      const cut = cuts[i];
      const sign = cut.root ? 0 : rr.signAt(cut.c);
      pieces.push({ lo: cut.shown, hi: cut.shown, point: true, included: await test(cut.c, sign, show(cut.shown)), text: show(cut.shown) });
    }
  }
  steps.push(note(`sign of ${show(poly.expanded)}: ${signs.join(', ')}`, 'Sign table: one exact test value per interval'));
  let set = setOfPieces(pieces);
  if (rank < RANK.R) {
    const Sset = { t: 'set', name: NAMES[rank] } as Term;
    const unbounded = pieces.some((p) => p.included && !p.point && (p.lo === MINUS_INF || p.hi === INF));
    if (unbounded || rank === RANK.Q) set = op('inter', Sset, set);
    else {
      // The integers of a bounded set: each one tested exactly.
      const lo = cuts[0].left;
      const hi = cuts[cuts.length - 1].right;
      const from = lo.p / lo.q - 1n;
      const to = hi.p / hi.q + 1n;
      if (to - from > 10000n) throw new SolveError('nsolve: too many integer solutions to list');
      const ints: Term[] = [];
      for (let k = from; k <= to; k++) {
        if (rank === RANK.N && k < 0n) continue;
        if (wanted[kind](rr.signAt({ p: k, q: 1n })) && !(await holdsAt({ p: k, q: 1n }))) ints.push(n(k));
      }
      set = op('finite', ...ints);
      steps.push(note(`${show(set)}`, `The ${rank === RANK.N ? 'natural numbers' : 'integers'} of the solutions in ℝ, each tested exactly`));
    }
  }
  return { set, proof: note(`${x} ∈ ${show(set)}`, `Approximate solutions in ${S} of ${show(shown)}, ${digits} significant digit${digits === 1 ? '' : 's'}`, steps) };
}

const ZQ: Q = { p: 0n, q: 1n };
/** The midpoint of two rationals. */
/**
 * nsolve for an equation that is not polynomial: its exact solutions when solve
 * finds them (approximated), otherwise certified decimal values on a bounded
 * interval (see nsolve.ts).
 */
async function solveTranscendental(ctx: SolveContext, prop: Term, written: Term, shown: Term, x: string, kind: Kind, rank: number, digits: number): Promise<Solutions> {
  if (rank !== RANK.R) throw new SolveError(`nsolve: beyond polynomials, ${x} must be a real number (ℝ or an interval)`);
  const [left, right] = (written as Extract<Term, { t: 'op' }>).args;
  // φ = left - right, or left itself for … = 0.
  const P = right.t === 'num' && right.p === 0n ? left : op('sub', left, right);
  const others = [...symbolsOf(P)].filter((s) => s !== x);
  if (others.length) throw new SolveError(`nsolve: the equation must have no other object (${others.join(', ')} has no value)`);
  // 1. Exact solutions, when solve has them: approximated.
  const exactSolutions = async (): Promise<Term[]> => {
    const r = await solve(ctx, prop, shown, x, null);
    return r.set.t === 'op' && r.set.op === 'finite' ? r.set.args : [];
  };
  let infinite: Term | null = null;
  try {
    const r = await solve(ctx, prop, shown, x, null);
    // The exact solutions, approximated (a finite set; for an inequality, a set of intervals).
    if (kind !== 'eq' && !(r.set.t === 'op' && r.set.op === 'periodic') && !hasFamily(r.set)) {
      const set = await approximateSet(r.set, digits);
      return { set, proof: { ...r.proof, text: `${x} ∈ ${show(set)}` } };
    }
    if (r.set.t === 'op' && r.set.op === 'finite') {
      const set = await approximateSet(r.set, digits);
      return { set, proof: { ...r.proof, text: `${x} ∈ ${show(set)}` } };
    }
    infinite = r.set;
  } catch {
    // not solved exactly: numerically below
  }
  // 2. The interval to search: the bounds of x, or a bound the equation gives (x = cos(x): |x| ≤ 1).
  const J = boundsOf(ctx.kb, x);
  const fromEquation = boundFromEquation(left, right, x);
  const bounded = J && !isInfinite(J.lo) && !isInfinite(J.hi);
  if (!bounded && !fromEquation && infinite) {
    throw new SolveError(`nsolve: the solutions are infinitely many, ${x} ∈ ${show(infinite)} (from solve); give ${x} a bounded interval to have their decimal values`);
  }
  if (!bounded && !fromEquation) {
    throw new SolveError(`nsolve: give ${x} a bounded interval (Let ${x} ∈ [a, b], or Assume a ≤ ${x} ≤ b): every solution is then found and certified there`);
  }
  const outer = (t: Term, side: 'lo' | 'hi'): Q | null => { const i = enclose(t); return i ? (side === 'lo' ? i.lo : i.hi) : null; };
  let A: Q | null = bounded ? outer(J!.lo, 'lo') : null;
  let B: Q | null = bounded ? outer(J!.hi, 'hi') : null;
  let why = bounded ? `the hypotheses on ${x}: ${x} ∈ ${show(op(J!.op, J!.lo, J!.hi))}` : '';
  if (fromEquation) {
    if (A === null || cmpQ(fromEquation.A, A) > 0) A = fromEquation.A;
    if (B === null || cmpQ(fromEquation.B, B) < 0) B = fromEquation.B;
    why = why ? `${why}, and ${fromEquation.why}` : fromEquation.why;
  }
  if (!A || !B) throw new SolveError(`nsolve: the bounds of ${x} could not be computed`);
  if (cmpQ(A, B) > 0) return { set: op('finite'), proof: note(`${x} ∈ ∅`, `No ${x} satisfies ${why}`) };
  let result: { values: Term[]; roots: Root[]; steps: Proof[] };
  try {
    result = await certifiedRoots(P, x, A, B, digits, {
      decide: async (p) => { const a = await ctx.decide(p); return a.value === 'True' || a.value === 'False' ? a.value : null; },
      exact: exactSolutions,
    });
  } catch (e) {
    if (e instanceof NSolveError) throw new SolveError(e.message);
    throw e;
  }
  // The search may go a little beyond irrational or open bounds: each value is checked against them.
  const values = bounded ? result.values.filter((v) => {
    const a = compareByBounds(v, J!.lo);
    const b = compareByBounds(v, J!.hi);
    const after = a === null || a > 0 || (a === 0 && (J!.op === 'icc' || J!.op === 'ico'));
    const before = b === null || b < 0 || (b === 0 && (J!.op === 'icc' || J!.op === 'ioc'));
    return after && before;
  }) : result.values;
  const set = op('finite', ...values);
  const search = note(`search in [${show(fromQ(A))}, ${show(fromQ(B))}]`, `From ${why}`);
  if (kind === 'eq') {
    return { set, proof: note(`${x} ∈ ${show(set)}`, `Certified solutions in ℝ of ${show(shown)}, ${digits} significant digit${digits === 1 ? '' : 's'}, with φ(${x}) = ${show(P)}`, [search, ...result.steps]) };
  }
  // 4. An inequality: φ keeps its sign between two consecutive roots (continuous, no zero there).
  return signTableOf(P, x, kind, result.roots, bounded ? J : null, fromEquation !== null && !bounded, search, result.steps, shown, digits);
}

/**
 * The solutions of φ ⋈ 0 from the certified roots of φ: the domain (J, or ℝ when
 * the bound came from the equation alone) is cut at the roots, and φ is
 * evaluated once in each piece, with enclosures.
 */
function signTableOf(phi: Term, x: string, kind: Kind, roots: Root[], J: Interval | null, wholeLine: boolean, search: Proof, steps: Proof[], shown: Term, digits: number): Solutions {
  type End = { term: Term; at: Q; closed: boolean; root: boolean; infinite?: 1 | -1 };
  const enc = (t: Term) => enclose(t);
  const qAdd = (a: Q, b: Q): Q => ({ p: a.p * b.q + b.p * a.q, q: a.q * b.q });
  const half = (a: Q, b: Q): Q => ({ p: a.p * b.q + b.p * a.q, q: 2n * a.q * b.q });
  const inf = (s: 1 | -1): End => ({ term: s > 0 ? op('inf') : op('neg', op('inf')), at: { p: 0n, q: 1n }, closed: false, root: false, infinite: s });
  // The ends of the domain.
  let first: End;
  let last: End;
  if (J && !wholeLine) {
    const lo = enc(J.lo);
    const hi = enc(J.hi);
    if (!lo || !hi) throw new SolveError('nsolve: the bounds of the interval could not be enclosed');
    first = isInfinite(J.lo) ? inf(-1) : { term: J.lo, at: lo.lo, closed: J.op === 'icc' || J.op === 'ico', root: false };
    last = isInfinite(J.hi) ? inf(1) : { term: J.hi, at: hi.hi, closed: J.op === 'icc' || J.op === 'ioc', root: false };
  } else {
    first = inf(-1);
    last = inf(1);
  }
  // A root at an end of the domain is that end.
  const inner = roots.filter((r) => !(first.infinite === undefined && cmpQ(r.hi, first.at) <= 0) && !(last.infinite === undefined && cmpQ(r.lo, last.at) >= 0));
  const atEnd = (end: End) => roots.find((r) => end.infinite === undefined && cmpQ(r.lo, end.at) <= 0 && cmpQ(end.at, r.hi) <= 0) ?? null;
  const ends: End[] = [first, ...inner.map((r) => ({ term: r.value, at: r.at, closed: true, root: true })), last];
  const brackets: (Root | null)[] = [atEnd(first), ...inner, atEnd(last)];
  // One test value strictly inside each piece, and the sign of φ there.
  const signs: (1 | -1 | null)[] = [];
  for (let i = 0; i + 1 < ends.length; i++) {
    const [u, v] = [ends[i], ends[i + 1]];
    const left = brackets[i]?.hi ?? u.at;
    const right = brackets[i + 1]?.lo ?? v.at;
    const test = u.infinite ? qAdd(right, { p: -1n, q: 1n }) : v.infinite ? qAdd(left, { p: 1n, q: 1n }) : half(left, right);
    if (!u.infinite && !v.infinite && cmpQ(left, right) >= 0) { signs.push(null); continue; } // an empty piece
    const value = enclose(subst(phi, x, fromQ(test)));
    const s = !value ? null : value.lo.p > 0n ? 1 : value.hi.p < 0n ? -1 : null;
    if (s === null) throw new SolveError(`nsolve: the sign of ${show(phi)} could not be computed at ${show(fromQ(test))}`);
    signs.push(s);
  }
  // The pieces kept, and the roots kept (for ≤, ≥, ≠).
  const wanted = (s: 1 | -1) => (kind === 'pos' || kind === 'nonneg' ? s > 0 : kind === 'neg' || kind === 'nonpos' ? s < 0 : true);
  const rootKept = kind === 'nonneg' || kind === 'nonpos';
  const segments: { lo: End; hi: End; loClosed: boolean; hiClosed: boolean }[] = [];
  for (let i = 0; i + 1 < ends.length; i++) {
    const s = signs[i];
    const [u, v] = [ends[i], ends[i + 1]];
    if (s !== null && wanted(s)) {
      const loClosed = u.root ? rootKept : u.closed && !atEnd(u) ? true : u.closed && rootKept;
      const hiClosed = v.root ? rootKept : v.closed && !atEnd(v) ? true : v.closed && rootKept;
      const prev = segments[segments.length - 1];
      // Two pieces joined at a root that is kept (a double root of φ ≥ 0).
      if (prev && prev.hi === u && prev.hiClosed && loClosed) { prev.hi = v; prev.hiClosed = hiClosed; continue; }
      segments.push({ lo: u, hi: v, loClosed, hiClosed });
    } else if (rootKept && v.root && i + 2 < ends.length && !(signs[i + 1] !== null && wanted(signs[i + 1]!))) {
      // A root alone: φ = 0 there, the wrong sign on both sides.
      segments.push({ lo: v, hi: v, loClosed: true, hiClosed: true });
    }
  }
  const pieces = segments.map((g) => {
    if (g.lo === g.hi) return op('finite', g.lo.term);
    const o = g.loClosed ? (g.hiClosed ? 'icc' : 'ico') : g.hiClosed ? 'ioc' : 'ioo';
    return op(o, g.lo.term, g.hi.term);
  });
  let set: Term = pieces.length ? pieces.reduce((a, b) => op('union', a, b)) : op('finite');
  if (kind === 'ne') {
    const domain = J && !wholeLine ? op(J.op, J.lo, J.hi) : { t: 'set', name: 'R' } as Term;
    const zeros = roots.map((r) => r.value);
    set = zeros.length ? op('setminus', domain, op('finite', ...zeros)) : domain;
  }
  const sign = (s: 1 | -1 | null) => (s === null ? '' : s > 0 ? '+' : '−');
  const table: string[] = [];
  for (let i = 0; i + 1 < ends.length; i++) {
    if (signs[i] === null) continue;
    const [u, v] = [ends[i], ends[i + 1]];
    const o = (u.closed && !u.root && !atEnd(u) ? '[' : ']') + '' ;
    const c = v.closed && !v.root && !atEnd(v) ? ']' : '[';
    table.push(`${o}${show(u.term)}, ${show(v.term)}${c}: ${sign(signs[i])}`);
    if (v.root || atEnd(v)) table.push(`${show(v.root ? v.term : (atEnd(v) as Root).value)}: 0`);
  }
  if (atEnd(first)) table.unshift(`${show((atEnd(first) as Root).value)}: 0`);
  const relText: Record<Kind, string> = { eq: '=', ne: '≠', pos: '>', nonneg: '≥', neg: '<', nonpos: '≤' };
  const tableStep = { prop: { t: 'num', p: 0n, q: 1n } as Term, text: `sign of φ: ${table.join(', ')}`, kind: 'decider' as const, label: 'Sign table: φ is continuous and does not vanish between the roots; one test value per interval', children: [] };
  return {
    set,
    proof: { prop: { t: 'num', p: 0n, q: 1n }, text: `${x} ∈ ${show(set)}`, kind: 'decider', label: `Approximate solutions in ℝ of ${show(shown)}, ${digits} significant digit${digits === 1 ? '' : 's'}, with φ(${x}) = ${show(phi)} ${relText[kind]} 0`, children: [search, ...steps, tableStep] },
  };
}


/** A family of solutions: a lattice or a periodic set (infinitely many pieces). */
function hasFamily(t: Term): boolean {
  return t.t === 'op' && (t.op === 'affset' || t.op === 'periodic' || t.args.some(hasFamily));
}

function cmpQ(a: Q, b: Q): number {
  const d = a.p * b.q - b.p * a.q;
  return d < 0n ? -1 : d > 0n ? 1 : 0;
}

function q2(a: Q, b: Q): Q {
  const p = a.p * b.q + b.p * a.q;
  const d = 2n * a.q * b.q;
  return { p, q: d };
}
