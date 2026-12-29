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
import { approximateNumber, exactRoots, factoredOverQ, isRealValue, polynomialIn, roundExact } from '../cas/giac';
import { enclose } from './intervals';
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
  if (!isPolynomial(P)) throw new SolveError(`solve: only polynomial equations and inequalities are solved for now`);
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
  const writtenAsP = shown.t === 'op' && shown.args.length === 2 && key(shown.args[1]) === '0' && key(fold(shown.args[0])) === key(poly.expanded);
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
  if (!isPolynomial(P)) throw new SolveError('nsolve: only polynomial equations and inequalities are solved for now');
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
function q2(a: Q, b: Q): Q {
  const p = a.p * b.q + b.p * a.q;
  const d = 2n * a.q * b.q;
  return { p, q: d };
}
