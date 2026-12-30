/*
 * Limits: lim(g, x → a), lim(g, x → a⁺), lim(g, x → a⁻), lim(g, x → ±∞).
 *
 * A limit without a side exists when the limits from both sides exist and are
 * equal; each side must be available in the domain (x stays in D). The rules,
 * in order, each giving its reason:
 *   1. continuity (the value at a);
 *   2. operations on limits, with ±∞ (+∞ + a bounded number, 1/0⁺ = +∞…), the
 *      indeterminate forms being named and passed on;
 *   3. for an indeterminate form: a rational function (its dominant terms at
 *      ±∞, the common factor removed and the order of a pole at a), the known
 *      limits (sin(u)/u, (ⅇ^u - 1)/u, ln(1 + u)/u, (1 - cos(u))/u²…), the
 *      comparison of growths (xⁿ and ⅇ^x, ln(x) and xⁿ);
 *   4. comparison: a bounded quantity times one going to 0 goes to 0, plus one
 *      going to ±∞ goes to ±∞;
 *   5. oscillation: c + k·sin(u), k ≠ 0, with u → ±∞, has no limit;
 *   6. otherwise Giac's limit, marked as such.
 */
import { fractionOf, limitByGiac, polynomialIn, rootOrder } from '../cas/giac';
import type { Proof } from './kb';
import { compareByBounds } from './intervals';
import { fold, isPolynomial, key, op, show, symbolsOf, type Term } from './terms';

/** Where x goes: a closed number from one side or both, or ±∞. */
export interface Point { at: Term | null; inf: -1 | 0 | 1; side: -1 | 0 | 1 }

/**
 * A limit: a number (with, when known, the side the values come from: 1 above,
 * -1 below, 0 unknown or both), ±∞, a bounded quantity that has no limit
 * (sin(x) at +∞), or no limit at all.
 */
export type Value =
  | { kind: 'finite'; v: Term; approach: -1 | 0 | 1 }
  | { kind: 'inf'; sign: 1 | -1 }
  | { kind: 'bounded' }
  | { kind: 'none'; why: string };

export interface LimitContext {
  /** Giac's simplest form of a closed number. */
  simplify(t: Term): Promise<Term>;
}

export class LimitError extends Error {}

const ZERO: Term = { t: 'num', p: 0n, q: 1n };
const ONE: Term = { t: 'num', p: 1n, q: 1n };
const num = (p: bigint, q = 1n): Term => ({ t: 'num', p, q });

const note = (text: string, label: string, children: Proof[] = []): Proof => ({ prop: ZERO, text, kind: 'decider', label, children });

export function pointText(pt: Point): string {
  if (pt.inf) return pt.inf > 0 ? '+∞' : '-∞';
  return `${show(pt.at!)}${pt.side > 0 ? '⁺' : pt.side < 0 ? '⁻' : ''}`;
}

export function valueText(v: Value): string {
  switch (v.kind) {
    case 'finite': return show(v.v);
    case 'inf': return v.sign > 0 ? '+∞' : '-∞';
    case 'bounded': return 'no limit (bounded, oscillating)';
    case 'none': return 'no limit';
  }
}

/** Sign of a closed real number: from enclosures, exact 0 when the number is 0. */
async function signOf(t: Term, ctx: LimitContext): Promise<-1 | 0 | 1 | null> {
  const s = t.t === 'num' ? t : await ctx.simplify(t);
  if (s.t === 'num') return s.p === 0n ? 0 : s.p > 0n ? 1 : -1;
  const c = compareByBounds(s, ZERO);
  return c === null ? null : (c as -1 | 0 | 1);
}

const replaceX = (t: Term, x: string, by: Term): Term =>
  (t.t === 'sym' && t.name === x ? by : t.t === 'op' ? { ...t, args: t.args.map((a) => replaceX(a, x, by)) } : t);

/** A limit with the steps that justify it; value null when it could not be computed. */
export interface Found { value: Value | null; steps: Proof[] }

/**
 * The limit of g (an expression in x, the other objects being constants) as x
 * goes to the point, from one side (or at ±∞).
 */
export async function oneSided(g: Term, x: string, pt: Point, ctx: LimitContext): Promise<Found> {
  const steps: Proof[] = [];
  const value = await limitOf(g, x, pt, ctx, steps);
  if (value && value.kind === 'bounded') {
    const osc = await oscillation(g, x, pt, ctx);
    if (osc) return { value: osc.value, steps: [...steps, osc.step] };
  }
  if (value && value.kind !== 'bounded') return { value, steps };
  // Giac, as a last resort, on the whole expression.
  const byGiac = await giacLimit(g, x, pt);
  if (byGiac) return { value: byGiac, steps: [note(`lim ${show(g)} = ${valueText(byGiac)} as ${x} → ${pointText(pt)}`, 'Computer algebra (Giac)')] };
  return { value: null, steps };
}

async function giacLimit(g: Term, x: string, pt: Point): Promise<Value | null> {
  const point = pt.inf ? (pt.inf > 0 ? '+inf' : '-inf') : pt.at!;
  const r = await limitByGiac(g, x, point, pt.inf ? 0 : pt.side);
  if (!r) return null;
  if (r === '+inf') return { kind: 'inf', sign: 1 };
  if (r === '-inf') return { kind: 'inf', sign: -1 };
  return { kind: 'finite', v: r, approach: 0 };
}

/** c + k·sin(u) or c + k·cos(u), k ≠ 0, u → ±∞: no limit (two sequences give different values). */
async function oscillation(g: Term, x: string, pt: Point, ctx: LimitContext): Promise<{ value: Value; step: Proof } | null> {
  // g = c + k·f(u): peel additive constants and constant factors.
  let t = g;
  for (;;) {
    if (t.t !== 'op') return null;
    if ((t.op === 'add' || t.op === 'sub') && !symbolsOf(t.args[0]).has(x)) { t = t.args[1]; continue; }
    if ((t.op === 'add' || t.op === 'sub') && !symbolsOf(t.args[1]).has(x)) { t = t.args[0]; continue; }
    if (t.op === 'neg') { t = t.args[0]; continue; }
    if (t.op === 'mul' && !symbolsOf(t.args[0]).has(x)) { if ((await signOf(t.args[0], ctx)) === 0) return null; t = t.args[1]; continue; }
    if (t.op === 'mul' && !symbolsOf(t.args[1]).has(x)) { if ((await signOf(t.args[1], ctx)) === 0) return null; t = t.args[0]; continue; }
    break;
  }
  if (t.t !== 'op' || (t.op !== 'fn:sin' && t.op !== 'fn:cos')) return null;
  const u = await limitOf(t.args[0], x, pt, ctx, []);
  if (!u || u.kind !== 'inf') return null;
  const f = t.op.slice(3);
  const a = f === 'sin' ? ['2nπ', 'π/2 + 2nπ'] : ['2nπ', 'π + 2nπ'];
  const why = `${show(t)} takes the values ${f === 'sin' ? '0 and 1' : '1 and -1'} for ${show(t.args[0])} = ${a[0]} and ${a[1]}, as close to ${pointText(pt)} as wanted (${show(t.args[0])} → ${u.sign > 0 ? '+∞' : '-∞'}, continuous)`;
  return { value: { kind: 'none', why }, step: note(`${show(g)} has no limit as ${x} → ${pointText(pt)}`, `Oscillation: ${why}`) };
}

// ------------------------------------------------------------------ the recursive rules

/**
 * The limit of t by the rules (continuity, operations, then the indeterminate
 * forms), the steps appended; null when the rules do not conclude.
 */
async function limitOf(t: Term, x: string, pt: Point, ctx: LimitContext, steps: Proof[]): Promise<Value | null> {
  if (!symbolsOf(t).has(x)) return { kind: 'finite', v: t, approach: 0 };
  if (t.t === 'sym') return pt.inf ? { kind: 'inf', sign: pt.inf } : { kind: 'finite', v: pt.at!, approach: pt.side };
  if (t.t !== 'op') return null;
  const direct = await combine(t, x, pt, ctx, steps);
  if (direct === 'indeterminate' || direct === null) return indeterminate(t, x, pt, ctx, steps, direct === 'indeterminate');
  return direct;
}

/** An operation on the limits of the arguments; 'indeterminate' for ∞ - ∞, 0·∞, 0/0, ∞/∞. */
async function combine(t: Extract<Term, { t: 'op' }>, x: string, pt: Point, ctx: LimitContext, steps: Proof[]): Promise<Value | 'indeterminate' | null> {
  const L = (u: Term) => limitOf(u, x, pt, ctx, steps);
  const finite = async (v: Term, approach: -1 | 0 | 1 = 0): Promise<Value> => ({ kind: 'finite', v: await ctx.simplify(fold(v)), approach });
  switch (t.op) {
    case 'add': case 'sub': {
      const a = await L(t.args[0]);
      const b0 = await L(t.args[1]);
      if (!a || !b0) return null;
      const b = t.op === 'sub' ? negate(b0) : b0;
      if (a.kind === 'none' || b.kind === 'none') return null;
      if (a.kind === 'finite' && b.kind === 'finite') {
        const ap = a.approach === b.approach ? a.approach : !symbolsOf(t.args[0]).has(x) ? b.approach : !symbolsOf(t.args[1]).has(x) ? a.approach : 0;
        return finite(op('add', a.v, b.v), ap);
      }
      if (a.kind === 'inf' && b.kind === 'inf') return a.sign === b.sign ? a : 'indeterminate';
      if (a.kind === 'inf') return a; // ∞ + a number, or + a bounded quantity
      if (b.kind === 'inf') return b;
      return { kind: 'bounded' };
    }
    case 'neg': {
      const a = await L(t.args[0]);
      return a && negate(a);
    }
    case 'mul': {
      const a = await L(t.args[0]);
      const b = await L(t.args[1]);
      if (!a || !b || a.kind === 'none' || b.kind === 'none') return null;
      if (a.kind === 'finite' && b.kind === 'finite') {
        const [sa, sb] = [await signOf(a.v, ctx), await signOf(b.v, ctx)];
        let ap: -1 | 0 | 1 = 0;
        if (sa === 0 && sb !== null && sb !== 0) ap = (a.approach * sb) as -1 | 0 | 1;
        if (sb === 0 && sa !== null && sa !== 0) ap = (b.approach * sa) as -1 | 0 | 1;
        return finite(op('mul', a.v, b.v), ap);
      }
      const [f, other] = a.kind === 'finite' ? [a, b] : b.kind === 'finite' ? [b, a] : [null, null];
      if (f && other && f.kind === 'finite') {
        const s = await signOf(f.v, ctx);
        if (other.kind === 'inf') {
          if (s === null) return null;
          return s === 0 ? 'indeterminate' : { kind: 'inf', sign: (s * other.sign) as 1 | -1 };
        }
        // A bounded quantity times one going to 0 goes to 0.
        if (other.kind === 'bounded' && s === 0) {
          steps.push(note(`${show(t)} → 0 as ${x} → ${pointText(pt)}`, 'A bounded quantity times one that goes to 0 goes to 0 (squeeze theorem)'));
          return { kind: 'finite', v: ZERO, approach: 0 };
        }
        return other.kind === 'bounded' ? { kind: 'bounded' } : null;
      }
      if (a.kind === 'inf' && b.kind === 'inf') return { kind: 'inf', sign: (a.sign * b.sign) as 1 | -1 };
      return null;
    }
    case 'div': {
      const a = await L(t.args[0]);
      const b = await L(t.args[1]);
      if (!a || !b || a.kind === 'none' || b.kind === 'none') return null;
      if (b.kind === 'finite') {
        const sb = await signOf(b.v, ctx);
        if (sb === null) return null;
        if (sb !== 0) {
          if (a.kind === 'finite') {
            const sa = await signOf(a.v, ctx);
            const ap = sa === 0 ? ((a.approach * sb) as -1 | 0 | 1) : 0;
            return finite(op('div', a.v, b.v), ap);
          }
          if (a.kind === 'inf') return { kind: 'inf', sign: (a.sign * sb) as 1 | -1 };
          return { kind: 'bounded' };
        }
        // Division by a quantity going to 0.
        if (a.kind === 'finite') {
          const sa = await signOf(a.v, ctx);
          if (sa === null) return null;
          if (sa === 0) return 'indeterminate'; // 0/0
          if (b.approach === 0) return 'indeterminate';
          steps.push(note(`${show(t)} → ${sa * b.approach > 0 ? '+∞' : '-∞'} as ${x} → ${pointText(pt)}`, `${show(t.args[0])} → ${show(a.v)} and ${show(t.args[1])} → 0${b.approach > 0 ? '⁺' : '⁻'}`));
          return { kind: 'inf', sign: (sa * b.approach) as 1 | -1 };
        }
        if (a.kind === 'inf') return b.approach === 0 ? null : { kind: 'inf', sign: (a.sign * b.approach) as 1 | -1 };
        return null;
      }
      if (b.kind === 'inf') {
        if (a.kind === 'finite') {
          const sa = await signOf(a.v, ctx);
          return { kind: 'finite', v: ZERO, approach: sa === null ? 0 : ((sa * b.sign) as -1 | 0 | 1) };
        }
        if (a.kind === 'bounded') {
          steps.push(note(`${show(t)} → 0 as ${x} → ${pointText(pt)}`, 'A bounded quantity divided by one that goes to ±∞ goes to 0 (squeeze theorem)'));
          return { kind: 'finite', v: ZERO, approach: 0 };
        }
        return 'indeterminate'; // ∞/∞
      }
      return null;
    }
    case 'pow': {
      const e = t.args[1];
      if (symbolsOf(e).has(x) || e.t !== 'num' || e.q !== 1n) return null; // u^v: through exp and ln, by the special rules
      const n = e.p;
      const a = await L(t.args[0]);
      if (!a || a.kind === 'none' || a.kind === 'bounded') return null;
      if (n === 0n) return { kind: 'finite', v: ONE, approach: 0 };
      if (n < 0n) return combine(op('div', ONE, op('pow', t.args[0], num(-n))) as Extract<Term, { t: 'op' }>, x, pt, ctx, steps);
      if (a.kind === 'inf') return { kind: 'inf', sign: (a.sign < 0 && n % 2n === 1n ? -1 : 1) };
      const s = await signOf(a.v, ctx);
      const ap: -1 | 0 | 1 = s === 0 ? (n % 2n === 0n ? (a.approach === 0 ? 0 : 1) : a.approach) : 0;
      return finite(op('pow', a.v, e), ap);
    }
    default: {
      if (!t.op.startsWith('fn:') || t.args.length !== 1) return null;
      const a = await L(t.args[0]);
      if (!a || a.kind === 'none') return null;
      return functionAt(t.op.slice(3), a, t, ctx);
    }
  }
}

/** The limit of f(u) from the limit of u, for the usual functions. */
async function functionAt(f: string, a: Value, t: Term, ctx: LimitContext): Promise<Value | null> {
  const value = async (v: Term, approach: -1 | 0 | 1 = 0): Promise<Value> => ({ kind: 'finite', v: await ctx.simplify(v), approach });
  if (a.kind === 'bounded') return f === 'abs' || f === 'sin' || f === 'cos' || f === 'arctan' ? { kind: 'bounded' } : null;
  const piHalf = op('div', op('pi'), num(2n));
  if (a.kind === 'inf') {
    switch (f) {
      case 'exp': return a.sign > 0 ? { kind: 'inf', sign: 1 } : { kind: 'finite', v: ZERO, approach: 1 };
      case 'ln': return a.sign > 0 ? { kind: 'inf', sign: 1 } : null;
      case 'sqrt': return a.sign > 0 ? { kind: 'inf', sign: 1 } : null;
      case 'abs': return { kind: 'inf', sign: 1 };
      case 'arctan': return { kind: 'finite', v: a.sign > 0 ? piHalf : op('neg', piHalf), approach: a.sign > 0 ? -1 : 1 };
      case 'sin': case 'cos': return { kind: 'bounded' };
    }
    return null;
  }
  if (a.kind !== 'finite') return null;
  const v = a.v;
  const s = await signOf(v, ctx);
  switch (f) {
    case 'exp': return value(op('fn:exp', v));
    case 'ln':
      if (s === 1) return value(op('fn:ln', v));
      if (s === 0 && a.approach === 1) return { kind: 'inf', sign: -1 };
      return null;
    case 'sqrt':
      if (s === 1) return value(op('fn:sqrt', v));
      if (s === 0 && a.approach === 1) return { kind: 'finite', v: ZERO, approach: 1 };
      return null;
    case 'abs': return s === 0 ? { kind: 'finite', v: ZERO, approach: 1 } : value(op('fn:abs', v));
    case 'sin': case 'cos': case 'arctan': return value(op(`fn:${f}`, v));
    case 'tan': {
      const c = await signOf(op('fn:cos', v), ctx);
      return c === null || c === 0 ? null : value(op('fn:tan', v));
    }
    case 'arcsin': case 'arccos': {
      const inside = compareByBounds(v, num(1n)) === -1 && compareByBounds(v, num(-1n)) === 1;
      return inside ? value(op(`fn:${f}`, v)) : null;
    }
  }
  return null;
}

function negate(v: Value): Value {
  if (v.kind === 'finite') return { kind: 'finite', v: fold(op('neg', v.v)), approach: (-v.approach) as -1 | 0 | 1 };
  if (v.kind === 'inf') return { kind: 'inf', sign: (-v.sign) as 1 | -1 };
  return v;
}

// ------------------------------------------------------------------ indeterminate forms

/** The special rules for a form the operations do not settle. */
async function indeterminate(t: Term, x: string, pt: Point, ctx: LimitContext, steps: Proof[], named: boolean): Promise<Value | null> {
  // 1. A rational function: exact.
  const rational = await rationalLimit(t, x, pt, ctx, steps);
  if (rational) return rational;
  // 2. The known limits, f(u)/u → 1 as u → 0, applied to a product or a quotient.
  const known = await knownLimit(t, x, pt, ctx, steps);
  if (known) return known;
  // 3. Growths compared: xⁿ, ⅇ^(k·x), ln(x)^m.
  const growth = await comparedGrowths(t, x, pt, ctx, steps);
  if (growth) return growth;
  return null;
}

/** N/D, N and D polynomials in x: the dominant terms at ±∞, the pole's order at a. */
async function rationalLimit(t: Term, x: string, pt: Point, ctx: LimitContext, steps: Proof[]): Promise<Value | null> {
  const others = [...symbolsOf(t)].filter((s) => s !== x);
  if (others.length) return null;
  const isRational = (u: Term): boolean => u.t === 'num' || u.t === 'sym' || (u.t === 'op' && (['add', 'sub', 'mul', 'neg', 'div'].includes(u.op) ? u.args.every(isRational) : u.op === 'pow' && u.args[1].t === 'num' && u.args[1].q === 1n && isRational(u.args[0])));
  if (!isRational(t)) return null;
  const frac = await fractionOf(t);
  if (!frac) return null;
  const [N, D] = frac;
  if (!isPolynomial(N) || !isPolynomial(D)) return null;
  const pn = await polynomialIn(N, x);
  const pd = await polynomialIn(D, x);
  if (!pn || !pd) return null;
  const shown = (u: Term) => show(u);
  if (pt.inf) {
    // The dominant terms: aₙxⁿ/b_m x^m.
    const [an, bm] = [pn.coefficients[0], pd.coefficients[0]];
    const ratio = await ctx.simplify(fold(op('div', an, bm)));
    const d = pn.degree - pd.degree;
    const c = fold(op('div', an, bm));
    const xd = `${x}${d === 1 ? '' : `^${d}`}`;
    const unit = c.t === 'num' && c.q === 1n && (c.p === 1n || c.p === -1n);
    const power = d === 0 ? show(c) : unit ? `${c.t === 'num' && c.p < 0n ? '-' : ''}${xd}` : `${show(c)}·${xd}`;
    const label = `Dominant terms at ${pt.inf > 0 ? '+∞' : '-∞'}: it behaves as ${power}`;
    const s = await signOf(ratio, ctx);
    if (s === null) return null;
    let value: Value;
    if (d > 0) value = { kind: 'inf', sign: (s * (pt.inf < 0 && d % 2 === 1 ? -1 : 1)) as 1 | -1 };
    else if (d === 0) value = { kind: 'finite', v: ratio, approach: 0 };
    else value = { kind: 'finite', v: ZERO, approach: (s * (pt.inf < 0 && -d % 2 === 1 ? -1 : 1)) as -1 | 1 };
    steps.push(note(`${show(t)} → ${valueText(value)}`, label));
    return value;
  }
  const a = pt.at!;
  const at = (P: Term) => ctx.simplify(fold(replaceX(P, x, a)));
  const Na = await at(N);
  const Da = await at(D);
  const sd = await signOf(Da, ctx);
  if (sd === null) return null;
  if (sd !== 0) {
    const v = await ctx.simplify(fold(op('div', Na, Da)));
    // Nothing to show for a constant (x/x): the step would say nothing.
    if (symbolsOf(N).size || symbolsOf(D).size) {
      const simpler = D.t === 'num' && D.p === D.q ? N : op('div', N, D);
      steps.push(note(`${show(t)} = ${shown(simpler)} → ${show(v)}`, `Simplified (Giac), then continuity at ${show(a)}`));
    }
    return { kind: 'finite', v, approach: 0 };
  }
  // A pole: D ~ c·(x - a)^m with c = D^(m)(a)/m!, N(a) ≠ 0 after simplification.
  const m = await rootOrder(D, x, a);
  const sn = await signOf(Na, ctx);
  if (!m || sn === null || sn === 0) return null;
  const leading = await leadingCoefficient(D, x, a, m, ctx);
  if (!leading) return null;
  const sc = await signOf(leading, ctx);
  if (sc === null || sc === 0) return null;
  const sideSign = m % 2 === 0 ? 1 : pt.side;
  if (sideSign === 0) return null; // both sides: handled by the caller, side by side
  const sign = (sn * sc * sideSign) as 1 | -1;
  steps.push(note(`${show(t)} = (${shown(N)})/(${shown(D)}) → ${sign > 0 ? '+∞' : '-∞'}`, `Rational function: ${show(a)} is a root of order ${m} of the denominator, the numerator is ${show(Na)} there`));
  return { kind: 'inf', sign };
}

/** D^(m)(a)/m!, the coefficient of (x - a)^m in D. */
async function leadingCoefficient(D: Term, x: string, a: Term, m: number, ctx: LimitContext): Promise<Term | null> {
  // D(x) = (x - a)^m·Q(x), Q(a) = D^(m)(a)/m!: through the quotient by (x - a)^m.
  const q = await fractionOf(op('div', D, op('pow', op('sub', { t: 'sym', name: x }, a), num(BigInt(m)))));
  if (!q) return null;
  return ctx.simplify(fold(op('div', replaceX(q[0], x, a), replaceX(q[1], x, a))));
}

/** f(u)/u → 1 as u → 0 (sin, tan, arcsin, arctan, ln(1 + u), ⅇ^u - 1), (1 - cos u)/u² → 1/2, in a product or a quotient. */
async function knownLimit(t: Term, x: string, pt: Point, ctx: LimitContext, steps: Proof[]): Promise<Value | null> {
  if (t.t !== 'op' || (t.op !== 'div' && t.op !== 'mul')) return null;
  for (const [i, j] of [[0, 1], [1, 0]]) {
    if (t.op === 'div' && i === 1) continue; // the known factor on top
    const F = t.args[i];
    const rest = t.args[j];
    const k = knownFactor(F);
    if (!k) continue;
    const u = await limitOf(k.u, x, pt, ctx, []);
    if (!u || u.kind !== 'finite' || (await signOf(u.v, ctx)) !== 0) continue;
    // F = (F/u^p)·u^p: F/u^p → c, and the rest becomes u^p/rest (or u^p·rest).
    const up = k.power === 1 ? k.u : op('pow', k.u, num(BigInt(k.power)));
    const other = t.op === 'div' ? op('div', up, rest) : op('mul', up, rest);
    const r = await limitOf(other, x, pt, ctx, steps);
    if (!r || r.kind === 'none' || r.kind === 'bounded') continue;
    steps.push(note(`${show(op('div', F, k.power === 1 ? k.u : op('pow', k.u, num(BigInt(k.power)))))} → ${show(k.c)} as ${x} → ${pointText(pt)}`, `Known limit: ${k.rule}, with u = ${show(k.u)} → 0`));
    if (r.kind === 'inf') return { kind: 'inf', sign: (r.sign * (compareByBounds(k.c, ZERO) ?? 1)) as 1 | -1 };
    return { kind: 'finite', v: await ctx.simplify(fold(op('mul', k.c, r.v))), approach: 0 };
  }
  return null;
}

/** sin(u), tan(u), … as F with F/u^p → c as u → 0. */
function knownFactor(F: Term): { u: Term; power: number; c: Term; rule: string } | null {
  if (F.t !== 'op') return null;
  const one = ONE;
  switch (F.op) {
    case 'fn:sin': return { u: F.args[0], power: 1, c: one, rule: 'sin(u)/u → 1 as u → 0' };
    case 'fn:tan': return { u: F.args[0], power: 1, c: one, rule: 'tan(u)/u → 1 as u → 0' };
    case 'fn:arcsin': return { u: F.args[0], power: 1, c: one, rule: 'arcsin(u)/u → 1 as u → 0' };
    case 'fn:arctan': return { u: F.args[0], power: 1, c: one, rule: 'arctan(u)/u → 1 as u → 0' };
    case 'fn:ln': return { u: fold(op('sub', F.args[0], one)), power: 1, c: one, rule: 'ln(1 + u)/u → 1 as u → 0' };
    case 'sub': {
      const [a, b] = F.args;
      if (a.t === 'op' && a.op === 'fn:exp' && key(b) === key(one)) return { u: a.args[0], power: 1, c: one, rule: '(ⅇ^u - 1)/u → 1 as u → 0' };
      if (key(a) === key(one) && b.t === 'op' && b.op === 'fn:cos') return { u: b.args[0], power: 2, c: num(1n, 2n), rule: '(1 - cos(u))/u² → 1/2 as u → 0' };
      return null;
    }
  }
  return null;
}

/**
 * c·x^p·ⅇ^(k·x)·ln(x)^q at +∞ (or -∞ for the exponential and power alone) and
 * at 0⁺ (x^p·ln(x)^q): the exponential wins over the power, the power over ln.
 */
async function comparedGrowths(t: Term, x: string, pt: Point, ctx: LimitContext, steps: Proof[]): Promise<Value | null> {
  const atZero = !pt.inf && pt.at && (await signOf(pt.at, ctx)) === 0 && pt.side === 1;
  if (!(pt.inf || atZero)) return null;
  // The monomial: exponents of x, of ⅇ^x (k), of ln(x) (q), and a constant.
  type Mono = { c: Term; p: Term; k: Term; q: Term };
  const unit: Mono = { c: ONE, p: ZERO, k: ZERO, q: ZERO };
  const times = (a: Mono, b: Mono, sign = 1): Mono => ({
    c: fold(sign > 0 ? op('mul', a.c, b.c) : op('div', a.c, b.c)),
    p: fold(op(sign > 0 ? 'add' : 'sub', a.p, b.p)), k: fold(op(sign > 0 ? 'add' : 'sub', a.k, b.k)), q: fold(op(sign > 0 ? 'add' : 'sub', a.q, b.q)),
  });
  const scale = (a: Mono, n: Term): Mono => ({ c: fold(op('pow', a.c, n)), p: fold(op('mul', a.p, n)), k: fold(op('mul', a.k, n)), q: fold(op('mul', a.q, n)) });
  const mono = (u: Term): Mono | null => {
    if (!symbolsOf(u).has(x)) return { ...unit, c: u };
    if (u.t === 'sym') return { ...unit, p: ONE };
    if (u.t !== 'op') return null;
    switch (u.op) {
      case 'mul': { const a = mono(u.args[0]); const b = mono(u.args[1]); return a && b && times(a, b); }
      case 'div': { const a = mono(u.args[0]); const b = mono(u.args[1]); return a && b && times(a, b, -1); }
      case 'neg': { const a = mono(u.args[0]); return a && { ...a, c: fold(op('neg', a.c)) }; }
      case 'pow': { const a = mono(u.args[0]); return a && !symbolsOf(u.args[1]).has(x) && u.args[1].t === 'num' ? scale(a, u.args[1]) : null; }
      case 'fn:sqrt': { const a = mono(u.args[0]); return a && scale(a, num(1n, 2n)); }
      case 'fn:exp': {
        // ⅇ^(k·x)
        const e = u.args[0];
        if (e.t === 'sym' && e.name === x) return { ...unit, k: ONE };
        if (e.t === 'op' && e.op === 'mul' && !symbolsOf(e.args[0]).has(x) && e.args[1].t === 'sym') return { ...unit, k: e.args[0] };
        if (e.t === 'op' && e.op === 'neg' && e.args[0].t === 'sym') return { ...unit, k: num(-1n) };
        return null;
      }
      case 'fn:ln': return u.args[0].t === 'sym' && u.args[0].name === x ? { ...unit, q: ONE } : null;
    }
    return null;
  };
  const m = mono(t);
  if (!m) return null;
  const [sk, sp, sq, sc] = [await signOf(m.k, ctx), await signOf(m.p, ctx), await signOf(m.q, ctx), await signOf(m.c, ctx)];
  if (sk === null || sp === null || sq === null || !sc) return null;
  // Which factor decides.
  let sign: number;
  let what: string;
  const powerOnly = sk === 0 && sq === 0;
  if (pt.inf) {
    if (sk !== 0) { sign = sk * pt.inf; what = 'the exponential wins over powers and logarithms'; }
    else if (sp !== 0) { if (pt.inf < 0 && sq !== 0) return null; sign = sp; what = 'the power wins over the logarithm'; }
    else return null;
  } else {
    if (sk !== 0) return null;
    if (sp !== 0) {
      sign = -sp;
      const c = await ctx.simplify(m.c);
      const power = show(op('pow', { t: 'sym', name: x }, m.p));
      what = powerOnly ? `it is ${c.t === 'num' && c.p === c.q ? power : `${show(c)}·${power}`}` : 'at 0⁺, the power wins over the logarithm';
    }
    else return null;
  }
  if (sign === 0) return null;
  if (sk === 0 && sp === 0 && sq === 0) return null;
  // Exponent of the dominant factor > 0: the factor → +∞ (at +∞), < 0: → 0.
  const goesToInfinity = sign > 0;
  if (!goesToInfinity) {
    steps.push(note(`${show(t)} → 0 as ${x} → ${pointText(pt)}`, powerOnly && atZero ? `Power: ${what}` : `Compared growths: ${what}`));
    return { kind: 'finite', v: ZERO, approach: 0 };
  }
  // The sign at the end: c, times the signs of x^p (at -∞) and ln(x)^q (at 0⁺).
  let s = sc;
  if (pt.inf && pt.inf < 0 && m.p.t === 'num' && m.p.q === 1n && m.p.p % 2n !== 0n) s = -s as -1 | 1;
  if (atZero && m.q.t === 'num' && m.q.q === 1n && m.q.p % 2n !== 0n) s = -s as -1 | 1;
  steps.push(note(`${show(t)} → ${s > 0 ? '+∞' : '-∞'} as ${x} → ${pointText(pt)}`, powerOnly && atZero ? `Power: ${what}` : `Compared growths: ${what}`));
  return { kind: 'inf', sign: s as 1 | -1 };
}

export { replaceX };
