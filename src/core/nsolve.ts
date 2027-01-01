/*
 * nsolve for equations that are not polynomial (cos(x) = x, exp(x) = 3 - x),
 * with certified results, on a bounded interval [A, B].
 *
 * φ = left side - right side is enclosed on pieces of [A, B] (interval
 * arithmetic, every bound guaranteed):
 *   - 0 is not in the enclosure of φ on a piece: no solution there;
 *   - φ' (by Giac) does not vanish on a piece and φ changes sign between its
 *     ends: exactly one solution (intermediate value theorem, strict
 *     monotonicity), narrowed by bisection until it rounds to the digits asked;
 *   - otherwise the piece is cut in two, down to a limit.
 * What is left is checked exactly: a value c (from solve, or a simple number)
 * with φ(c) = 0 and φ'(c) = 0, and φ'' that does not vanish around it, is a
 * double root, the only one there. Anything still undecided is an error that
 * lists the certified roots and the zones left, so that the user can narrow
 * the interval.
 */
import { derivativeOf } from '../cas/giac';
import type { Proof } from './kb';
import { enclose, type Interval, type Q } from './intervals';
import { roundSignificant } from './realroots';
import { fold, op, show, symbolsOf, type Term } from './terms';

export class NSolveError extends Error {}

const ZERO: Q = { p: 0n, q: 1n };
const gcd = (a: bigint, b: bigint): bigint => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
const q = (p: bigint, d = 1n): Q => { if (d < 0n) [p, d] = [-p, -d]; const g = gcd(p, d) || 1n; return { p: p / g, q: d / g }; };
const add = (a: Q, b: Q) => q(a.p * b.q + b.p * a.q, a.q * b.q);
const sub = (a: Q, b: Q) => q(a.p * b.q - b.p * a.q, a.q * b.q);
const mul = (a: Q, b: Q) => q(a.p * b.p, a.q * b.q);
const cmp = (a: Q, b: Q) => { const d = a.p * b.q - b.p * a.q; return d < 0n ? -1 : d > 0n ? 1 : 0; };
const mid = (a: Q, b: Q) => mul(add(a, b), q(1n, 2n));
const qTerm = (a: Q): Term => ({ t: 'num', p: a.p, q: a.q });
/** A simple rational between a and b (the one with the smallest denominator, up to 2^k), for readable cut points. */
function between(a: Q, b: Q): Q {
  const floorDiv = (n: bigint, d: bigint) => (n >= 0n ? n / d : -((-n + d - 1n) / d));
  for (let d = 1n; d <= 1n << 20n; d *= 2n) {
    const c = q(floorDiv(a.p * d, a.q) + 1n, d); // the first multiple of 1/d above a
    if (cmp(c, b) < 0 && cmp(a, c) < 0) {
      // Not too close to an end: a piece keeps a reasonable shape.
      const third = mul(sub(b, a), q(1n, 4n));
      if (cmp(sub(c, a), third) >= 0 && cmp(sub(b, c), third) >= 0) return c;
    }
  }
  return mid(a, b);
}

const note = (text: string, label: string, children: Proof[] = []): Proof =>
  ({ prop: { t: 'num', p: 0n, q: 1n }, text, kind: 'decider', label, children });

/** Sign of an enclosure: 1, -1, 0 for an exact 0, or null if it contains 0 without being 0. */
function signOf(i: Interval | null): -1 | 0 | 1 | null {
  if (!i) return null;
  if (cmp(i.lo, ZERO) > 0) return 1;
  if (cmp(i.hi, ZERO) < 0) return -1;
  if (cmp(i.lo, ZERO) === 0 && cmp(i.hi, ZERO) === 0) return 0;
  return null;
}

export interface NumericContext {
  /** Decides a closed proposition exactly (Giac included). */
  decide(p: Term): Promise<'True' | 'False' | null>;
  /** Exact solutions of the equation, if solve finds them (to check double roots). */
  exact(): Promise<Term[]>;
}

/** The decimal shown for a rounded value: 0.7390851332. */
function decimalTerm(v: { value: Q; places: number }): Term {
  return { t: 'num', p: v.value.p, q: v.value.q, decimals: v.places } as Term;
}

/** A root: its rounded value, where it is (`lo` ≤ root ≤ `hi`), the step that proves it. */
export interface Root { value: Term; at: Q; lo: Q; hi: Q }
interface Found extends Root { proof: Proof }

/**
 * The solutions of φ = 0 on [A, B] (both ends included), each rounded to
 * `digits` significant digits, with the steps of the proof. Throws NSolveError
 * with the certified roots and the uncertain zones when it cannot conclude.
 */
export async function certifiedRoots(phi: Term, x: string, A: Q, B: Q, digits: number, ctx: NumericContext): Promise<{ values: Term[]; roots: Root[]; steps: Proof[] }> {
  const d1 = await derivativeOf(phi, x);
  if (!d1) throw new NSolveError('nsolve: Giac could not differentiate the equation');
  const on = (t: Term, lo: Q, hi: Q) => enclose(t, new Map([[x, { lo, hi }]]));
  const at = (t: Term, v: Q) => on(t, v, v);
  const found: Found[] = [];
  const uncertain: [Q, Q][] = [];
  const minWidth = mul(sub(B, A), q(1n, 1n << 30n));
  // Pieces to look at, left to right.
  const todo: [Q, Q][] = [[A, B]];
  let budget = 40000;
  while (todo.length) {
    const [a, b] = todo.shift()!;
    if (--budget < 0) { uncertain.push([a, b]); continue; }
    const F = on(phi, a, b);
    const s = signOf(F);
    if (s === 1 || s === -1) continue; // no solution on [a, b]
    const split = () => {
      if (cmp(sub(b, a), minWidth) <= 0) { uncertain.push([a, b]); return; }
      const m = between(a, b);
      todo.unshift([a, m], [m, b]);
    };
    if (!F) { split(); continue; }
    const D = on(d1, a, b);
    const ds = signOf(D);
    if (ds !== 1 && ds !== -1) { split(); continue; }
    // φ strictly monotonic on [a, b]: at most one solution.
    const sa = signOf(at(phi, a));
    const sb = signOf(at(phi, b));
    if (sa === null || sb === null) { split(); continue; }
    if (sa === 0 || sb === 0) {
      // An exact root at an end: recorded once (the next piece starts there).
      const v = sa === 0 ? a : b;
      if (!found.some((f) => cmp(f.at, v) === 0)) {
        const r = roundSignificant(v, digits);
        found.push({ value: decimalTerm(r), at: v, lo: v, hi: v, proof: note(`${x} = ${show(qTerm(v))}, rounded to ${show(decimalTerm(r))}`, `φ(${show(qTerm(v))}) = 0, exactly`) });
      }
      continue;
    }
    if (sa === sb) continue; // monotonic, same sign at both ends: no solution
    // Exactly one solution in ]a, b[: narrowed until both ends round alike.
    let [lo, hi] = [a, b];
    let rounded: { value: Q; places: number } | null = null;
    for (let i = 0; i < 400; i++) {
      const rl = roundSignificant(lo, digits);
      const rh = roundSignificant(hi, digits);
      if (cmp(rl.value, rh.value) === 0) { rounded = rl; break; }
      const m = mid(lo, hi);
      const sm = signOf(at(phi, m));
      if (sm === 0) { lo = m; hi = m; continue; }
      if (sm === null) {
        // |φ(m)| below the precision of the enclosures: the root is within 10^-39/|φ'| of m.
        const dmin = D!.lo.p > 0n ? D!.lo : q(-D!.hi.p, D!.hi.q);
        const e = mul(q(1n, 10n ** 39n), q(dmin.q, dmin.p));
        [lo, hi] = [sub(m, e), add(m, e)];
        const r1 = roundSignificant(lo, digits);
        if (cmp(r1.value, roundSignificant(hi, digits).value) === 0) rounded = r1;
        break;
      }
      if (sm === sa) lo = m; else hi = m;
    }
    if (!rounded) { uncertain.push([a, b]); continue; }
    const value = decimalTerm(rounded);
    const dir = ds > 0 ? "φ' > 0" : "φ' < 0";
    found.push({
      value, at: mid(lo, hi), lo, hi,
      proof: note(`a solution, rounded to ${show(value)}`, `Exactly one in [${show(qTerm(a))}, ${show(qTerm(b))}]: φ(${show(qTerm(a))}) ${sa > 0 ? '>' : '<'} 0, φ(${show(qTerm(b))}) ${sb > 0 ? '>' : '<'} 0 and ${dir} there (intermediate value theorem, strict monotonicity)`),
    });
  }
  // The zones left: merged, then checked for a double root.
  const zones: [Q, Q][] = [];
  for (const z of uncertain.sort((u, v) => cmp(u[0], v[0]))) {
    const last = zones[zones.length - 1];
    if (last && cmp(z[0], last[1]) <= 0) last[1] = cmp(z[1], last[1]) > 0 ? z[1] : last[1];
    else zones.push([z[0], z[1]]);
  }
  const left: [Q, Q][] = [];
  if (zones.length) {
    // φ'', φ''', φ'''': for a root of order 2 to 4.
    const higher: Term[] = [d1];
    for (let k = 2; k <= 4; k++) {
      const d = await derivativeOf(higher[higher.length - 1], x);
      if (!d) break;
      higher.push(d);
    }
    const exact = await ctx.exact().catch(() => [] as Term[]);
    for (const [a, b] of zones) {
      const multiple = await multipleRoot(phi, higher, x, a, b, exact, ctx);
      if (!multiple) { left.push([a, b]); continue; }
      const r = enclose(multiple.c);
      const v = r ? roundSignificant(r.lo, digits) : null;
      const kind = multiple.order === 2 ? 'a double root' : `a root of order ${multiple.order}`;
      found.push({ value: v ? decimalTerm(v) : multiple.c, at: r ? r.lo : a, lo: a, hi: b, proof: note(`${x} = ${show(multiple.c)}, ${kind}${v ? `, rounded to ${show(decimalTerm(v))}` : ''}`, multiple.why) });
    }
  }
  found.sort((u, v) => cmp(u.at, v.at));
  if (left.length) {
    const fmt = (z: [Q, Q]) => `[${show(decimalTerm(roundSignificant(z[0], 10)))}, ${show(decimalTerm(roundSignificant(z[1], 10)))}]`;
    const sure = found.length ? found.map((f) => `${x} ≈ ${show(f.value)}`).join(', ') : 'none';
    // A zone where φ cannot be evaluated at all: a point where the equation is not defined (a pole of tan…).
    const why = (z: [Q, Q]) => (on(phi, z[0], z[1]) === null ? 'the equation is not defined at some point there' : 'a multiple root, or two close roots?');
    throw new NSolveError(`nsolve: cannot certify every solution in [${show(qTerm(A))}, ${show(qTerm(B))}].\n`
      + `Certified: ${sure}\n`
      + `Not certified: ${left.map((z) => `${fmt(z)} (${why(z)})`).join(', ')}\n`
      + `Restrict ${x} to exclude these zones.`);
  }
  const steps = found.map((f) => f.proof);
  steps.push(note(`no other solution in [${show(qTerm(A))}, ${show(qTerm(B))}]`, 'Interval arithmetic: φ ≠ 0 on every other piece'));
  return { values: found.map((f) => f.value), roots: found.map(({ value, at, lo, hi }) => ({ value, at, lo, hi })), steps };
}

/**
 * A multiple root in [a, b]: an exact c (a solution from solve, or a simple
 * number) with φ(c) = φ'(c) = … = φ^(k-1)(c) = 0 and φ^(k) of constant sign on
 * [a, b]. Then φ^(k-1) is strictly monotonic and vanishes only at c, and going
 * down, each derivative is monotonic on each side of c and vanishes only at c:
 * c is the only zero of φ in [a, b]. `higher`: φ', φ'', φ''', φ^(4).
 */
async function multipleRoot(phi: Term, higher: Term[], x: string, a: Q, b: Q, exact: Term[], ctx: NumericContext): Promise<{ c: Term; order: number; why: string } | null> {
  // The first derivative of order ≥ 2 with a constant sign on [a, b].
  let order = 0;
  let sign: -1 | 0 | 1 | null = null;
  for (let k = 2; k <= higher.length; k++) {
    sign = signOf(enclose(higher[k - 1], new Map([[x, { lo: a, hi: b }]])));
    if (sign === 1 || sign === -1) { order = k; break; }
  }
  if (!order) return null;
  const inside = (c: Term) => {
    const r = enclose(c);
    return r && cmp(r.lo, a) >= 0 && cmp(r.hi, b) <= 0;
  };
  // Candidates: the exact solutions, then simple numbers and simple multiples of π.
  const candidates: Term[] = [...exact];
  for (const d of [1n, 2n, 3n, 4n, 6n]) {
    for (const scale of [{ t: 'num', p: 1n, q: 1n } as Term, op('pi')]) {
      const lo = enclose(op('div', op('mul', qTerm(a), { t: 'num', p: d, q: 1n }), scale));
      const hi = enclose(op('div', op('mul', qTerm(b), { t: 'num', p: d, q: 1n }), scale));
      if (!lo || !hi) continue;
      const from = lo.lo.p / lo.lo.q - 1n;
      const to = hi.hi.p / hi.hi.q + 1n;
      for (let n = from; n <= to && to - from < 50n; n++) candidates.push(fold(op('div', op('mul', { t: 'num', p: n, q: 1n }, scale), { t: 'num', p: d, q: 1n })));
    }
  }
  const replace = (t: Term, v: Term): Term => (t.t === 'sym' && t.name === x ? v : t.t === 'op' ? { ...t, args: t.args.map((u) => replace(u, v)) } : t);
  const zero: Term = { t: 'num', p: 0n, q: 1n };
  const primes = (k: number) => (k === 0 ? 'φ' : k <= 3 ? `φ${"'".repeat(k)}` : `φ^(${k})`);
  for (const c of candidates) {
    if (symbolsOf(c).size || !inside(c)) continue;
    let all = true;
    for (let k = 0; k < order && all; k++) {
      const f = k === 0 ? phi : higher[k - 1];
      if ((await ctx.decide(op('eq', replace(f, c), zero))) !== 'True') all = false;
    }
    if (!all) continue;
    const range = `[${show(decimalTerm(roundSignificant(a, 12)))}, ${show(decimalTerm(roundSignificant(b, 12)))}]`;
    const zeros = Array.from({ length: order }, (_, k) => `${primes(k)}(${show(c)})`).join(' = ');
    return { c, order, why: `${zeros} = 0 (exact), ${primes(order)} ${sign! > 0 ? '>' : '<'} 0 on ${range}: the only solution there` };
  }
  return null;
}

/**
 * A bound on x deduced from the equation x = g, when g is built from numbers
 * and bounded functions (sin, cos, arctan) with + - ·: |x| ≤ the bound of g.
 */
export function boundFromEquation(left: Term, right: Term, x: string): { A: Q; B: Q; why: string } | null {
  const isX = (t: Term) => t.t === 'sym' && t.name === x;
  const g = isX(left) ? right : isX(right) ? left : isolated(op('sub', left, right), x);
  if (!g) return null;
  const range = (t: Term): Interval | null => {
    if (t.t === 'num' || (t.t === 'op' && (t.op === 'pi' || t.op === 'euler'))) return enclose(t);
    if (t.t !== 'op') return null;
    if (t.op === 'fn:sin' || t.op === 'fn:cos') return { lo: q(-1n), hi: q(1n) };
    if (t.op === 'fn:arctan') return { lo: q(-16n, 10n), hi: q(16n, 10n) };
    const parts = t.args.map(range);
    if (parts.some((p) => !p)) return null;
    const [u, v] = parts as Interval[];
    const prods = (i: Interval, j: Interval) => [mul(i.lo, j.lo), mul(i.lo, j.hi), mul(i.hi, j.lo), mul(i.hi, j.hi)];
    const lo = (xs: Q[]) => xs.reduce((m, y) => (cmp(y, m) < 0 ? y : m));
    const hi = (xs: Q[]) => xs.reduce((m, y) => (cmp(y, m) > 0 ? y : m));
    switch (t.op) {
      case 'add': return { lo: add(u.lo, v.lo), hi: add(u.hi, v.hi) };
      case 'sub': return { lo: sub(u.lo, v.hi), hi: sub(u.hi, v.lo) };
      case 'neg': return { lo: q(-u.hi.p, u.hi.q), hi: q(-u.lo.p, u.lo.q) };
      case 'mul': return { lo: lo(prods(u, v)), hi: hi(prods(u, v)) };
      case 'div': {
        // By an interval that does not contain 0: times [1/b, 1/a].
        if (!(v.lo.p > 0n || v.hi.p < 0n)) return null;
        const inv = (a: Q): Q => (a.p < 0n ? q(-a.q, -a.p) : q(a.q, a.p));
        const w: Interval = { lo: inv(v.hi), hi: inv(v.lo) };
        return { lo: lo(prods(u, w)), hi: hi(prods(u, w)) };
      }
    }
    return null;
  };
  const r = range(g);
  if (!r) return null;
  // Bounds rounded outwards to simple numbers: [-1, 1] for cos.
  const floorQ = (a: Q) => q(a.p >= 0n ? a.p / a.q : -((-a.p + a.q - 1n) / a.q));
  const ceilQ = (a: Q) => q(-floorQ(q(-a.p, a.q)).p);
  return { A: floorQ(r.lo), B: ceilQ(r.hi), why: `${x} = ${show(g)}, and ${show(g)} lies in [${show(qTerm(floorQ(r.lo)))}, ${show(qTerm(ceilQ(r.hi)))}]` };
}

/**
 * x alone, from φ = c·x + h = 0 with c a nonzero rational and x nowhere else
 * but inside h's functions (x + cos(x) = 0: x = -cos(x)); null otherwise.
 */
function isolated(phi: Term, x: string): Term | null {
  const terms: { t: Term; sign: 1 | -1 }[] = [];
  const split = (t: Term, sign: 1 | -1) => {
    if (t.t === 'op' && t.op === 'add') { split(t.args[0], sign); split(t.args[1], sign); return; }
    if (t.t === 'op' && t.op === 'sub') { split(t.args[0], sign); split(t.args[1], sign === 1 ? -1 : 1); return; }
    if (t.t === 'op' && t.op === 'neg') { split(t.args[0], sign === 1 ? -1 : 1); return; }
    terms.push({ t, sign });
  };
  split(phi, 1);
  let c: Q = q(0n);
  const rest: Term[] = [];
  for (const { t, sign } of terms) {
    const k = t.t === 'sym' && t.name === x ? q(1n)
      : t.t === 'op' && t.op === 'mul' && t.args[0].t === 'num' && t.args[1].t === 'sym' && t.args[1].name === x ? q(t.args[0].p, t.args[0].q)
      : null;
    if (k) c = add(c, sign > 0 ? k : q(-k.p, k.q));
    else rest.push(sign > 0 ? t : op('neg', t));
  }
  if (c.p === 0n || !rest.length) return null;
  // x = (-1/c)·h, written term by term: x + cos(x) = 0 gives x = -cos(x), 2x - sin(x) = 1 gives x = sin(x)/2 + 1/2.
  const k = q(-c.q * (c.p < 0n ? -1n : 1n), c.p < 0n ? -c.p : c.p); // -1/c
  let constant: Q = q(0n);
  const parts: { t: Term; negative: boolean }[] = [];
  for (const r of rest) {
    const negated = r.t === 'op' && r.op === 'neg';
    const t = negated ? (r as Extract<Term, { t: 'op' }>).args[0] : r;
    const factor = negated ? q(-k.p, k.q) : k;
    if (t.t === 'num') { if (t.p !== 0n) constant = add(constant, mul(factor, q(t.p, t.q))); continue; }
    const negative = factor.p < 0n;
    const size = q(negative ? -factor.p : factor.p, factor.q);
    const one = size.p === size.q;
    parts.push({ t: one ? t : size.p === 1n ? op('div', t, qTerm(q(size.q))) : op('mul', qTerm(size), t), negative });
  }
  if (!parts.length) return null;
  let g: Term = parts[0].negative ? op('neg', parts[0].t) : parts[0].t;
  for (const p of parts.slice(1)) g = op(p.negative ? 'sub' : 'add', g, p.t);
  if (constant.p !== 0n) g = op(constant.p < 0n ? 'sub' : 'add', g, qTerm(q(constant.p < 0n ? -constant.p : constant.p, constant.q)));
  return g;
}

export const qOf = (t: Term): Q | null => {
  if (t.t === 'num') return q(t.p, t.q);
  return null;
};
