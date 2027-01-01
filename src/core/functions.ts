/*
 * Functions defined by a formula: ƒ(A → B, x ↦ g(x)).
 *
 * The term is op('lambda', x, g, A, B), where x is the bound variable as a
 * { t: 'var' } term (so it is never taken for a declared object), and A, B are
 * the start and arrival sets. Before the engine computes them, a set to be
 * deduced is op('auto', S): the largest set it may be (ℝ by default, or the
 * set given after `within`).
 *
 * This module gives:
 *   - the conditions under which e has a value (1/x: x ≠ 0, √x: x ≥ 0…),
 *   - the image of an interval by the rule, for the usual shapes (affine, second
 *     degree, √, exp, ln, 1/u, powers, and chains of them), exactly.
 */
import { compareByBounds, enclose } from './intervals';
import { compare as exactCompare } from './periodic';
import { fold, key, op, show, type Term } from './terms';

export type Lambda = Extract<Term, { t: 'op' }> & { op: 'lambda' };

export const isLambda = (t: Term): t is Lambda => t.t === 'op' && t.op === 'lambda';
export const isAuto = (t: Term): boolean => t.t === 'op' && t.op === 'auto';

/** The bound variable, the rule, the start set, the arrival set. */
export function partsOf(f: Lambda): { x: string; body: Term; start: Term; arrival: Term } {
  const [x, body, start, arrival] = f.args;
  return { x: (x as { name: string }).name, body, start, arrival };
}

/** The rule with the bound variable replaced by a term: (x ↦ 1/x) at 3 is 1/3. */
export function applyRule(f: Lambda, arg: Term): Term {
  const { x, body } = partsOf(f);
  const go = (t: Term): Term => (t.t === 'var' && t.name === x ? arg : t.t === 'op' ? { ...t, args: t.args.map(go) } : t);
  return fold(go(body));
}

/** The rule as written, with the bound variable as a plain name: x ↦ 2·x^2. */
export function showRule(f: Lambda): string {
  const { x, body } = partsOf(f);
  const go = (t: Term): Term => (t.t === 'var' && t.name === x ? { t: 'sym', name: x } : t.t === 'op' ? { ...t, args: t.args.map(go) } : t);
  return `${x} ↦ ${show(go(body))}`;
}

/**
 * The conditions for the rule to have a value, on the term u (the variable):
 * a denominator ≠ 0, √ and even roots of a number ≥ 0 (in ℝ), ln of a number
 * > 0 (≠ 0 in ℂ), a negative power of a number ≠ 0. Null if a function has
 * conditions that cannot be written this way (tan).
 */
export function conditionsOf(t: Term, real: boolean): Term[] | null {
  const out: Term[] = [];
  const zero: Term = { t: 'num', p: 0n, q: 1n };
  const walk = (u: Term): boolean => {
    if (u.t !== 'op') return true;
    if (!u.args.every(walk)) return false;
    const [a, b] = u.args;
    switch (u.op) {
      case 'div': out.push(op('not', op('eq', b, zero))); break;
      case 'fn:sqrt': if (real) out.push(op('ge', a, zero)); break;
      case 'fn:ln': out.push(real ? op('gt', a, zero) : op('not', op('eq', a, zero))); break;
      case 'fn:arcsin':
      case 'fn:arccos':
        if (!real) return false;
        out.push(op('ge', a, { t: 'num', p: -1n, q: 1n }), op('le', a, { t: 'num', p: 1n, q: 1n }));
        break;
      case 'pow':
        if (b.t === 'num' && b.p < 0n) out.push(op('not', op('eq', a, zero)));
        if (b.t === 'num' && b.q !== 1n && real) out.push(b.p > 0n ? op('ge', a, zero) : op('gt', a, zero));
        if (b.t !== 'num' && hasVariable(b)) return false; // x^x
        break;
      case 'fn:tan': {
        // tan u needs cos u ≠ 0: u ∉ πℤ + π/2.
        const pi: Term = op('pi');
        out.push(op('not', op('in', a, op('affset', { t: 'set', name: 'Z' }, pi, op('div', pi, { t: 'num', p: 2n, q: 1n })))));
        break;
      }
    }
    return true;
  };
  return walk(t) ? out.filter((c, i) => out.findIndex((d) => key(d) === key(c)) === i) : null;
}

function hasVariable(t: Term): boolean {
  return t.t === 'var' || t.t === 'sym' || (t.t === 'op' && t.args.some(hasVariable));
}

// ------------------------------------------------------------------ image of an interval

/** An end of an interval: a number (exact term) or ±∞, included or not. */
export interface End { value: Term | null; sign?: 1 | -1; closed: boolean }
export interface Range { lo: End; hi: End }

const INF = (sign: 1 | -1): End => ({ value: null, sign, closed: false });

/** The interval of a set term [a, b[, ]-∞, b]…; null if it is not an interval. */
export function rangeOfInterval(t: Term): Range | null {
  if (t.t === 'set' && t.name === 'R') return { lo: INF(-1), hi: INF(1) };
  if (t.t !== 'op' || !['icc', 'ico', 'ioc', 'ioo'].includes(t.op)) return null;
  const end = (b: Term, closed: boolean, sign: 1 | -1): End => (isInfinite(b) ? INF(sign) : { value: b, closed });
  return { lo: end(t.args[0], t.op[1] === 'c', -1), hi: end(t.args[1], t.op[2] === 'c', 1) };
}

/** The interval as a set term. */
export function intervalTerm(r: Range): Term {
  const end = (e: End): Term => e.value ?? (e.sign === 1 ? op('inf') : op('neg', op('inf')));
  if (r.lo.value === null && r.hi.value === null) return { t: 'set', name: 'R' };
  // A single point: {a}.
  if (r.lo.value && r.hi.value && key(r.lo.value) === key(r.hi.value)) return op('finite', r.lo.value);
  return op(`i${r.lo.closed ? 'c' : 'o'}${r.hi.closed ? 'c' : 'o'}`, end(r.lo), end(r.hi));
}

function isInfinite(t: Term): boolean {
  return t.t === 'op' && (t.op === 'inf' || (t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf'));
}

/** a < b, a = b or a > b for two exact real numbers; null if the bounds cannot tell. */
function order(a: Term, b: Term): -1 | 0 | 1 | null {
  if (key(fold(a)) === key(fold(b))) return 0;
  const c = compareByBounds(a, b);
  return c === -1 || c === 1 ? c : null;
}

/** min/max of two ends (an end at ±∞ included). */
function lower(a: End, b: End): End | null {
  if (a.value === null) return a.sign === -1 ? a : b;
  if (b.value === null) return b.sign === -1 ? b : a;
  const o = order(a.value, b.value);
  if (o === null) return null;
  return o < 0 ? a : o > 0 ? b : { ...a, closed: a.closed || b.closed };
}
function upper(a: End, b: End): End | null {
  if (a.value === null) return a.sign === 1 ? a : b;
  if (b.value === null) return b.sign === 1 ? b : a;
  const o = order(a.value, b.value);
  if (o === null) return null;
  return o > 0 ? a : o < 0 ? b : { ...a, closed: a.closed || b.closed };
}

/** The image of a range by an increasing (or decreasing) function g, ends mapped by `at` (±∞ by `limit`). */
function monotone(r: Range, increasing: boolean, at: (v: Term) => Term, limit: (sign: 1 | -1) => End): Range {
  const map = (e: End, sign: 1 | -1): End => (e.value === null ? limit(e.sign ?? sign) : { value: at(e.value), closed: e.closed });
  const lo = map(r.lo, -1), hi = map(r.hi, 1);
  return increasing ? { lo, hi } : { lo: hi, hi: lo };
}

const signOf = (t: Term): -1 | 0 | 1 | null => order(t, { t: 'num', p: 0n, q: 1n });

/**
 * The image of the range r of the variable by the rule t; null when its shape is
 * not one of those handled. `quadratic` gives a·(x - h)² + k for a second degree
 * polynomial in the variable (from Giac), or null.
 */
export function imageOf(t: Term, x: string, r: Range, quadratic: (t: Term) => Term | null): Range | null {
  if (!hasVar(t, x)) return { lo: { value: t, closed: true }, hi: { value: t, closed: true } };
  if (t.t === 'var') return r;
  if (t.t !== 'op') return null;
  const [a, b] = t.args;
  const occurrences = countVar(t, x);
  if (occurrences > 1) {
    const q = quadratic(t);
    return q && countVar(q, x) === 1 ? imageOf(q, x, r, quadratic) : null;
  }
  const n = (p: bigint): Term => ({ t: 'num', p, q: 1n });
  const inner = (u: Term) => imageOf(u, x, r, quadratic);
  switch (t.op) {
    case 'add': case 'sub': {
      const [u, c, uFirst] = hasVar(a, x) ? [a, b, true] : [b, a, false];
      const ru = inner(u);
      if (!ru) return null;
      if (t.op === 'add') return monotone(ru, true, (v) => op('add', v, c), (s) => INF(s));
      // u - c, or c - u (decreasing).
      return uFirst ? monotone(ru, true, (v) => op('sub', v, c), (s) => INF(s)) : monotone(ru, false, (v) => op('sub', c, v), (s) => INF(s === 1 ? -1 : 1));
    }
    case 'neg': {
      const ru = inner(a);
      return ru && monotone(ru, false, (v) => op('neg', v), (s) => INF(s === 1 ? -1 : 1));
    }
    case 'mul': case 'div': {
      if (t.op === 'div' && hasVar(b, x)) {
        // c / u: c · (1/u), with u of a constant sign.
        const ru = inner(b);
        if (!ru) return null;
        const inv = reciprocal(ru);
        if (!inv) return null;
        return scale(inv, a);
      }
      const [u, c] = hasVar(a, x) ? [a, b] : [b, a];
      const ru = inner(u);
      if (!ru) return null;
      return t.op === 'mul' ? scale(ru, c) : scale(ru, op('div', n(1n), c));
    }
    case 'pow': {
      if (hasVar(b, x) || b.t !== 'num' || b.q !== 1n || b.p < 1n) return null;
      const ru = inner(a);
      if (!ru) return null;
      const k = b;
      const at = (v: Term) => op('pow', v, k);
      if (b.p % 2n === 1n) return monotone(ru, true, at, (s) => INF(s));
      // Even power: decreasing on the negative side, increasing on the positive side.
      const lo = ru.lo, hi = ru.hi;
      const loSign = lo.value === null ? -1 : signOf(lo.value);
      const hiSign = hi.value === null ? 1 : signOf(hi.value);
      if (loSign === null || hiSign === null) return null;
      if (loSign >= 0) return monotone(ru, true, at, () => INF(1));
      if (hiSign <= 0) return monotone(ru, false, at, () => INF(1));
      // 0 inside: [0, max(lo^k, hi^k)].
      const left = monotone({ lo, hi: { value: n(0n), closed: true } }, false, at, () => INF(1));
      const right = monotone({ lo: { value: n(0n), closed: true }, hi }, true, at, () => INF(1));
      const top = upper(left.hi, right.hi);
      return top && { lo: { value: n(0n), closed: true }, hi: top };
    }
    case 'fn:abs': {
      // |u|: like an even power, decreasing on the negative side, increasing on the positive side.
      const ru = inner(a);
      if (!ru) return null;
      const at = (v: Term) => op('fn:abs', v);
      const loSign = ru.lo.value === null ? -1 : signOf(ru.lo.value);
      const hiSign = ru.hi.value === null ? 1 : signOf(ru.hi.value);
      if (loSign === null || hiSign === null) return null;
      if (loSign >= 0) return monotone(ru, true, at, () => INF(1));
      if (hiSign <= 0) return monotone(ru, false, at, () => INF(1));
      const left = monotone({ lo: ru.lo, hi: { value: n(0n), closed: true } }, false, at, () => INF(1));
      const right = monotone({ lo: { value: n(0n), closed: true }, hi: ru.hi }, true, at, () => INF(1));
      const top = upper(left.hi, right.hi);
      return top && { lo: { value: n(0n), closed: true }, hi: top };
    }
    case 'fn:sqrt': {
      const ru = inner(a);
      return ru && monotone(clipAtZero(ru), true, (v) => op('fn:sqrt', v), () => INF(1));
    }
    case 'fn:cos': case 'fn:sin': {
      const ru = inner(a);
      return ru && trigImage(ru, t.op === 'fn:cos');
    }
    case 'fn:exp': {
      const ru = inner(a);
      return ru && monotone(ru, true, (v) => op('fn:exp', v), (s) => (s === 1 ? INF(1) : { value: n(0n), closed: false }));
    }
    case 'fn:arctan': {
      // Increasing, from -π/2 to π/2 (not reached).
      const ru = inner(a);
      const half = (s: number): Term => (s > 0 ? op('div', op('pi'), n(2n)) : op('neg', op('div', op('pi'), n(2n))));
      return ru && monotone(ru, true, (v) => op('fn:arctan', v), (s) => ({ value: half(s), closed: false }));
    }
    case 'fn:arcsin':
    case 'fn:arccos': {
      // On [-1, 1] (the conditions of definition): arcsin increasing, arccos decreasing.
      const ru = inner(a);
      const name = t.op;
      return ru && monotone(ru, name === 'fn:arcsin', (v) => op(name, v), () => INF(1));
    }
    case 'fn:ln': {
      const ru = inner(a);
      if (!ru) return null;
      const image = monotone(ru, true, (v) => op('fn:ln', v), (s) => INF(s));
      // An end at 0 (excluded): ln goes to -∞.
      const atZero = ru.lo.value !== null && signOf(ru.lo.value) === 0;
      return atZero ? { ...image, lo: INF(-1) } : image;
    }
  }
  return null;
}

/**
 * cos (sin) on a range: [-1, 1] when the range is unbounded or at least 2π
 * long; otherwise between the values at the ends and the ±1 reached at the
 * points kπ (π/2 + kπ for sin) inside it.
 */
function trigImage(r: Range, isCos: boolean): Range | null {
  const n = (p: bigint): Term => ({ t: 'num', p, q: 1n });
  const full: Range = { lo: { value: n(-1n), closed: true }, hi: { value: n(1n), closed: true } };
  if (r.lo.value === null || r.hi.value === null) return full;
  const [a, b] = [r.lo.value, r.hi.value];
  const length = exactCompare(op('sub', b, a), op('mul', n(2n), op('pi')));
  if (length === null) return null;
  if (length >= 0) return full;
  // The k with kπ (π/2 + kπ) between a and b, with a margin of one on each side.
  const point = (k: bigint): Term => fold(isCos ? op('mul', n(k), op('pi')) : op('add', op('div', op('pi'), n(2n)), op('mul', n(k), op('pi'))));
  const ka = enclose(op('div', a, op('pi')));
  const kb = enclose(op('div', b, op('pi')));
  if (!ka || !kb) return null;
  const floor = (q: { p: bigint; q: bigint }) => { const d = q.p / q.q; return q.p < 0n && d * q.q !== q.p ? d - 1n : d; };
  const ends: End[] = [];
  const at = (v: Term) => op(isCos ? 'fn:cos' : 'fn:sin', v);
  let lo = { value: at(a), closed: r.lo.closed } as End;
  let hi = { value: at(b), closed: r.hi.closed } as End;
  for (let k = floor(ka.lo) - 2n; k <= floor(kb.hi) + 2n; k++) {
    const p = point(k);
    const value = n(k % 2n === 0n ? 1n : -1n); // cos(kπ) = (-1)^k, sin(π/2 + kπ) = (-1)^k
    const fromA = exactCompare(p, a);
    const fromB = exactCompare(p, b);
    if (fromA === null || fromB === null) return null;
    // An end that is such a point: its value is ±1 exactly.
    if (fromA === 0) lo = { value, closed: r.lo.closed };
    if (fromB === 0) hi = { value, closed: r.hi.closed };
    if (fromA > 0 && fromB < 0) ends.push({ value, closed: true });
  }
  let low: End | null = lower(lo, hi);
  let high: End | null = upper(lo, hi);
  for (const e of ends) {
    if (!low || !high) return null;
    low = lower(low, e);
    high = upper(high, e);
  }
  return low && high ? { lo: low, hi: high } : null;
}

/** 1/u for u of constant sign: decreasing; an end at 0 (excluded) goes to ±∞. */
function reciprocal(r: Range): Range | null {
  const s = r.lo.value === null ? -1 : signOf(r.lo.value);
  const t = r.hi.value === null ? 1 : signOf(r.hi.value);
  if (s === null || t === null) return null;
  const one: Term = { t: 'num', p: 1n, q: 1n };
  const inv = (e: End, towards: 1 | -1): End => {
    if (e.value === null) return { value: { t: 'num', p: 0n, q: 1n }, closed: false };
    if (signOf(e.value) === 0) return INF(towards);
    return { value: op('div', one, e.value), closed: e.closed };
  };
  if (s >= 0 && !(s === 0 && r.lo.closed)) return { lo: inv(r.hi, 1), hi: inv(r.lo, 1) }; // ]0, b] → [1/b, +∞[
  if (t <= 0 && !(t === 0 && r.hi.closed)) return { lo: inv(r.hi, -1), hi: inv(r.lo, -1) }; // [a, 0[ → ]-∞, 1/a]
  return null; // 0 inside: two pieces, not one interval
}

/** c·r, increasing if c > 0, decreasing if c < 0. */
function scale(r: Range, c: Term): Range | null {
  const s = signOf(c);
  if (s === null) return null;
  if (s === 0) return { lo: { value: c, closed: true }, hi: { value: c, closed: true } };
  return monotone(r, s > 0, (v) => op('mul', c, v), (sign) => INF(s > 0 ? sign : sign === 1 ? -1 : 1));
}

/** The part ≥ 0 of a range (√ is only defined there). */
function clipAtZero(r: Range): Range {
  const zero: End = { value: { t: 'num', p: 0n, q: 1n }, closed: true };
  const lo = r.lo.value === null || (signOf(r.lo.value) ?? 1) < 0 ? zero : r.lo;
  return { lo, hi: r.hi };
}

function hasVar(t: Term, x: string): boolean {
  return (t.t === 'var' && t.name === x) || (t.t === 'op' && t.args.some((a) => hasVar(a, x)));
}

function countVar(t: Term, x: string): number {
  return t.t === 'var' && t.name === x ? 1 : t.t === 'op' ? t.args.reduce((n, a) => n + countVar(a, x), 0) : 0;
}

/** Union of images, as a set term. */
export function unionOf(sets: Term[]): Term {
  return sets.reduce((a, b) => op('union', a, b));
}

export { lower as lowerEnd, upper as upperEnd };
