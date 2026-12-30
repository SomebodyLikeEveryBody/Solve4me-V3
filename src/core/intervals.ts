/*
 * Rigorous enclosures of closed real expressions (interval arithmetic).
 *
 * enclose(t) returns two rationals lo ≤ t ≤ hi, guaranteed. Comparisons
 * built on it are proofs, not estimates: π < 85/2 is established because
 * π ≤ 3.1416 < 42.5. When two enclosures overlap, nothing is concluded.
 *
 * Bounds are rounded outwards at 10^-40 after each operation, so they stay
 * small while never losing the guarantee.
 */
import type { Term } from './terms';

export interface Q { p: bigint; q: bigint }
export interface Interval { lo: Q; hi: Q }

const SCALE = 10n ** 40n;

// π to 50 decimals, then widened by one unit of the last place on each side.
const PI_DIGITS = 314159265358979323846264338327950288419716939937510n;
const PI_DEN = 10n ** 50n;
const PI: Interval = { lo: { p: PI_DIGITS - 1n, q: PI_DEN }, hi: { p: PI_DIGITS + 1n, q: PI_DEN } };
const E_DIGITS = 271828182845904523536028747135266249775724709369995n; // ⅇ, 50 decimals
const E: Interval = { lo: { p: E_DIGITS - 1n, q: PI_DEN }, hi: { p: E_DIGITS + 1n, q: PI_DEN } };

// ------------------------------------------------------------------ rationals

const cmp = (a: Q, b: Q): number => {
  const d = a.p * b.q - b.p * a.q;
  return d < 0n ? -1 : d > 0n ? 1 : 0;
};
const add = (a: Q, b: Q): Q => ({ p: a.p * b.q + b.p * a.q, q: a.q * b.q });
const mul = (a: Q, b: Q): Q => ({ p: a.p * b.p, q: a.q * b.q });
const neg = (a: Q): Q => ({ p: -a.p, q: a.q });
const min = (...xs: Q[]): Q => xs.reduce((m, x) => (cmp(x, m) < 0 ? x : m));
const max = (...xs: Q[]): Q => xs.reduce((m, x) => (cmp(x, m) > 0 ? x : m));

function floorDiv(a: bigint, b: bigint): bigint {
  const q = a / b;
  return (a % b !== 0n && (a < 0n) !== (b < 0n)) ? q - 1n : q;
}

/** Outward rounding to a multiple of 10^-40: down for lower bounds, up for upper bounds. */
function down(a: Q): Q {
  return { p: floorDiv(a.p * SCALE, a.q), q: SCALE };
}
function up(a: Q): Q {
  return { p: -floorDiv(-a.p * SCALE, a.q), q: SCALE };
}
const tidy = (i: Interval): Interval => ({ lo: down(i.lo), hi: up(i.hi) });

/**
 * ⌊√n⌋ exactly, by Newton's method on integers. (A floating-point first guess
 * loses precision for large n, and stepping up from it one unit at a time
 * could take forever: √17 to 40 digits needs n ≈ 10⁸⁰.)
 */
function isqrt(n: bigint): bigint {
  if (n < 2n) return n;
  // Start above the root: 2^⌈bits/2⌉ ≥ √n. Then x decreases strictly until ⌊√n⌋.
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x + n / x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
}

/** Lower and upper bounds of √a, a ≥ 0, at 10^-40. */
function sqrtDown(a: Q): Q {
  return { p: isqrt(floorDiv(a.p * SCALE * SCALE, a.q)), q: SCALE };
}
function sqrtUp(a: Q): Q {
  const r = sqrtDown(a);
  return mul(r, r).p * a.q === a.p * r.q * r.q ? r : { p: r.p + 1n, q: SCALE };
}

// ------------------------------------------------------------------ intervals

function iMul(a: Interval, b: Interval): Interval {
  const ps = [mul(a.lo, b.lo), mul(a.lo, b.hi), mul(a.hi, b.lo), mul(a.hi, b.hi)];
  return { lo: min(...ps), hi: max(...ps) };
}

function iInv(a: Interval): Interval | null {
  if (cmp(a.lo, { p: 0n, q: 1n }) <= 0 && cmp(a.hi, { p: 0n, q: 1n }) >= 0) return null; // may contain 0
  return { lo: { p: a.hi.q, q: a.hi.p }, hi: { p: a.lo.q, q: a.lo.p } };
}

function normalize(a: Q): Q {
  return a.q < 0n ? { p: -a.p, q: -a.q } : a;
}

/** Guaranteed bounds of a closed real expression, or null if it cannot be enclosed. */
export function enclose(t: Term, env?: Map<string, Interval>): Interval | null {
  if (t.t === 'num') return { lo: { p: t.p, q: t.q }, hi: { p: t.p, q: t.q } };
  // An object given an interval of values: the enclosure is valid for all of them (nsolve).
  if (t.t === 'sym' && env?.has(t.name)) return env.get(t.name)!;
  if (t.t !== 'op') return null;
  if (t.op === 'pi') return PI;
  if (t.op === 'euler') return E;
  const args = t.args.map((a) => enclose(a, env));
  if (args.some((a) => a === null)) return null;
  const [a, b] = args as Interval[];
  let r: Interval | null;
  switch (t.op) {
    case 'add': r = { lo: add(a.lo, b.lo), hi: add(a.hi, b.hi) }; break;
    case 'sub': r = { lo: add(a.lo, neg(b.hi)), hi: add(a.hi, neg(b.lo)) }; break;
    case 'neg': r = { lo: neg(a.hi), hi: neg(a.lo) }; break;
    case 'mul': r = iMul(a, b); break;
    case 'div': {
      const inv = iInv(b);
      r = inv && iMul(a, { lo: normalize(inv.lo), hi: normalize(inv.hi) });
      break;
    }
    case 'pow': {
      const e = t.args[1];
      // ⅇ^u is exp(u); a^u for a > 0 is exp(u·ln a).
      if (t.args[0].t === 'op' && t.args[0].op === 'euler') { r = expOf(b); break; }
      if (e.t !== 'num' || e.q !== 1n || e.p > 64n || e.p < -64n) {
        const l = cmp(a.lo, { p: 0n, q: 1n }) > 0 ? lnOf(a) : null;
        r = l && expOf(tidy(iMul(b, l)));
        break;
      }
      let acc: Interval = { lo: { p: 1n, q: 1n }, hi: { p: 1n, q: 1n } };
      for (let i = 0n; i < (e.p < 0n ? -e.p : e.p); i++) acc = tidy(iMul(acc, a));
      // An even power is not negative: [-1, 2]² is [0, 4], not [-2, 4].
      if (e.p % 2n === 0n && cmp(acc.lo, { p: 0n, q: 1n }) < 0) acc = { lo: { p: 0n, q: 1n }, hi: acc.hi };
      if (e.p < 0n) {
        const inv = iInv(acc);
        r = inv && { lo: normalize(inv.lo), hi: normalize(inv.hi) };
      } else r = acc;
      break;
    }
    case 'fn:sqrt':
      if (cmp(a.lo, { p: 0n, q: 1n }) < 0) return null;
      r = { lo: sqrtDown(a.lo), hi: sqrtUp(a.hi) };
      break;
    case 'fn:abs': {
      const zero = { p: 0n, q: 1n };
      if (cmp(a.lo, zero) >= 0) r = a;
      else if (cmp(a.hi, zero) <= 0) r = { lo: neg(a.hi), hi: neg(a.lo) };
      else r = { lo: zero, hi: max(neg(a.lo), a.hi) };
      break;
    }
    case 'fn:exp': r = expOf(a); break;
    case 'fn:ln': r = lnOf(a); break;
    case 'fn:sin': r = trigOf(a, 'sin'); break;
    case 'fn:cos': r = trigOf(a, 'cos'); break;
    case 'fn:arctan': r = atanOf(a); break;
    case 'fn:arcsin': r = asinOf(a); break;
    case 'fn:arccos': {
      const s = asinOf(a);
      const half = iMul(point({ p: 1n, q: 2n }), PI);
      r = s && { lo: add(half.lo, neg(s.hi)), hi: add(half.hi, neg(s.lo)) };
      break;
    }
    case 'fn:tan': {
      const s = trigOf(a, 'sin');
      const c = trigOf(a, 'cos');
      const inv = s && c && iInv(c);
      r = inv && iMul(s, { lo: normalize(inv.lo), hi: normalize(inv.hi) });
      break;
    }
    default:
      return null;
  }
  return r && tidy(r);
}

// ------------------------------------------------------------------ exp, ln, sin, cos

/*
 * Each function is computed at a rational point by its Taylor series, the terms
 * rounded outwards at 10^-60 and the remainder bounded by Lagrange's formula;
 * on an interval, from its ends (the function is monotonic there) and, for sin
 * and cos, from the extrema the interval may contain.
 */
const FIXED = 10n ** 60n;
const TERMS = 48;
const ZERO: Q = { p: 0n, q: 1n };
const fixedDown = (a: Q): bigint => floorDiv(a.p * FIXED, a.q);
const fixedUp = (a: Q): bigint => -floorDiv(-a.p * FIXED, a.q);
const abs = (a: Q): Q => (a.p < 0n ? neg(normalize(a)) : normalize(a));
const point = (a: Q): Interval => ({ lo: a, hi: a });

/**
 * Σ sign·term for terms t₀ = first, tₙ₊₁ = tₙ·ratio(n), plus or minus
 * `remainder` times the first term left out. `alternate`: signs +, -, +…
 */
function series(first: Q, ratio: (n: number) => Q, alternate: boolean, remainder: bigint): Interval {
  let lo = 0n;
  let hi = 0n;
  let term = normalize(first);
  for (let n = 0; n < TERMS; n++) {
    const minus = alternate && n % 2 === 1;
    if (minus) { lo -= fixedUp(term); hi -= fixedDown(term); } else { lo += fixedDown(term); hi += fixedUp(term); }
    term = normalize(mul(term, ratio(n)));
  }
  const rest = remainder * fixedUp(abs(term));
  return { lo: { p: lo - rest, q: FIXED }, hi: { p: hi + rest, q: FIXED } };
}

/** sin or cos at a rational point x with |x| ≤ 4: |remainder| ≤ |x|^k/k!, the first term left out. */
function trigAt(x: Q, which: 'sin' | 'cos'): Interval {
  if (x.p === 0n) return point(which === 'sin' ? ZERO : { p: 1n, q: 1n });
  const x2 = mul(x, x);
  return which === 'sin'
    ? series(x, (n) => mul(x2, { p: 1n, q: BigInt((2 * n + 2) * (2 * n + 3)) }), true, 1n)
    : series({ p: 1n, q: 1n }, (n) => mul(x2, { p: 1n, q: BigInt((2 * n + 1) * (2 * n + 2)) }), true, 1n);
}

/** sin or cos on an interval: x reduced by a multiple of 2π, then the ends and the extrema inside. */
function trigOf(a: Interval, which: 'sin' | 'cos'): Interval | null {
  const width = add(a.hi, neg(a.lo));
  const twoPi = iMul(point({ p: 2n, q: 1n }), PI);
  if (cmp(width, twoPi.lo) >= 0) return { lo: { p: -1n, q: 1n }, hi: { p: 1n, q: 1n } };
  const middle = Number(add(a.lo, a.hi).p) / Number(add(a.lo, a.hi).q) / 2;
  if (!Number.isFinite(middle) || Math.abs(middle) > 1e15) return null;
  const k = BigInt(Math.round(middle / (2 * Math.PI)));
  const shift = iMul(point({ p: k, q: 1n }), twoPi);
  const r = tidy({ lo: add(a.lo, neg(shift.hi)), hi: add(a.hi, neg(shift.lo)) });
  if (cmp(abs(r.lo), { p: 4n, q: 1n }) > 0 || cmp(abs(r.hi), { p: 4n, q: 1n }) > 0) {
    // The reduced interval is wider than expected (a wide interval): no tight bound.
    return { lo: { p: -1n, q: 1n }, hi: { p: 1n, q: 1n } };
  }
  const ends = [trigAt(r.lo, which), trigAt(r.hi, which)];
  let lo = min(...ends.map((e) => e.lo));
  let hi = max(...ends.map((e) => e.hi));
  // Where the extrema are: sin at ±π/2, cos at 0 (max) and ±π (min), up to 2π.
  const piTimes = (num: bigint, den: bigint) => iMul(point({ p: num, q: den }), PI);
  const maxima = which === 'sin' ? [piTimes(1n, 2n), piTimes(-3n, 2n)] : [point(ZERO), piTimes(2n, 1n), piTimes(-2n, 1n)];
  const minima = which === 'sin' ? [piTimes(-1n, 2n), piTimes(3n, 2n)] : [piTimes(1n, 1n), piTimes(-1n, 1n)];
  const inside = (c: Interval) => cmp(c.hi, r.lo) >= 0 && cmp(c.lo, r.hi) <= 0;
  if (maxima.some(inside)) hi = { p: 1n, q: 1n };
  if (minima.some(inside)) lo = { p: -1n, q: 1n };
  return { lo: max(lo, { p: -1n, q: 1n }), hi: min(hi, { p: 1n, q: 1n }) };
}

/** exp at a rational point: exp(x) = exp(x/2^m)^(2^m) with |x/2^m| ≤ 1/2, where |remainder| ≤ 2·(first term left out). */
function expAt(x: Q): Interval | null {
  if (cmp(abs(x), { p: 10000n, q: 1n }) > 0) return null;
  let m = 0;
  let y = normalize(x);
  while (cmp(abs(y), { p: 1n, q: 2n }) > 0) { y = mul(y, { p: 1n, q: 2n }); m++; }
  let r: Interval = series({ p: 1n, q: 1n }, (n) => mul(y, { p: 1n, q: BigInt(n + 1) }), false, 2n);
  for (let i = 0; i < m; i++) r = tidy(iMul(r, r));
  return r;
}

function expOf(a: Interval): Interval | null {
  const lo = expAt(a.lo);
  const hi = expAt(a.hi);
  return lo && hi ? { lo: max(lo.lo, ZERO), hi: hi.hi } : null;
}

/** 2·atanh(z) for |z| ≤ 1/3: 2·Σ z^(2n+1)/(2n+1), where |remainder| ≤ 2·(first term left out). */
function atanh2(z: Q): Interval {
  const z2 = mul(z, z);
  // The terms z^(2n+1)/(2n+1) are built from u = z^(2n+1): t(n+1) = t(n)·z²·(2n+1)/(2n+3).
  const r = series(z, (n) => mul(z2, { p: BigInt(2 * n + 1), q: BigInt(2 * n + 3) }), false, 2n);
  return iMul(point({ p: 2n, q: 1n }), r);
}

const LN2 = atanh2({ p: 1n, q: 3n });

/** ln at a rational point x > 0: x = 2^k·y with 1/2 ≤ y ≤ 1, ln y = 2·atanh((y - 1)/(y + 1)). */
function lnAt(x: Q): Interval | null {
  x = normalize(x);
  if (x.p <= 0n) return null;
  let k = x.p.toString(2).length - x.q.toString(2).length;
  const scaled = (e: number): Q => (e >= 0 ? { p: x.p, q: x.q << BigInt(e) } : { p: x.p << BigInt(-e), q: x.q });
  while (cmp(scaled(k), { p: 1n, q: 1n }) > 0) k++;
  while (cmp(scaled(k), { p: 1n, q: 2n }) < 0) k--;
  const y = scaled(k);
  const z = normalize({ p: (y.p - y.q) * 1n, q: y.p + y.q });
  const r = atanh2(z);
  const kl = iMul(point({ p: BigInt(k), q: 1n }), LN2);
  return { lo: add(r.lo, kl.lo), hi: add(r.hi, kl.hi) };
}

function lnOf(a: Interval): Interval | null {
  if (cmp(a.lo, ZERO) <= 0) return null;
  const lo = lnAt(a.lo);
  const hi = lnAt(a.hi);
  return lo && hi ? { lo: lo.lo, hi: hi.hi } : null;
}

/** Sign of a − b if the enclosures settle it (-1, 1), 0 if both are the same exact rational, else null. */
export function compareByBounds(a: Term, b: Term): -1 | 0 | 1 | null {
  const ia = enclose(a);
  const ib = enclose(b);
  if (!ia || !ib) return null;
  if (cmp(ia.hi, ib.lo) < 0) return -1;
  if (cmp(ia.lo, ib.hi) > 0) return 1;
  if (cmp(ia.lo, ia.hi) === 0 && cmp(ib.lo, ib.hi) === 0 && cmp(ia.lo, ib.lo) === 0) return 0;
  return null;
}

/**
 * arctan at a rational point: arctan(x) = ±π/2 - arctan(1/x) for |x| > 1,
 * π/4 + arctan((x - 1)/(x + 1)) for 1/2 < x ≤ 1 (and the opposite for x < 0),
 * then the alternating series x - x³/3 + … for |x| ≤ 1/2 (|remainder| ≤ first term left out).
 */
function atanAt(x: Q): Interval {
  x = normalize(x);
  if (x.p === 0n) return point(ZERO);
  if (x.p < 0n) {
    const r = atanAt(neg(x));
    return { lo: neg(r.hi), hi: neg(r.lo) };
  }
  const quarter = iMul(point({ p: 1n, q: 4n }), PI);
  const half = iMul(point({ p: 1n, q: 2n }), PI);
  if (cmp(x, { p: 1n, q: 1n }) > 0) {
    const r = atanAt({ p: x.q, q: x.p });
    return { lo: add(half.lo, neg(r.hi)), hi: add(half.hi, neg(r.lo)) };
  }
  if (cmp(x, { p: 1n, q: 2n }) > 0) {
    const r = atanAt(normalize({ p: x.p - x.q, q: x.p + x.q }));
    return { lo: add(quarter.lo, r.lo), hi: add(quarter.hi, r.hi) };
  }
  const x2 = mul(x, x);
  return series(x, (n) => mul(x2, { p: BigInt(2 * n + 1), q: BigInt(2 * n + 3) }), true, 1n);
}

function atanOf(a: Interval): Interval {
  return { lo: atanAt(a.lo).lo, hi: atanAt(a.hi).hi };
}

/** arcsin on [-1, 1]: arctan(x/√(1 - x²)), ±π/2 at ±1; increasing. */
function asinAt(x: Q): Interval | null {
  x = normalize(x);
  const one = { p: 1n, q: 1n };
  if (cmp(abs(x), one) > 0) return null;
  const half = iMul(point({ p: 1n, q: 2n }), PI);
  if (cmp(x, one) === 0) return half;
  if (cmp(x, neg(one)) === 0) return { lo: neg(half.hi), hi: neg(half.lo) };
  const d = add(one, neg(mul(x, x)));
  const root = tidy({ lo: sqrtDown(d), hi: sqrtUp(d) });
  const inv = iInv(root);
  if (!inv) return null;
  const y = tidy(iMul(point(x), { lo: normalize(inv.lo), hi: normalize(inv.hi) }));
  return atanOf(y);
}

function asinOf(a: Interval): Interval | null {
  const lo = asinAt(a.lo);
  const hi = asinAt(a.hi);
  return lo && hi ? { lo: lo.lo, hi: hi.hi } : null;
}
