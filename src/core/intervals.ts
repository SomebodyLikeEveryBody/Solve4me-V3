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

interface Q { p: bigint; q: bigint }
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
export function enclose(t: Term): Interval | null {
  if (t.t === 'num') return { lo: { p: t.p, q: t.q }, hi: { p: t.p, q: t.q } };
  if (t.t !== 'op') return null;
  if (t.op === 'pi') return PI;
  if (t.op === 'euler') return E;
  const args = t.args.map(enclose);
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
      if (e.t !== 'num' || e.q !== 1n || e.p > 64n || e.p < -64n) return null;
      let acc: Interval = { lo: { p: 1n, q: 1n }, hi: { p: 1n, q: 1n } };
      for (let i = 0n; i < (e.p < 0n ? -e.p : e.p); i++) acc = tidy(iMul(acc, a));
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
    default:
      return null; // exp, ln, sin… not enclosed yet
  }
  return r && tidy(r);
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
