/*
 * Sums of sets and periodic sets.
 *
 * A + B = {a + b | a ∈ A, b ∈ B} (Minkowski sum), A - B = {a - b}. Computed
 * here for intervals (and unions of intervals) between themselves, and for an
 * interval plus a lattice p·ℤ + b, which gives a periodic set I + pℤ: the
 * interval I repeated every p, as the solutions of sin(x) > 1/2 are
 * ]π/6, 5π/6[ + 2πℤ. A finite set and a number are dealt with by the engine
 * (a shift of each element).
 *
 * The ends are closed real expressions (π/6, arcsin(1/3)); comparisons between
 * them use guaranteed enclosures, never floating-point numbers.
 */
import { compareByBounds, enclose } from './intervals';
import { fold, op, type Term } from './terms';

export type Interval = { op: 'icc' | 'ico' | 'ioc' | 'ioo'; lo: Term; hi: Term };

const INTERVAL_OPS = ['icc', 'ico', 'ioc', 'ioo'];
const num = (p: bigint, q = 1n): Term => ({ t: 'num', p, q });

export const isInfinite = (t: Term): boolean => t.t === 'op' && (t.op === 'inf' || (t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf'));
const sign = (t: Term): 1 | -1 => (t.t === 'op' && t.op === 'neg' ? -1 : 1);

/** The intervals of a set: an interval, or a union of intervals; null otherwise. */
export function intervalsOf(t: Term): Interval[] | null {
  if (t.t === 'op' && INTERVAL_OPS.includes(t.op)) return [{ op: t.op as Interval['op'], lo: t.args[0], hi: t.args[1] }];
  if (t.t === 'op' && t.op === 'union') {
    const l = intervalsOf(t.args[0]);
    const r = intervalsOf(t.args[1]);
    return l && r ? [...l, ...r] : null;
  }
  return null;
}

export function intervalTerm(i: Interval): Term {
  return op(i.op, i.lo, i.hi);
}

export function unionOf(ts: Term[]): Term {
  return ts.length ? ts.reduce((a, b) => op('union', a, b)) : op('finite');
}

const closedLo = (o: string) => o === 'icc' || o === 'ico';
const closedHi = (o: string) => o === 'icc' || o === 'ioc';
const opOf = (lo: boolean, hi: boolean): Interval['op'] => (lo ? (hi ? 'icc' : 'ico') : hi ? 'ioc' : 'ioo');

// ------------------------------------------------------------------ numbers r + s·π

/** t = r + s·π with r, s rationals, or null: the ends of trigonometric solutions. */
function piLinear(t: Term): [Term, Term] | null {
  const zero = num(0n);
  if (t.t === 'num') return [t, zero];
  if (t.t !== 'op') return null;
  const [a, b] = t.args.map(piLinear);
  switch (t.op) {
    case 'pi': return [zero, num(1n)];
    case 'add': return a && b ? [fold(op('add', a[0], b[0])), fold(op('add', a[1], b[1]))] : null;
    case 'sub': return a && b ? [fold(op('sub', a[0], b[0])), fold(op('sub', a[1], b[1]))] : null;
    case 'neg': return a ? [fold(op('neg', a[0])), fold(op('neg', a[1]))] : null;
    case 'mul':
      if (a && b && a[1].t === 'num' && a[1].p === 0n) return [fold(op('mul', a[0], b[0])), fold(op('mul', a[0], b[1]))];
      if (a && b && b[1].t === 'num' && b[1].p === 0n) return [fold(op('mul', a[0], b[0])), fold(op('mul', a[1], b[0]))];
      return null;
    case 'div':
      if (a && b && b[1].t === 'num' && b[1].p === 0n && b[0].t === 'num' && b[0].p !== 0n) return [fold(op('div', a[0], b[0])), fold(op('div', a[1], b[0]))];
      return null;
  }
  return null;
}

/** r + s·π written as on paper: 5·π/6, -π/2, 2·π + 1. */
function piTerm(r: Term, s: Term): Term {
  const R = r as Extract<Term, { t: 'num' }>;
  const S = s as Extract<Term, { t: 'num' }>;
  const pi: Term = op('pi');
  let multiple: Term | null = null;
  if (S.p !== 0n) {
    // -π/2 and -5·π/6, the sign on the numerator.
    const top: Term = S.p === 1n ? pi : S.p === -1n ? op('neg', pi) : op('mul', num(S.p), pi);
    multiple = S.q === 1n ? top : op('div', top, num(S.q));
  }
  if (!multiple) return R;
  if (R.p === 0n) return multiple;
  return R.p > 0n ? op('add', multiple, R) : op('sub', multiple, num(-R.p, R.q));
}

/** a + b, simplified when both are of the form r + s·π (π/6 + 2π = 13·π/6). */
export function plus(a: Term, b: Term): Term {
  if (isInfinite(a)) return a;
  if (isInfinite(b)) return b;
  const u = piLinear(a);
  const v = piLinear(b);
  if (u && v) return piTerm(fold(op('add', u[0], v[0])), fold(op('add', u[1], v[1])));
  // Otherwise: r + s·π plus multiples of other numbers (arcsin(1/3)), collected:
  // π - arcsin(3/10) + 2π is 3·π - arcsin(3/10).
  const ca = combination(a);
  const cb = combination(b);
  if (ca && cb) return fromCombination(addCombinations(ca, cb));
  if (b.t === 'op' && b.op === 'neg') return op('sub', a, b.args[0]);
  if (a.t === 'num' && a.p === 0n) return b;
  if (b.t === 'num' && b.p === 0n) return a;
  return fold(op('add', a, b));
}

/** r + s·π + Σ cᵢ·tᵢ, the tᵢ other closed numbers (arcsin(1/3)…), cᵢ rationals. */
type Combination = { r: Term; s: Term; others: { t: Term; c: Term }[] };

function combination(t: Term): Combination | null {
  const lin = piLinear(t);
  if (lin) return { r: lin[0], s: lin[1], others: [] };
  if (t.t !== 'op') return null;
  const scale = (c: Combination, k: Term): Combination => ({
    r: fold(op('mul', k, c.r)), s: fold(op('mul', k, c.s)), others: c.others.map((o) => ({ t: o.t, c: fold(op('mul', k, o.c)) })),
  });
  switch (t.op) {
    case 'add': case 'sub': {
      const l = combination(t.args[0]);
      const r = combination(t.args[1]);
      return l && r ? addCombinations(l, t.op === 'add' ? r : scale(r, num(-1n))) : null;
    }
    case 'neg': { const c = combination(t.args[0]); return c && scale(c, num(-1n)); }
    case 'mul':
      if (t.args[0].t === 'num') { const c = combination(t.args[1]); return c && scale(c, t.args[0]); }
      break;
  }
  // A number of its own, kept as it is: arcsin(1/3), √2.
  return { r: num(0n), s: num(0n), others: [{ t, c: num(1n) }] };
}

function addCombinations(a: Combination, b: Combination): Combination {
  const others = [...a.others];
  for (const o of b.others) {
    const i = others.findIndex((p) => JSON.stringify(p.t, big) === JSON.stringify(o.t, big));
    if (i < 0) others.push(o);
    else others[i] = { t: o.t, c: fold(op('add', others[i].c, o.c)) };
  }
  return { r: fold(op('add', a.r, b.r)), s: fold(op('add', a.s, b.s)), others: others.filter((o) => !(o.c.t === 'num' && o.c.p === 0n)) };
}

const big = (_: string, v: unknown) => (typeof v === 'bigint' ? `${v}n` : v);

/** The combination written out: π multiple first, then the other numbers, then the rational part. */
function fromCombination(c: Combination): Term {
  let t: Term | null = (c.s as { p: bigint }).p !== 0n ? piTerm(num(0n), c.s) : null;
  for (const o of c.others) {
    const k = o.c as Extract<Term, { t: 'num' }>;
    const unsigned = k.p === k.q || k.p === -k.q ? o.t : op('mul', num(k.p < 0n ? -k.p : k.p, k.q), o.t);
    t = t === null ? (k.p < 0n ? op('neg', unsigned) : unsigned) : op(k.p < 0n ? 'sub' : 'add', t, unsigned);
  }
  const r = c.r as Extract<Term, { t: 'num' }>;
  if (r.p !== 0n) t = t === null ? r : op(r.p < 0n ? 'sub' : 'add', t, num(r.p < 0n ? -r.p : r.p, r.q));
  return t ?? num(0n);
}

export function times(k: Term, a: Term): Term {
  if (isInfinite(a)) return (enclose(k)?.lo.p ?? 0n) < 0n ? (sign(a) > 0 ? op('neg', op('inf')) : op('inf')) : a;
  const u = piLinear(a);
  if (u && k.t === 'num') return piTerm(fold(op('mul', k, u[0])), fold(op('mul', k, u[1])));
  if (k.t === 'num' && k.p === k.q) return a;
  if (k.t === 'num' && k.p === -k.q) return a.t === 'op' && a.op === 'neg' ? a.args[0] : op('neg', a);
  return fold(op('mul', k, a));
}

/** Sign of a - b from enclosures (±∞ included), or null if they cannot be told apart. */
export function compare(a: Term, b: Term): -1 | 0 | 1 | null {
  if (isInfinite(a) || isInfinite(b)) {
    const sa = isInfinite(a) ? sign(a) : 0;
    const sb = isInfinite(b) ? sign(b) : 0;
    return sa === sb ? 0 : sa > sb ? 1 : -1;
  }
  // Two numbers r + s·π with the same r and s are equal (enclosures alone never show it).
  const u = piLinear(a);
  const v = piLinear(b);
  const same = (x: Term, y: Term) => x.t === 'num' && y.t === 'num' && x.p * y.q === y.p * x.q;
  if (u && v && same(u[0], v[0]) && same(u[1], v[1])) return 0;
  return compareByBounds(a, b);
}

// ------------------------------------------------------------------ sums

/** [a, b] + [c, d] = [a + c, b + d], open at an end where one of them is open. */
function addIntervals(i: Interval, j: Interval): Interval {
  return {
    op: opOf(closedLo(i.op) && closedLo(j.op), closedHi(i.op) && closedHi(j.op)),
    lo: plus(i.lo, j.lo),
    hi: plus(i.hi, j.hi),
  };
}

/** The interval shifted by b: [a + b, c + b]. */
export function shift(i: Interval, b: Term): Interval {
  return { op: i.op, lo: plus(i.lo, b), hi: plus(i.hi, b) };
}

/**
 * A + B for two sets given as unions of intervals, or a union of intervals
 * and a lattice p·ℤ + b (`lattice`: [p, b]). Null when the shape is not one of these.
 */
export function sumOfSets(A: Term, B: Term, lattice: (t: Term) => [Term, Term] | null): Term | null {
  const IA = intervalsOf(A);
  const IB = intervalsOf(B);
  if (IA && IB) return unionOf(IA.flatMap((i) => IB.map((j) => intervalTerm(addIntervals(i, j)))));
  const L = IA ? lattice(B) : IB ? lattice(A) : null;
  const I = IA ?? IB;
  if (I && L) {
    const [p, b] = L;
    const step = compare(p, num(0n)) === -1 ? times(num(-1n), p) : p;
    return periodic(unionOf(I.map((i) => intervalTerm(shift(i, b)))), step);
  }
  return null;
}

// ------------------------------------------------------------------ periodic sets I + pℤ

/**
 * I + pℤ in its simplest form: I moved to start in [0, p[ (its lowest end), or
 * ℝ when one of its intervals is at least p long. Null if an end is infinite
 * (then it is ℝ, or the sum is not periodic).
 */
export function periodic(I: Term, p: Term): Term {
  const parts = intervalsOf(I);
  if (!parts) return op('periodic', I, p);
  if (parts.some((i) => isInfinite(i.lo) || isInfinite(i.hi))) return { t: 'set', name: 'R' };
  for (const i of parts) {
    const length = compare(plus(i.hi, times(num(-1n), i.lo)), p);
    if (length !== null && (length > 0 || (length === 0 && i.op === 'icc'))) return { t: 'set', name: 'R' };
  }
  // Moved by a multiple of p so that its middle lies in [-p/2, p/2[: ]-π/2, π/2[ + 2πℤ, ]π/6, 5π/6[ + 2πℤ.
  const lowest = parts.map((i) => i.lo).reduce((a, b) => (compare(a, b) === 1 ? b : a));
  const highest = parts.map((i) => i.hi).reduce((a, b) => (compare(a, b) === -1 ? b : a));
  const middle = times(num(1n, 2n), plus(lowest, highest));
  const k = floorOfRatio(plus(middle, times(num(1n, 2n), p)), p);
  const moved = k === null || k === 0n ? parts : parts.map((i) => shift(i, times(num(-k), p)));
  return op('periodic', unionOf(moved.map(intervalTerm)), p);
}

/** ⌊a/p⌋ from enclosures, or null if a/p is too close to an integer to tell. */
function floorOfRatio(a: Term, p: Term): bigint | null {
  const r = enclose(op('div', a, p));
  if (!r) return null;
  const floor = (x: { p: bigint; q: bigint }) => (x.p >= 0n ? x.p / x.q : -((-x.p + x.q - 1n) / x.q));
  const lo = floor(r.lo);
  return lo === floor(r.hi) ? lo : null;
}

/**
 * (I + pℤ) ∩ J for a bounded interval J: the finitely many copies of I that
 * meet J, each cut to J. Null if an end cannot be compared.
 */
export function periodicWithin(I: Term, p: Term, J: Interval): Term | null {
  const parts = intervalsOf(I);
  if (!parts || isInfinite(J.lo) || isInfinite(J.hi)) return null;
  // The copies I + k·p for k from ⌊(J.lo - max I)/p⌋ to ⌈(J.hi - min I)/p⌉.
  const low = floorOfRatio(plus(J.lo, times(num(-1n), parts.map((i) => i.hi).reduce((a, b) => (compare(a, b) === -1 ? b : a)))), p);
  const high = floorOfRatio(plus(J.hi, times(num(-1n), parts.map((i) => i.lo).reduce((a, b) => (compare(a, b) === 1 ? b : a)))), p);
  if (low === null || high === null || high - low > 200n) return null;
  const out: Term[] = [];
  for (let k = low - 1n; k <= high + 1n; k++) {
    for (const i of parts) {
      const c = shift(i, times(num(k), p));
      const cut = intersect(c, J);
      if (cut === null) return null;
      if (cut !== 'empty') out.push(cut);
    }
  }
  return out.length ? unionOf(out) : op('finite');
}

/** I ∩ J for two intervals: an interval, a point, 'empty', or null if the ends cannot be compared. */
function intersect(i: Interval, j: Interval): Term | 'empty' | null {
  const lo = compare(i.lo, j.lo);
  const hi = compare(i.hi, j.hi);
  if (lo === null || hi === null) return null;
  const [l, lc] = lo > 0 ? [i.lo, closedLo(i.op)] : lo < 0 ? [j.lo, closedLo(j.op)] : [i.lo, closedLo(i.op) && closedLo(j.op)];
  const [h, hc] = hi < 0 ? [i.hi, closedHi(i.op)] : hi > 0 ? [j.hi, closedHi(j.op)] : [i.hi, closedHi(i.op) && closedHi(j.op)];
  const order = compare(l, h);
  if (order === null) return null;
  if (order > 0) return 'empty';
  if (order === 0) return lc && hc ? op('finite', l) : 'empty';
  return op(opOf(lc, hc), l, h);
}

/**
 * x ∈ I + pℤ for a closed real number x: the k with x - k·p ∈ I, tried around
 * (x - min I)/p. True, false, or null if it cannot be decided.
 */
export function periodicMember(x: Term, I: Term, p: Term, inInterval: (y: Term, i: Term) => boolean | null): { value: boolean; k?: bigint } | null {
  const parts = intervalsOf(I);
  if (!parts) return null;
  const lowest = parts.map((i) => i.lo).reduce((a, b) => (compare(a, b) === 1 ? b : a));
  const r = enclose(op('div', op('sub', x, lowest), p));
  if (!r) return null;
  const floor = (v: { p: bigint; q: bigint }) => (v.p >= 0n ? v.p / v.q : -((-v.p + v.q - 1n) / v.q));
  let unknown = false;
  for (let k = floor(r.lo) - 1n; k <= floor(r.hi) + 1n; k++) {
    const y = plus(x, times(num(-k), p));
    for (const i of parts) {
      const v = inInterval(y, intervalTerm(i));
      if (v === true) return { value: true, k };
      if (v === null) unknown = true;
    }
  }
  return unknown ? null : { value: false };
}
