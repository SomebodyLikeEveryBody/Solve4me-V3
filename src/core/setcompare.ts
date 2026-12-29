/*
 * Equality and inclusion of sets of numbers, decided by computation.
 *
 * The sets are built from ℕ ℤ ℚ ℝ ℂ, intervals and finite sets with rational
 * bounds and elements, ∪, ∩ and ∖. Such a set cannot tell apart two numbers
 * that lie in the same part of ℝ (between two consecutive bounds or elements
 * of either set) and are of the same kind. The kinds are:
 *
 *   natural (0, 1, 2…), negative integer, non-integer rational, irrational,
 *   and, outside ℝ, non-real complex.
 *
 * So ℝ is cut at every bound and element; each cut point is tested exactly,
 * and each open part is tested once per kind of number it contains. Two sets
 * are equal when every test agrees, and A ⊆ B when every element tested in A
 * is in B. When it fails, a counterexample is given: -1 ∈ ℤ but -1 ∉ ℕ.
 */
import { show, type Term } from './terms';

type Num = Extract<Term, { t: 'num' }>;
type Kind = 'natural' | 'negative integer' | 'non-integer rational' | 'irrational' | 'non-real complex';

const NUMBER_SETS: Record<string, Kind[]> = {
  N: ['natural'],
  Z: ['natural', 'negative integer'],
  Q: ['natural', 'negative integer', 'non-integer rational'],
  R: ['natural', 'negative integer', 'non-integer rational', 'irrational'],
  C: ['natural', 'negative integer', 'non-integer rational', 'irrational', 'non-real complex'],
};
const INTERVALS = ['icc', 'ico', 'ioc', 'ioo'];

const isNum = (t: Term): t is Num => t.t === 'num';
const isInf = (t: Term) => t.t === 'op' && (t.op === 'inf' || (t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf'));
const cmp = (a: Num, b: Num) => {
  const d = a.p * b.q - b.p * a.q;
  return d < 0n ? -1 : d > 0n ? 1 : 0;
};
const num = (p: bigint, q = 1n): Num => {
  if (q < 0n) [p, q] = [-p, -q];
  let [x, y] = [p < 0n ? -p : p, q];
  while (y) [x, y] = [y, x % y];
  const g = x || 1n;
  return { t: 'num', p: p / g, q: q / g };
};

/** The cut points of a set (bounds and elements), or null if it is not made of computable parts. */
function cutsOf(t: Term, out: Num[]): boolean {
  if (t.t === 'set') return t.name in NUMBER_SETS;
  if (t.t !== 'op') return false;
  if (t.op === 'finite') {
    if (!t.args.every(isNum)) return false;
    out.push(...(t.args as Num[]));
    return true;
  }
  if (INTERVALS.includes(t.op)) {
    for (const b of t.args) {
      if (isNum(b)) out.push(b);
      else if (!isInf(b)) return false;
    }
    return true;
  }
  if (['union', 'inter', 'setminus'].includes(t.op)) return t.args.every((a) => cutsOf(a, out));
  return false;
}

/** A sample of numbers that the sets cannot tell apart: a point, or a kind of number in an open part. */
type Sample =
  | { point: Num }
  | { kind: Kind; lo: Num | null; hi: Num | null; example: Num | null };

/** Whether a set contains the numbers of the sample. */
function contains(t: Term, s: Sample, member: (x: Num, set: Term) => boolean | null): boolean | null {
  if ('point' in s) return member(s.point, t);
  if (t.t === 'set') return NUMBER_SETS[t.name].includes(s.kind);
  if (t.t !== 'op') return null;
  if (t.op === 'finite') return false; // its elements are cut points, never inside an open part
  if (INTERVALS.includes(t.op)) {
    if (s.kind === 'non-real complex') return false;
    // The open part lies entirely inside or outside the interval: compared through its ends.
    const [a, b] = t.args;
    const afterA = isInf(a) || (s.lo !== null && cmp(s.lo, a as Num) >= 0);
    const beforeB = isInf(b) || (s.hi !== null && cmp(s.hi, b as Num) <= 0);
    return afterA && beforeB;
  }
  const [A, B] = t.args.map((x) => contains(x, s, member));
  if (A === null || B === null) return null;
  if (t.op === 'union') return A || B;
  if (t.op === 'inter') return A && B;
  if (t.op === 'setminus') return A && !B;
  return null;
}

function floorDiv(a: bigint, b: bigint): bigint {
  const q = a / b;
  return (a % b !== 0n && (a < 0n) !== (b < 0n)) ? q - 1n : q;
}

/** The samples of ℝ (and ℂ) cut at the given points. */
function samples(cuts: Num[]): Sample[] {
  const sorted = [...cuts].sort(cmp).filter((x, i, all) => i === 0 || cmp(all[i - 1], x) !== 0);
  const out: Sample[] = [];
  for (let i = 0; i <= sorted.length; i++) {
    const lo = i === 0 ? null : sorted[i - 1];
    const hi = i === sorted.length ? null : sorted[i];
    // Integers strictly inside ]lo, hi[: the first natural, the first negative integer.
    const first = lo === null ? null : floorDiv(lo.p, lo.q) + 1n;
    const last = hi === null ? null : (hi.p % hi.q === 0n ? hi.p / hi.q - 1n : floorDiv(hi.p, hi.q));
    const nat = first === null ? 0n : first < 0n ? 0n : first;
    if (last === null || nat <= last) out.push({ kind: 'natural', lo, hi, example: num(nat) });
    const negTop = last === null ? -1n : last < -1n ? last : -1n;
    if (first === null || negTop >= first) out.push({ kind: 'negative integer', lo, hi, example: num(negTop) });
    // A non-integer rational inside.
    const half = (k: bigint) => num(2n * k + 1n, 2n); // k + 1/2
    let frac: Num;
    if (lo === null && hi === null) frac = half(0n);
    else if (lo === null) frac = half(floorDiv(hi!.p, hi!.q) - 1n); // ⌊hi⌋ - 1/2 < hi
    else if (hi === null) frac = half(floorDiv(lo.p, lo.q) + 1n); // ⌊lo⌋ + 3/2 > lo
    else {
      const mid = num(lo.p * hi.q + hi.p * lo.q, 2n * lo.q * hi.q);
      const width = num(hi.p * lo.q - lo.p * hi.q, lo.q * hi.q);
      // Wider than 1: ⌊mid⌋ + 1/2 stays inside. Otherwise ]lo, mid[ holds no integer if mid is one.
      frac = mid.q !== 1n ? mid
        : cmp(width, num(1n)) > 0 ? half(floorDiv(mid.p, mid.q))
        : num(lo.p * mid.q + mid.p * lo.q, 2n * lo.q * mid.q);
    }
    out.push({ kind: 'non-integer rational', lo, hi, example: frac });
    out.push({ kind: 'irrational', lo, hi, example: null });
    if (i < sorted.length) out.push({ point: sorted[i] });
  }
  out.push({ kind: 'non-real complex', lo: null, hi: null, example: null });
  return out;
}

/** A sample in words: "-1", "an irrational number of ]0, 1[", "a non-real complex number". */
function describe(s: Sample): string {
  if ('point' in s) return show(s.point);
  if (s.example) return show(s.example);
  if (s.kind === 'non-real complex') return 'a non-real complex number (ⅈ)';
  const part = `]${s.lo ? show(s.lo) : '-∞'}, ${s.hi ? show(s.hi) : '+∞'}[`;
  return `an irrational number of ${part}`;
}

export interface SetComparison { value: boolean; by: string }

/**
 * a = b ('eq') or a ⊆ b ('subseteq'), decided by computation; null if one of the
 * sets is not made of computable parts (an object, √2 as a bound…).
 */
export function compareSets(a: Term, b: Term, mode: 'eq' | 'subseteq', member: (x: Num, set: Term) => boolean | null): SetComparison | null {
  const cuts: Num[] = [];
  if (!cutsOf(a, cuts) || !cutsOf(b, cuts)) return null;
  for (const s of samples(cuts)) {
    const inA = contains(a, s, member);
    const inB = contains(b, s, member);
    if (inA === null || inB === null) return null;
    if (inA === inB || (mode === 'subseteq' && !inA)) continue;
    const [yes, no] = inA ? [a, b] : [b, a];
    if ('point' in s || s.example) {
      const x = describe(s);
      return { value: false, by: `Computation on sets: ${x} ∈ ${show(yes)} but ${x} ∉ ${show(no)}` };
    }
    // No single number to show (an irrational, a non-real complex): the kind of numbers.
    const whole = s.lo === null && s.hi === null;
    const part = whole ? '' : ` of ]${s.lo ? show(s.lo) : '-∞'}, ${s.hi ? show(s.hi) : '+∞'}[`;
    const kind = s.kind === 'irrational' ? `irrational numbers${part}` : 'non-real complex numbers (ⅈ)';
    return { value: false, by: `Computation on sets: ${show(yes)} contains ${kind}, ${show(no)} does not` };
  }
  const rule = mode === 'eq'
    ? 'Computation on sets: the same elements in each part of ℝ cut at the bounds, for each kind of number'
    : 'Computation on sets: every element of the first set is in the second, in each part of ℝ cut at the bounds, for each kind of number';
  return { value: true, by: rule };
}
