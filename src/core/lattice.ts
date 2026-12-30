/*
 * Sets of integers built from ℤ, ℕ and a·ℤ + b, a·ℕ + b (a, b integers), finite
 * sets of integers, with ∪, ∩, ∖ (and intervals or ℝ, ℚ as filters in ∩ and ∖).
 *
 * Such a set is periodic beyond its cut points: past the largest cut (a bound,
 * an element, the start b of a·ℕ + b) and before the smallest one, an integer n
 * is in it exactly when n + N is, N being the lcm of the steps. So two such
 * sets are compared exactly by testing the integers between the cuts, and one
 * period on each side: 2ℤ ∩ 3ℤ = 6ℤ, ℤ ∖ 2ℤ = 2ℤ + 1, 2ℕ ⊆ ℕ.
 */
import type { Term } from './terms';
import { show } from './terms';

const LIMIT = 100_000n;

const isInt = (t: Term): t is { t: 'num'; p: bigint; q: bigint } => t.t === 'num' && t.q === 1n;
const isInf = (t: Term) => t.t === 'op' && (t.op === 'inf' || (t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf'));

/** Whether a set holds integers only (by its shape). */
export function isIntegral(t: Term): boolean {
  if (t.t === 'set') return t.name === 'Z' || t.name === 'N';
  if (t.t !== 'op') return false;
  switch (t.op) {
    case 'affset': return (t.args[0].t === 'set' && (t.args[0].name === 'Z' || t.args[0].name === 'N')) && isInt(t.args[1]) && isInt(t.args[2]) && t.args[1].p !== 0n;
    case 'finite': return t.args.every(isInt);
    case 'union': return t.args.every(isIntegral);
    case 'inter': return t.args.some(isIntegral) && t.args.every(isFilter);
    case 'setminus': return isIntegral(t.args[0]) && isFilter(t.args[1]);
  }
  return false;
}

/** A set whose integers can be told: an integral set, ℚ, ℝ, ℂ, an interval with rational ends, or ∪ ∩ ∖ of them. */
function isFilter(t: Term): boolean {
  if (isIntegral(t)) return true;
  if (t.t === 'set') return true;
  if (t.t !== 'op') return false;
  if (['icc', 'ico', 'ioc', 'ioo'].includes(t.op)) return t.args.every((e) => e.t === 'num' || isInf(e));
  if (t.op === 'finite') return t.args.every((e) => e.t === 'num');
  if (['union', 'inter', 'setminus'].includes(t.op)) return t.args.every(isFilter);
  return false;
}

/** Whether the integer n is in the set (a filter). */
export function hasInteger(t: Term, n: bigint): boolean {
  if (t.t === 'set') return t.name !== 'N' || n >= 0n;
  if (t.t !== 'op') return false;
  const [A, B] = t.args;
  switch (t.op) {
    case 'affset': {
      const a = (t.args[1] as { p: bigint }).p, b = (t.args[2] as { p: bigint }).p;
      if ((n - b) % a !== 0n) return false;
      return (A as { name: string }).name === 'Z' || (n - b) / a >= 0n;
    }
    case 'finite': return t.args.some((e) => e.t === 'num' && e.q === 1n && e.p === n);
    case 'union': return hasInteger(A, n) || hasInteger(B, n);
    case 'inter': return hasInteger(A, n) && hasInteger(B, n);
    case 'setminus': return hasInteger(A, n) && !hasInteger(B, n);
    case 'icc': case 'ico': case 'ioc': case 'ioo': {
      const above = (e: Term, closed: boolean) => isInf(e) || (e.t === 'num' && (closed ? n * e.q >= e.p : n * e.q > e.p));
      const below = (e: Term, closed: boolean) => isInf(e) || (e.t === 'num' && (closed ? n * e.q <= e.p : n * e.q < e.p));
      return above(A, t.op[1] === 'c') && below(B, t.op[2] === 'c');
    }
  }
  return false;
}

/** The steps and the cut points of a filter (integers around the rational ones). */
function shape(t: Term, steps: bigint[], cuts: bigint[]): void {
  if (t.t !== 'op') {
    if (t.t === 'set' && t.name === 'N') cuts.push(0n);
    return;
  }
  if (t.op === 'affset') {
    const a = (t.args[1] as { p: bigint }).p, b = (t.args[2] as { p: bigint }).p;
    steps.push(a < 0n ? -a : a);
    if ((t.args[0] as { name: string }).name === 'N') cuts.push(b); // a·ℕ + b starts at b
    return;
  }
  if (t.op === 'finite') {
    for (const e of t.args) if (e.t === 'num') cuts.push(e.p / e.q - 1n, e.p / e.q + 1n);
    return;
  }
  if (['icc', 'ico', 'ioc', 'ioo'].includes(t.op)) {
    for (const e of t.args) if (e.t === 'num') cuts.push(e.p / e.q - 1n, e.p / e.q + 1n);
    return;
  }
  for (const a of t.args) shape(a, steps, cuts);
}

const gcd = (a: bigint, b: bigint): bigint => (b === 0n ? (a < 0n ? -a : a) : gcd(b, a % b));

/**
 * A ⊆ B or A = B for two integral sets (B may be any filter for ⊆): true, or a
 * counterexample (an integer in one and not in the other); null if not of this kind
 * or too large to test.
 */
export function compareIntegers(a: Term, b: Term, mode: 'eq' | 'subseteq'): { value: boolean; by: string } | null {
  if (!isIntegral(a) || !(mode === 'subseteq' ? isFilter(b) : isIntegral(b))) return null;
  const steps: bigint[] = [], cuts: bigint[] = [];
  shape(a, steps, cuts);
  shape(b, steps, cuts);
  const period = steps.reduce((p, s) => (p * s) / gcd(p, s), 1n);
  const lo = (cuts.length ? cuts.reduce((m, c) => (c < m ? c : m)) : 0n) - period;
  const hi = (cuts.length ? cuts.reduce((m, c) => (c > m ? c : m)) : 0n) + period;
  if (hi - lo > LIMIT) return null;
  // The integers by increasing size (0, 1, -1, 2, -2…): the counterexample is the simplest one.
  const order: bigint[] = [];
  for (let n = lo; n <= hi; n++) order.push(n);
  order.sort((x, y) => { const ax = x < 0n ? -x : x, ay = y < 0n ? -y : y; return ax === ay ? (x > y ? -1 : 1) : ax < ay ? -1 : 1; });
  for (const n of order) {
    const inA = hasInteger(a, n), inB = hasInteger(b, n);
    if (inA && !inB) return { value: false, by: `Computation on sets of integers: ${n} ∈ ${show(a)} but ${n} ∉ ${show(b)}` };
    if (mode === 'eq' && inB && !inA) return { value: false, by: `Computation on sets of integers: ${n} ∈ ${show(b)} but ${n} ∉ ${show(a)}` };
  }
  const beyond = cuts.length ? ' between the cut points, and on the residues modulo ' + period + ' beyond them' : ' on the residues modulo ' + period;
  return {
    value: true,
    by: mode === 'eq'
      ? `Computation on sets of integers: the same integers, compared${beyond}`
      : `Computation on sets of integers: every integer of the first set is in the second, checked${beyond}`,
  };
}

/** The smallest integer of a set a·ℕ + b with a > 0 (or ℕ): its start; null otherwise. */
export function lowestInteger(t: Term): bigint | null {
  if (t.t === 'set' && t.name === 'N') return 0n;
  if (t.t === 'op' && t.op === 'affset' && isIntegral(t) && (t.args[0] as { name: string }).name === 'N' && (t.args[1] as { p: bigint }).p > 0n) return (t.args[2] as { p: bigint }).p;
  return null;
}

/** The integers of an integral set within [lo, hi], or null if too many. */
export function integersBetween(t: Term, lo: bigint, hi: bigint): bigint[] | null {
  if (hi - lo > LIMIT) return null;
  const out: bigint[] = [];
  for (let n = lo; n <= hi; n++) if (hasInteger(t, n)) out.push(n);
  return out;
}
