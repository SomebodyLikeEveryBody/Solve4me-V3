/*
 * Decision procedures: propositions the engine settles by direct
 * computation rather than by theorems (exact arithmetic on rationals,
 * membership of a number in ℕ, ℤ, …, inclusions between predefined sets).
 *
 * They only answer when they are certain; otherwise they return null.
 */
import { compareByBounds, enclose } from './intervals';
import { compareSets } from './setcompare';
import { compareIntegers, hasInteger as hasIntegerIn, integersBetween, isIntegral, lowestInteger } from './lattice';
import { key, show, type SetName, type Term } from './terms';

const BOUNDS = 'Interval arithmetic';

export interface Decision { value: boolean; by: string }

type Num = Extract<Term, { t: 'num' }>;
const isNum = (t: Term): t is Num => t.t === 'num';

function cmp(a: Num, b: Num): number {
  const d = a.p * b.q - b.p * a.q;
  return d < 0n ? -1 : d > 0n ? 1 : 0;
}

const ORDER: SetName[] = ['N', 'Z', 'Q', 'R', 'C'];
const NUMBER_SETS = 'Inclusion of number sets: ℕ ⊊ ℤ ⊊ ℚ ⊊ ℝ ⊊ ℂ';
const STRICT = 'Definition of a strict inclusion: A ⊊ B ⇔ A ⊆ B ∧ A ≠ B';
/** The justification of a decision without its rule name: "Computation on sets: 0 ∈ A" → "0 ∈ A". */
const detail = (by: string): string => by.replace(/^[^:]*: /, '');

function numIn(n: Num, s: SetName): boolean {
  switch (s) {
    case 'N': return n.q === 1n && n.p >= 0n;
    case 'Z': return n.q === 1n;
    default: return true; // every rational is in ℚ, ℝ and ℂ
  }
}

const INTERVAL_OPS = ['icc', 'ioo', 'ico', 'ioc'];

/** +∞ or −∞, as an interval bound. */
function isInfinite(t: Term): boolean {
  return t.t === 'op' && (t.op === 'inf' || (t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf'));
}

// ------------------------------------------------------------------ sets of numbers

const op = (o: string, ...args: Term[]): Term => ({ t: 'op', op: o, args });
const LIMIT = 10000;

/** A plain finite set of numbers, sorted, without repeats. */
function finiteOf(xs: Num[]): Term {
  const sorted = [...xs].sort(cmp).filter((x, i, all) => i === 0 || cmp(all[i - 1], x) !== 0);
  return op('finite', ...sorted);
}

/** The numbers of a finite set, or null if it is not a set of plain numbers. */
function numbersOf(t: Term): Num[] | null {
  return t.t === 'op' && t.op === 'finite' && t.args.every(isNum) ? (t.args as Num[]) : null;
}

/** Whether every element of xs is decided in or out of S: the ones in, or null. */
function filterIn(xs: Num[], S: Term, keep: boolean): Num[] | null {
  const out: Num[] = [];
  for (const x of xs) {
    const d = decide(op('in', x, S));
    if (!d) return null;
    if (d.value === keep) out.push(x);
  }
  return out;
}

/**
 * A set computed as a finite set of numbers, when it is one: {2, 1, 2} is
 * {1, 2}, [0, 3[ ∩ ℕ is {0, 1, 2}, {1, 2, 3} ∖ ℕ* is ∅, {1, 2} ∪ {3} is {1, 2, 3}.
 * Null when it is not finite, or not computable this way.
 */
export function finiteSet(t: Term): Term | null {
  if (t.t !== 'op') return null;
  const own = numbersOf(t);
  if (own) return finiteOf(own);
  if (INTERVAL_OPS.includes(t.op) && t.op === 'icc' && isNum(t.args[0]) && isNum(t.args[1]) && cmp(t.args[0], t.args[1]) === 0) {
    return finiteOf([t.args[0]]); // [a, a] = {a}
  }
  const [A, B] = t.args;
  if (t.op === 'union') {
    const fa = finiteSet(A);
    const fb = fa && finiteSet(B);
    return fa && fb ? finiteOf([...numbersOf(fa)!, ...numbersOf(fb)!]) : null;
  }
  if (t.op === 'setminus') {
    const fa = finiteSet(A);
    const kept = fa && filterIn(numbersOf(fa)!, B, false);
    return kept ? finiteOf(kept) : null;
  }
  if (t.op === 'inter') {
    for (const [X, Y] of [[A, B], [B, A]]) {
      const fx = finiteSet(X);
      const kept = fx && filterIn(numbersOf(fx)!, Y, true);
      if (kept) return finiteOf(kept);
    }
    // The integers of a bounded interval in a set of integers (ℤ, ℕ, 2ℤ + 1…): listed.
    for (const [X, Y] of [[A, B], [B, A]]) {
      if (!isIntegral(X)) continue;
      if (Y.t !== 'op' || !INTERVAL_OPS.includes(Y.op)) continue;
      const [lo, hi] = Y.args;
      const start = lowestInteger(X); // ℕ, 2ℕ + 1: bounded below
      // Bounds such as √10: the integers around their enclosures, each one tested exactly.
      if (!isNum(hi) || !(isNum(lo) || (start !== null && isInfinite(lo)))) {
        const eh = isInfinite(hi) ? null : enclose(hi);
        const el = isInfinite(lo) ? null : enclose(lo);
        if (!eh || !(el || start !== null)) continue;
        const from = el ? el.lo.p / el.lo.q - 2n : start! - 1n;
        const to = eh.hi.p / eh.hi.q + 2n;
        if (to - from > BigInt(LIMIT)) return null;
        const ints: Num[] = [];
        for (let k = from; k <= to; k++) if (hasIntegerIn(X, k)) ints.push({ t: 'num', p: k, q: 1n });
        const kept = filterIn(ints, Y, true);
        return kept ? finiteOf(kept) : null;
      }
      const from = isNum(lo) ? (lo.p / lo.q) - 1n : start! - 1n;
      const to = hi.p / hi.q + 1n;
      if (to - from > BigInt(LIMIT)) return null;
      const found = integersBetween(op('inter', X, Y), from, to);
      return found ? finiteOf(found.map((k) => ({ t: 'num', p: k, q: 1n }) as Num)) : null;
    }
  }
  return null;
}

/** Whether a set has infinitely many elements, for sure: ℝ, ℕ…, or an interval [a, b] with a < b. */
function infinite(t: Term): boolean {
  if (t.t === 'set') return true;
  if (t.t === 'op' && INTERVAL_OPS.includes(t.op)) {
    const [lo, hi] = t.args;
    if (isInfinite(lo) || isInfinite(hi)) return true;
    return isNum(lo) && isNum(hi) && cmp(lo, hi) < 0;
  }
  return false;
}

/** Equality of two sets of numbers, computed: both finite and compared, or finite against infinite. */
function equalSets(a: Term, b: Term): Decision | null {
  const fa = finiteSet(a);
  const fb = finiteSet(b);
  const shown = (t: Term, f: Term | null) => (f && key(f) !== key(t) ? `${show(t)} = ${show(f)}` : null);
  if (fa && fb) {
    const steps = [shown(a, fa), shown(b, fb)].filter(Boolean).join(', ');
    return { value: key(fa) === key(fb), by: `Computation on sets${steps ? `: ${steps}` : ''}` };
  }
  if ((fa && infinite(b)) || (fb && infinite(a))) {
    const [f, inf] = fa ? [a, b] : [b, a];
    return { value: false, by: `Computation on sets: ${show(f)} is finite, ${show(inf)} is not` };
  }
  // Infinite sets: compared on each part of ℝ, for each kind of number; sets of integers by their residues.
  return isSetTerm(a) && isSetTerm(b) ? (compareSets(a, b, 'eq', memberOf) ?? compareIntegers(a, b, 'eq')) : null;
}

/** Membership of a number in a set, by the deciders: true, false, or null if not decided. */
function memberOf(x: Num, set: Term): boolean | null {
  const d = decide(op('in', x, set));
  return d ? d.value : null;
}

/** A set expression (not a number): a number set, an interval, a finite set, or an operation on sets. */
function isSetTerm(t: Term): boolean {
  if (t.t === 'set') return true;
  return t.t === 'op' && [...INTERVAL_OPS, 'finite', 'union', 'inter', 'setminus', 'affset'].includes(t.op);
}

export function decide(p: Term): Decision | null {
  if (p.t !== 'op') return null;
  const [a, b] = p.args;
  switch (p.op) {
    case 'not': {
      const d = decide(a);
      return d && { value: !d.value, by: d.by };
    }
    case 'lt': {
      if (isNum(a) && isNum(b)) return { value: cmp(a, b) < 0, by: 'Exact computation' };
      // Closed expressions such as π or √2: settled when their enclosures do not overlap.
      const c = compareByBounds(a, b);
      return c === null ? null : { value: c < 0, by: BOUNDS };
    }
    case 'le': {
      if (isNum(a) && isNum(b)) return { value: cmp(a, b) <= 0, by: 'Exact computation' };
      const c = compareByBounds(a, b);
      return c === null ? null : { value: c <= 0, by: BOUNDS };
    }
    case 'eq': {
      if (isNum(a) && isNum(b)) return { value: cmp(a, b) === 0, by: 'Exact computation' };
      if (key(a) === key(b)) return { value: true, by: 'Identity' };
      const sets = equalSets(a, b);
      if (sets) return sets;
      // Rational values computed exactly (|-1| = 1, (-2)^2 = 4): equal or not.
      const ea = enclose(a), eb = enclose(b);
      const point = (e: ReturnType<typeof enclose>) => e !== null && e.lo.p * e.hi.q === e.hi.p * e.lo.q;
      if (point(ea) && point(eb)) return { value: ea!.lo.p * eb!.lo.q === eb!.lo.p * ea!.lo.q, by: 'Exact computation' };
      // Disjoint enclosures prove a ≠ b; overlapping ones prove nothing (√2·√8 = 4 stays open).
      const c = compareByBounds(a, b);
      return c === -1 || c === 1 ? { value: false, by: BOUNDS } : null;
    }
    case 'in':
      if (b.t === 'op' && (b.op === 'setminus' || b.op === 'union' || b.op === 'inter')) {
        const l = decide({ t: 'op', op: 'in', args: [a, b.args[0]] });
        const r = decide({ t: 'op', op: 'in', args: [a, b.args[1]] });
        const by = l?.by ?? r?.by ?? 'Exact computation';
        if (b.op === 'setminus') {
          if (l && !l.value) return { value: false, by };
          if (r && r.value) return { value: false, by };
          return l && r ? { value: true, by } : null;
        }
        if (b.op === 'union') {
          if ((l && l.value) || (r && r.value)) return { value: true, by };
          return l && r ? { value: false, by } : null;
        }
        if ((l && !l.value) || (r && !r.value)) return { value: false, by };
        return l && r ? { value: true, by } : null;
      }
      if (isNum(a) && b.t === 'set') {
        const value = numIn(a, b.name);
        // When it is false, say why: 1/2 is not an integer, -3 is negative.
        const why = value ? 'Exact computation' : a.q !== 1n ? `${show(a)} is not an integer` : `${show(a)} is negative`;
        return { value, by: why };
      }
      if (isNum(a) && b.t === 'op' && INTERVAL_OPS.includes(b.op) && b.args.every((e) => isNum(e) || isInfinite(e))) {
        // ]−∞, c[ and ]c, +∞[: an infinite bound holds for every number.
        const lo = isInfinite(b.args[0]) ? 1 : cmp(a, b.args[0] as Num);
        const hi = isInfinite(b.args[1]) ? -1 : cmp(a, b.args[1] as Num);
        const okLo = b.op === 'icc' || b.op === 'ico' ? lo >= 0 : lo > 0;
        const okHi = b.op === 'icc' || b.op === 'ioc' ? hi <= 0 : hi < 0;
        return { value: okLo && okHi, by: 'Exact computation' };
      }
      if (b.t === 'op' && b.op === 'finite' && b.args.every(isNum) && isNum(a)) {
        return { value: b.args.some((e) => cmp(a, e as Num) === 0), by: 'Exact computation' };
      }
      // √10 ∈ ℕ: strictly between two consecutive integers, it is not an integer.
      if (!isNum(a) && b.t === 'set' && (b.name === 'N' || b.name === 'Z')) {
        const e = enclose(a);
        if (e) {
          const lo = e.lo.p / e.lo.q - (e.lo.p < 0n && e.lo.p % e.lo.q !== 0n ? 1n : 0n); // ⌊lo⌋
          const strictlyAbove = e.lo.p > lo * e.lo.q; // lo is not an integer itself
          if (strictlyAbove && e.hi.p < (lo + 1n) * e.hi.q) {
            return { value: false, by: `${show(a)} is not an integer: ${lo} < ${show(a)} < ${lo + 1n}` };
          }
        }
      }
      // A closed expression that can be enclosed is a real number: π ∈ ℝ, √2 ∈ ℂ.
      if (!isNum(a) && b.t === 'set' && (b.name === 'R' || b.name === 'C') && enclose(a)) {
        return { value: true, by: BOUNDS };
      }
      // π ∈ [3, 4], 3 ∈ ]-√10, √10[: both bounds compared through enclosures.
      if (b.t === 'op' && INTERVAL_OPS.includes(b.op)) {
        const lo = isInfinite(b.args[0]) ? 1 : compareByBounds(a, b.args[0]);
        const hi = isInfinite(b.args[1]) ? -1 : compareByBounds(a, b.args[1]);
        if (lo === null || hi === null) return null;
        const okLo = b.op === 'icc' || b.op === 'ico' ? lo >= 0 : lo > 0;
        const okHi = b.op === 'icc' || b.op === 'ioc' ? hi <= 0 : hi < 0;
        return { value: okLo && okHi, by: BOUNDS };
      }
      return null;
    case 'subsetneq': {
      if (a.t === 'set' && b.t === 'set') {
        return { value: ORDER.indexOf(a.name) < ORDER.indexOf(b.name), by: NUMBER_SETS };
      }
      // A ⊊ B ⇔ A ⊆ B ∧ A ≠ B.
      const broad = decide(op('subseteq', a, b));
      if (broad && !broad.value) return broad;
      const same = decide(op('eq', a, b));
      if (same && same.value) return { value: false, by: `${STRICT}; here ${show(a)} = ${show(b)} (${detail(same.by)})` };
      if (broad && same) return { value: true, by: `${STRICT}; here ${detail(broad.by)}, and ${detail(same.by)}` };
      return null;
    }
    case 'subseteq':
      if (a.t === 'set' && b.t === 'set') {
        return { value: ORDER.indexOf(a.name) <= ORDER.indexOf(b.name), by: NUMBER_SETS };
      }
      // An interval is a part of ℝ by definition.
      if (a.t === 'op' && INTERVAL_OPS.includes(a.op) && b.t === 'set' && (b.name === 'R' || b.name === 'C')) {
        return { value: true, by: 'Definition of an interval' };
      }
      // A ⊆ B between computable sets of numbers (inclusion in the broad sense).
      return isSetTerm(a) && isSetTerm(b) ? (compareSets(a, b, 'subseteq', memberOf) ?? compareIntegers(a, b, 'subseteq')) : null;
  }
  return null;
}
