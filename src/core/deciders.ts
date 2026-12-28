/*
 * Decision procedures: propositions the engine settles by direct
 * computation rather than by theorems (exact arithmetic on rationals,
 * membership of a number in ℕ, ℤ, …, inclusions between predefined sets).
 *
 * They only answer when they are certain; otherwise they return null.
 */
import { compareByBounds, enclose } from './intervals';
import { key, type SetName, type Term } from './terms';

const BOUNDS = 'numerical bounds (interval arithmetic)';

export interface Decision { value: boolean; by: string }

type Num = Extract<Term, { t: 'num' }>;
const isNum = (t: Term): t is Num => t.t === 'num';

function cmp(a: Num, b: Num): number {
  const d = a.p * b.q - b.p * a.q;
  return d < 0n ? -1 : d > 0n ? 1 : 0;
}

const ORDER: SetName[] = ['N', 'Z', 'Q', 'R', 'C'];

function numIn(n: Num, s: SetName): boolean {
  switch (s) {
    case 'N': return n.q === 1n && n.p >= 0n;
    case 'Z': return n.q === 1n;
    default: return true; // every rational is in ℚ, ℝ and ℂ
  }
}

const INTERVAL_OPS = ['icc', 'ioo', 'ico', 'ioc'];

export function decide(p: Term): Decision | null {
  if (p.t !== 'op') return null;
  const [a, b] = p.args;
  switch (p.op) {
    case 'not': {
      const d = decide(a);
      return d && { value: !d.value, by: d.by };
    }
    case 'lt': {
      if (isNum(a) && isNum(b)) return { value: cmp(a, b) < 0, by: 'exact computation' };
      // Closed expressions such as π or √2: settled when their enclosures do not overlap.
      const c = compareByBounds(a, b);
      return c === null ? null : { value: c < 0, by: BOUNDS };
    }
    case 'le': {
      if (isNum(a) && isNum(b)) return { value: cmp(a, b) <= 0, by: 'exact computation' };
      const c = compareByBounds(a, b);
      return c === null ? null : { value: c <= 0, by: BOUNDS };
    }
    case 'eq': {
      if (isNum(a) && isNum(b)) return { value: cmp(a, b) === 0, by: 'exact computation' };
      if (key(a) === key(b)) return { value: true, by: 'identity' };
      // Disjoint enclosures prove a ≠ b; overlapping ones prove nothing (√2·√8 = 4 stays open).
      const c = compareByBounds(a, b);
      return c === -1 || c === 1 ? { value: false, by: BOUNDS } : null;
    }
    case 'in':
      if (b.t === 'op' && (b.op === 'setminus' || b.op === 'union' || b.op === 'inter')) {
        const l = decide({ t: 'op', op: 'in', args: [a, b.args[0]] });
        const r = decide({ t: 'op', op: 'in', args: [a, b.args[1]] });
        const by = l?.by ?? r?.by ?? 'exact computation';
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
      if (isNum(a) && b.t === 'set') return { value: numIn(a, b.name), by: `definition of ${'ℕℤℚℝℂ'[ORDER.indexOf(b.name)]}` };
      if (isNum(a) && b.t === 'op' && INTERVAL_OPS.includes(b.op) && isNum(b.args[0]) && isNum(b.args[1])) {
        const lo = cmp(a, b.args[0] as Num);
        const hi = cmp(a, b.args[1] as Num);
        const okLo = b.op === 'icc' || b.op === 'ico' ? lo >= 0 : lo > 0;
        const okHi = b.op === 'icc' || b.op === 'ioc' ? hi <= 0 : hi < 0;
        return { value: okLo && okHi, by: 'exact computation' };
      }
      if (b.t === 'op' && b.op === 'finite' && b.args.every(isNum) && isNum(a)) {
        return { value: b.args.some((e) => cmp(a, e as Num) === 0), by: 'exact computation' };
      }
      // A closed expression that can be enclosed is a real number: π ∈ ℝ, √2 ∈ ℂ.
      if (!isNum(a) && b.t === 'set' && (b.name === 'R' || b.name === 'C') && enclose(a)) {
        return { value: true, by: BOUNDS };
      }
      // π ∈ [3, 4]: both bounds compared through enclosures.
      if (!isNum(a) && b.t === 'op' && INTERVAL_OPS.includes(b.op)) {
        const lo = compareByBounds(a, b.args[0]);
        const hi = compareByBounds(a, b.args[1]);
        if (lo === null || hi === null) return null;
        const okLo = b.op === 'icc' || b.op === 'ico' ? lo >= 0 : lo > 0;
        const okHi = b.op === 'icc' || b.op === 'ioc' ? hi <= 0 : hi < 0;
        return { value: okLo && okHi, by: BOUNDS };
      }
      return null;
    case 'subset':
      if (a.t === 'set' && b.t === 'set') {
        return { value: ORDER.indexOf(a.name) <= ORDER.indexOf(b.name), by: 'ℕ ⊂ ℤ ⊂ ℚ ⊂ ℝ ⊂ ℂ' };
      }
      // An interval is a part of ℝ by definition.
      if (a.t === 'op' && INTERVAL_OPS.includes(a.op) && b.t === 'set' && (b.name === 'R' || b.name === 'C')) {
        return { value: true, by: 'definition of an interval' };
      }
      return null;
  }
  return null;
}
