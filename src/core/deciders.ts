/*
 * Decision procedures: propositions the engine settles by direct
 * computation rather than by theorems (exact arithmetic on rationals,
 * membership of a number in ℕ, ℤ, …, inclusions between predefined sets).
 *
 * They only answer when they are certain; otherwise they return null.
 */
import { key, type SetName, type Term } from './terms';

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
    case 'lt':
      return isNum(a) && isNum(b) ? { value: cmp(a, b) < 0, by: 'calcul exact' } : null;
    case 'le':
      return isNum(a) && isNum(b) ? { value: cmp(a, b) <= 0, by: 'calcul exact' } : null;
    case 'eq':
      if (isNum(a) && isNum(b)) return { value: cmp(a, b) === 0, by: 'calcul exact' };
      return key(a) === key(b) ? { value: true, by: 'identité' } : null;
    case 'in':
      if (isNum(a) && b.t === 'set') return { value: numIn(a, b.name), by: `définition de ${'ℕℤℚℝℂ'[ORDER.indexOf(b.name)]}` };
      if (isNum(a) && b.t === 'op' && INTERVAL_OPS.includes(b.op) && isNum(b.args[0]) && isNum(b.args[1])) {
        const lo = cmp(a, b.args[0] as Num);
        const hi = cmp(a, b.args[1] as Num);
        const okLo = b.op === 'icc' || b.op === 'ico' ? lo >= 0 : lo > 0;
        const okHi = b.op === 'icc' || b.op === 'ioc' ? hi <= 0 : hi < 0;
        return { value: okLo && okHi, by: 'calcul exact' };
      }
      if (b.t === 'op' && b.op === 'finite' && b.args.every(isNum) && isNum(a)) {
        return { value: b.args.some((e) => cmp(a, e as Num) === 0), by: 'calcul exact' };
      }
      return null;
    case 'subset':
      if (a.t === 'set' && b.t === 'set') {
        return { value: ORDER.indexOf(a.name) <= ORDER.indexOf(b.name), by: 'ℕ ⊂ ℤ ⊂ ℚ ⊂ ℝ ⊂ ℂ' };
      }
      // An interval is a part of ℝ by definition.
      if (a.t === 'op' && INTERVAL_OPS.includes(a.op) && b.t === 'set' && (b.name === 'R' || b.name === 'C')) {
        return { value: true, by: 'définition d\'un intervalle' };
      }
      return null;
  }
  return null;
}
