/*
 * Membership of an expression in a number set, decided from its structure.
 *
 * ℕ ⊊ ℤ ⊊ ℚ ⊊ ℝ ⊊ ℂ, and each set is closed under some operations:
 *   ℕ  + ·                (and powers with a natural exponent)
 *   ℤ  + − ·
 *   ℚ  + − · /            (non-zero denominator)
 *   ℝ  + − · /, π, √a (a ≥ 0), exp, sin, cos, |·|, ln a (a > 0), roundings
 *   ℂ  + − · /
 * So with c ∈ ℝ, c/2 ∈ ℝ; with a ∈ ℤ and b ∈ ℕ, a + b ∈ ℤ and a + b ∈ ℝ.
 * The proof lists the memberships (and conditions) it rests on.
 *
 * This only proves memberships: failing to prove one says nothing.
 */
import type { KB, Proof } from './kb';
import { decide } from './deciders';
import { decideLinear, linearProof } from './linear';
import { key, op, type Term } from './terms';

const RANK: Record<string, number> = { N: 0, Z: 1, Q: 2, R: 3, C: 4 };
const NAMES = ['N', 'Z', 'Q', 'R', 'C'] as const;
const Q = RANK.Q;
const R = RANK.R;

const INTERVALS = new Set(['icc', 'ioo', 'ico', 'ioc']);

/** A condition such as b ≠ 0 or a ≥ 0, proved by computation: its proof, or null. */
function condition(kb: KB, p: Term): Proof | null {
  const d = decide(p);
  if (d) return d.value ? { prop: p, kind: 'decider', label: d.by, children: [] } : null;
  const lin = decideLinear(kb, p);
  return lin && lin.value ? linearProof(p, lin) : null;
}

const FN_NAME: Record<string, string> = { 'fn:exp': 'Exponential', 'fn:sin': 'Sine', 'fn:cos': 'Cosine' };
const SYMBOL: Record<string, string> = { N: 'ℕ', Z: 'ℤ', Q: 'ℚ', R: 'ℝ', C: 'ℂ' };
const inSet = (t: Term, rank: number): Term => op('in', t, { t: 'set', name: NAMES[rank] });
const step = (t: Term, rank: number, label: string, children: Proof[]): Proof =>
  ({ prop: inSet(t, rank), kind: 'decider', label, children });

/** Proof that t belongs to the number set of this rank, or null. */
function member(kb: KB, t: Term, rank: number): Proof | null {
  const S = SYMBOL[NAMES[rank]];
  // A known fact about t itself, or in a smaller set: t ∈ ℕ gives t ∈ ℝ, as ℕ ⊆ ℝ.
  for (const name of NAMES) {
    if (RANK[name] > rank) break;
    const f = kb.facts.get(key(op('in', t, { t: 'set', name })));
    if (f) return RANK[name] === rank ? f.proof : step(t, rank, `Inclusion of number sets: ${SYMBOL[name]} ⊆ ${S}`, [f.proof]);
  }
  if (rank >= R) {
    for (const f of kb.facts.values()) {
      const p = f.prop;
      if (p.t === 'op' && p.op === 'in' && p.args[1].t === 'op' && INTERVALS.has(p.args[1].op) && key(p.args[0]) === key(t)) {
        return step(t, rank, `Intervals: x ∈ [a, b] ⇒ x ∈ ${S}`, [f.proof]);
      }
    }
  }
  // An integer that is ≥ 0 is a natural number (x ∈ ℤ₊ gives x ∈ ℕ).
  if (rank === RANK.N && t.t !== 'num') {
    const z = member(kb, t, RANK.Z);
    const nonneg = z && condition(kb, op('le', { t: 'num', p: 0n, q: 1n }, t));
    if (z && nonneg) return step(t, rank, 'Natural numbers: n ∈ ℤ ∧ n ≥ 0 ⇒ n ∈ ℕ', [z, nonneg]);
  }
  if (t.t === 'num') {
    const ok = t.q !== 1n ? rank >= Q : t.p >= 0n || rank >= RANK.Z;
    return ok ? step(t, rank, 'Exact computation', []) : null;
  }
  if (t.t !== 'op') return null;
  /** All arguments in the set of rank r: their proofs, or null. */
  const all = (args: Term[], r: number): Proof[] | null => {
    const out: Proof[] = [];
    for (const a of args) {
      const m = member(kb, a, r);
      if (!m) return null;
      out.push(m);
    }
    return out;
  };
  const rule = (label: string, proofs: Proof[] | null, ...conditions: Term[]): Proof | null => {
    if (!proofs) return null;
    const more: Proof[] = [];
    for (const c of conditions) {
      const pc = condition(kb, c);
      if (!pc) return null;
      more.push(pc);
    }
    return step(t, rank, label, [...proofs, ...more]);
  };
  const ZERO: Term = { t: 'num', p: 0n, q: 1n };
  const [a, b] = t.args;
  switch (t.op) {
    case 'pi': return rank >= R ? step(t, rank, `Pi: π ∈ ${S}`, []) : null;
    case 'euler': return rank >= R ? step(t, rank, `Euler's number: ⅇ ∈ ${S}`, []) : null;
    case 'imag': return rank >= RANK.C ? step(t, rank, 'Imaginary unit: ⅈ ∈ ℂ', []) : null;
    case 'add': return rule(`Closure of ${S} under addition: a, b ∈ ${S} ⇒ a + b ∈ ${S}`, all(t.args, rank));
    case 'mul': return rule(`Closure of ${S} under multiplication: a, b ∈ ${S} ⇒ a·b ∈ ${S}`, all(t.args, rank));
    case 'sub': return rank >= RANK.Z ? rule(`Closure of ${S} under subtraction: a, b ∈ ${S} ⇒ a - b ∈ ${S}`, all(t.args, rank)) : null;
    case 'neg': return rank >= RANK.Z ? rule(`Closure of ${S} under the opposite: a ∈ ${S} ⇒ -a ∈ ${S}`, all(t.args, rank)) : null;
    case 'div':
      return rank >= Q ? rule(`Closure of ${S} under division: a, b ∈ ${S} ∧ b ≠ 0 ⇒ a/b ∈ ${S}`, all(t.args, rank), op('not', op('eq', b, ZERO))) : null;
    case 'pow':
      // A natural exponent: a product of the base by itself.
      return b.t === 'num' && b.q === 1n && b.p >= 0n ? rule(`Closure of ${S} under natural powers: a ∈ ${S} ∧ n ∈ ℕ ⇒ aⁿ ∈ ${S}`, all([a], rank)) : null;
    case 'fn:sqrt': return rank >= R ? rule('Square root of a real: a ∈ ℝ ∧ a ≥ 0 ⇒ √a ∈ ℝ', all([a], R), op('le', ZERO, a)) : null;
    case 'fn:ln': return rank >= R ? rule('Logarithm of a real: a ∈ ℝ ∧ a > 0 ⇒ ln(a) ∈ ℝ', all([a], R), op('lt', ZERO, a)) : null;
    case 'fn:exp':
    case 'fn:sin':
    case 'fn:cos': return rank >= R ? rule(`${FN_NAME[t.op]} of a real: a ∈ ℝ ⇒ ${t.op.slice(3)}(a) ∈ ℝ`, all([a], R)) : null;
    case 'fn:abs': return rank >= R ? rule('Absolute value: a ∈ ℂ ⇒ |a| ∈ ℝ', all([a], RANK.C)) : null;
    case 'fn:arctan': return rank >= R ? rule('Arctangent of a real: a ∈ ℝ ⇒ arctan(a) ∈ ℝ', all([a], R)) : null;
    case 'fn:arcsin':
    case 'fn:arccos': {
      const name = t.op.slice(3);
      const minusOne: Term = { t: 'num', p: -1n, q: 1n };
      const one: Term = { t: 'num', p: 1n, q: 1n };
      return rank >= R ? rule(`${name === 'arcsin' ? 'Arcsine' : 'Arccosine'} of a real: a ∈ ℝ ∧ -1 ≤ a ≤ 1 ⇒ ${name}(a) ∈ ℝ`, all([a], R), op('le', minusOne, a), op('le', a, one)) : null;
    }
    case 'fn:round':
    case 'fn:floor':
    case 'fn:ceil':
      // At 0 decimals an integer, otherwise a decimal number: a rational.
      if (b.t !== 'num') return null;
      if (b.p === 0n) return rank >= RANK.Z ? rule(`Rounding: x ∈ ℝ ⇒ ${t.op.slice(3)}(x) ∈ ℤ`, all([a], R)) : null;
      return rank >= Q ? rule(`Rounding: x ∈ ℝ ⇒ ${t.op.slice(3)}(x, n) ∈ ℚ`, all([a], R)) : null;
  }
  return null;
}

/** Proves `t ∈ ℕ/ℤ/ℚ/ℝ/ℂ` from the structure of t, or null. */
export function proveMembership(kb: KB, p: Term): Proof | null {
  if (p.t !== 'op' || p.op !== 'in') return null;
  const [t, set] = p.args;
  if (set.t !== 'set' || !(set.name in RANK)) return null;
  if (kb.facts.has(key(p))) return null; // a known fact: found as such
  return member(kb, t, RANK[set.name]);
}
