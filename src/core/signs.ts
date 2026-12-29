/*
 * Sign rules: the sign of an expression from the signs of its parts.
 *
 *   a·b, a/b    positive × positive is positive, positive × negative is
 *               negative…; a/b needs b ≠ 0 with a known sign
 *   a + b       positive + non-negative is positive…
 *   -a, a - b   the sign is reversed
 *   aⁿ          even n: non-negative for a real a, positive if a ≠ 0;
 *               odd n: the sign of a
 *   |a|         non-negative, positive if a ≠ 0
 *   √a          non-negative, positive if a > 0
 *   exp a       positive for a real a
 *   ln a        positive if a > 1, negative if 0 < a < 1
 *
 * The sign of a part that is not built this way (x, f(x)…) comes from the
 * facts, through linear arithmetic. So with x ≠ 0, 1/|x| > 0; with x > 0
 * and y < 0, x·y < 0.
 *
 * Built into the engine rather than written as theorems: such rules match
 * almost any expression and would make the proof search explode.
 */
import { proveMembership } from './closure';
import { decide } from './deciders';
import type { KB, Proof } from './kb';
import { decideLinear, linearProof } from './linear';
import { key, op, type Term } from './terms';

export type Sign = 'pos' | 'neg' | 'nonneg' | 'nonpos' | 'nonzero';

const ZERO: Term = { t: 'num', p: 0n, q: 1n };
const ONE: Term = { t: 'num', p: 1n, q: 1n };

/** The proposition "t has this sign". */
export function signProp(t: Term, s: Sign): Term {
  switch (s) {
    case 'pos': return op('lt', ZERO, t);
    case 'neg': return op('lt', t, ZERO);
    case 'nonneg': return op('le', ZERO, t);
    case 'nonpos': return op('le', t, ZERO);
    case 'nonzero': return op('not', op('eq', t, ZERO));
  }
}

const FLIP: Record<Sign, Sign> = { pos: 'neg', neg: 'pos', nonneg: 'nonpos', nonpos: 'nonneg', nonzero: 'nonzero' };

/** A relation proved by computation (numbers, linear arithmetic): its proof, or null. */
function computed(kb: KB, p: Term): Proof | null {
  const d = decide(p);
  if (d) return d.value ? { prop: p, kind: 'decider', label: d.by, children: [] } : null;
  const lin = decideLinear(kb, p);
  return lin && lin.value ? linearProof(p, lin) : null;
}

function real(kb: KB, t: Term): Proof | null {
  const p = op('in', t, { t: 'set', name: 'R' });
  const f = kb.facts.get(key(p));
  return f ? f.proof : proveMembership(kb, p);
}

/** Proof that t has sign s, or null. */
export function proveSign(kb: KB, t: Term, s: Sign, depth = 0): Proof | null {
  if (depth > 12) return null;
  const goal = signProp(t, s);
  // Shown as the user would write it: |x| > 0 rather than 0 < |x|, 1 > 0 rather than 0 < 1.
  const shown = s === 'pos' ? op('gt', t, ZERO) : s === 'nonneg' ? op('ge', t, ZERO) : goal;
  const direct = computed(kb, goal);
  if (direct) return direct.kind === 'decider' && key(direct.prop) === key(goal) ? { ...direct, prop: shown } : direct;
  /** A step: its rule is cited by name and general statement, "Rule of signs for products: a > 0 ∧ b < 0 ⇒ a·b < 0". */
  const node = (rule: string, ...children: Proof[]): Proof => ({ prop: shown, kind: 'decider', label: rule, children });
  const sub = (u: Term, su: Sign) => proveSign(kb, u, su, depth + 1);
  /** The first combination of signs of the parts that works; `rule` states it from the parts' signs. */
  const firstOf = (options: [Term, Sign][][], rule: (signs: Sign[]) => string): Proof | null => {
    for (const parts of options) {
      const proofs: Proof[] = [];
      for (const [u, su] of parts) {
        const pr = sub(u, su);
        if (!pr) break;
        proofs.push(pr);
      }
      if (proofs.length === parts.length) return node(rule(parts.map(([, su]) => su)), ...proofs);
    }
    return null;
  };
  /** "Rule of signs for products: a > 0 ∧ b < 0 ⇒ a·b < 0" */
  const binary = (name: string, result: string) => (signs: Sign[]) =>
    `${name}: ${rel('a', signs[0])} ∧ ${rel('b', signs[1])} ⇒ ${rel(result, s)}`;
  // A weaker sign follows from a stronger one: x > 0 gives x ≥ 0 and x ≠ 0.
  const weaker = (): Proof | null => {
    const rule = (signs: Sign[]) => `Weaker sign: ${rel('a', signs[0])} ⇒ ${rel('a', s)}`;
    if (s === 'nonneg') return firstOf([[[t, 'pos']]], rule);
    if (s === 'nonpos') return firstOf([[[t, 'neg']]], rule);
    if (s === 'nonzero') return firstOf([[[t, 'pos']], [[t, 'neg']]], rule);
    return null;
  };
  if (t.t !== 'op') return null;
  const [a, b] = t.args;
  switch (t.op) {
    case 'neg':
      return firstOf([[[a, FLIP[s]]]], (signs) => `Sign of the opposite: ${rel('a', signs[0])} ⇒ ${rel('-a', s)}`);
    case 'sub':
      return proveSign(kb, op('add', a, op('neg', b)), s, depth + 1);
    case 'add': {
      const rule = binary('Rule of signs for sums', 'a + b');
      switch (s) {
        case 'pos': return firstOf([[[a, 'pos'], [b, 'nonneg']], [[a, 'nonneg'], [b, 'pos']]], rule);
        case 'neg': return firstOf([[[a, 'neg'], [b, 'nonpos']], [[a, 'nonpos'], [b, 'neg']]], rule);
        case 'nonneg': return firstOf([[[a, 'nonneg'], [b, 'nonneg']]], rule);
        case 'nonpos': return firstOf([[[a, 'nonpos'], [b, 'nonpos']]], rule);
        case 'nonzero': return weaker();
      }
      return null;
    }
    case 'mul':
    case 'div': {
      // For a/b, b must be non-zero: only its strict signs are used.
      const loose = t.op === 'mul';
      const rule = loose ? binary('Rule of signs for products', 'a·b') : binary('Rule of signs for quotients', 'a/b');
      switch (s) {
        case 'pos': return firstOf([[[a, 'pos'], [b, 'pos']], [[a, 'neg'], [b, 'neg']]], rule);
        case 'neg': return firstOf([[[a, 'pos'], [b, 'neg']], [[a, 'neg'], [b, 'pos']]], rule);
        case 'nonneg':
          return firstOf([
            [[a, 'nonneg'], [b, loose ? 'nonneg' : 'pos']],
            [[a, 'nonpos'], [b, loose ? 'nonpos' : 'neg']],
          ], rule);
        case 'nonpos':
          return firstOf([
            [[a, 'nonneg'], [b, loose ? 'nonpos' : 'neg']],
            [[a, 'nonpos'], [b, loose ? 'nonneg' : 'pos']],
          ], rule);
        case 'nonzero': return firstOf([[[a, 'nonzero'], [b, 'nonzero']]], rule);
      }
      return null;
    }
    case 'pow': {
      if (b.t !== 'num' || b.q !== 1n || b.p < 0n) return null;
      const power = `a${superscript(b.p)}`;
      if (b.p === 0n) return s === 'pos' || s === 'nonneg' || s === 'nonzero' ? node('Zero exponent: a⁰ = 1') : null;
      if (b.p % 2n === 1n) return firstOf([[[a, s]]], () => `Sign of an odd power: ${rel('a', s)} ⇒ ${rel(power, s)}`);
      // Even power of a real: never negative, zero only at 0.
      const r = real(kb, a);
      if (!r) return null;
      const nonneg = (): Proof => ({ ...node(`Sign of an even power: a ∈ ℝ ⇒ ${power} ≥ 0`, r), prop: op('ge', t, ZERO) });
      if (s === 'nonneg') return nonneg();
      if (s === 'pos' || s === 'nonzero') {
        const nz = sub(a, 'nonzero');
        return nz ? node(`Sign of an even power: ${power} ≥ 0 ∧ a ≠ 0 ⇒ ${rel(power, s)}`, nonneg(), nz) : null;
      }
      return null;
    }
    case 'fn:abs': {
      const nonneg = (): Proof => ({ ...node('Sign of an absolute value: |a| ≥ 0'), prop: op('ge', t, ZERO) });
      if (s === 'nonneg') return nonneg();
      if (s === 'pos' || s === 'nonzero') {
        const nz = sub(a, 'nonzero');
        return nz ? node(`Sign of an absolute value: |a| ≥ 0 ∧ a ≠ 0 ⇒ ${rel('|a|', s)}`, nonneg(), nz) : null;
      }
      return null;
    }
    case 'fn:sqrt': {
      // √a is only defined for a ≥ 0 (checked before any question).
      const nonneg = (): Proof => ({ ...node('Sign of a square root: √a ≥ 0'), prop: op('ge', t, ZERO) });
      if (s === 'nonneg') return nonneg();
      if (s === 'pos' || s === 'nonzero') {
        const p = sub(a, 'pos');
        return p ? node(`Sign of a square root: √a ≥ 0 ∧ a > 0 ⇒ ${rel('√a', s)}`, nonneg(), p) : null;
      }
      return null;
    }
    case 'fn:exp': {
      if (s !== 'pos' && s !== 'nonneg' && s !== 'nonzero') return null;
      const r = real(kb, a);
      return r ? node(`Sign of the exponential: a ∈ ℝ ⇒ ${rel('exp(a)', s)}`, r) : null;
    }
    case 'fn:ln': {
      // ln a > 0 ⇔ a > 1, ln a < 0 ⇔ a < 1 (a > 0 is checked before any question).
      const above = () => computed(kb, op('lt', ONE, a));
      const below = () => computed(kb, op('lt', a, ONE));
      const rule = (premise: string) => `Sign of the logarithm: ${premise} ⇒ ${rel('ln(a)', s)}`;
      if (s === 'pos' || s === 'nonneg') {
        const p = above();
        return p ? node(rule('a > 1'), p) : null;
      }
      if (s === 'neg' || s === 'nonpos') {
        const p = below();
        return p ? node(rule('a < 1'), p) : null;
      }
      const p = above();
      if (p) return node(rule('a > 1'), p);
      const q = below();
      return q ? node(rule('a < 1'), q) : null;
    }
  }
  return weaker();
}

/** "a > 0", "a ≠ 0"…: a sign as a relation, for the statement of a rule. */
function rel(x: string, s: Sign): string {
  return `${x} ${{ pos: '>', neg: '<', nonneg: '≥', nonpos: '≤', nonzero: '≠' }[s]} 0`;
}

/** 2 → "²", 10 → "¹⁰" */
function superscript(n: bigint): string {
  return [...n.toString()].map((d) => '⁰¹²³⁴⁵⁶⁷⁸⁹'[Number(d)]).join('');
}

/**
 * Decides a comparison by the sign rules: 0 < 1/|x|, x·y < 0, a/b ≠ 0…
 * Returns the answer with its proof, or null.
 */
export function decideBySigns(kb: KB, p: Term): { value: boolean; proof: Proof } | null {
  if (p.t !== 'op') return null;
  // The relation as "t has sign s", t being the difference of both sides (or one side if the other is 0).
  const isZero = (u: Term) => u.t === 'num' && u.p === 0n;
  const diff = (l: Term, r: Term): Term => (isZero(l) ? r : isZero(r) ? l : op('sub', r, l));
  // l < r: 0 < r is "r positive", l < 0 is "l negative", otherwise "r - l positive".
  const strict = (l: Term, r: Term): Sign => (isZero(r) && !isZero(l) ? 'neg' : 'pos');
  const loose = (l: Term, r: Term): Sign => (isZero(r) && !isZero(l) ? 'nonpos' : 'nonneg');
  let t: Term;
  let s: Sign;
  let negated = false;
  const [l, r] = p.args;
  switch (p.op) {
    case 'lt': [t, s] = [diff(l, r), strict(l, r)]; break;
    case 'le': [t, s] = [diff(l, r), loose(l, r)]; break;
    case 'eq': [t, s, negated] = [diff(l, r), 'nonzero', true]; break; // l = r is false if r - l ≠ 0
    case 'not': {
      const i = p.args[0];
      if (i.t !== 'op' || i.op !== 'eq') return null;
      [t, s] = [diff(i.args[0], i.args[1]), 'nonzero'];
      break;
    }
    default: return null;
  }
  const yes = proveSign(kb, t, s);
  if (yes) return { value: !negated, proof: relabel(yes, negated ? op('not', p) : p) };
  if (negated) return null;
  // The opposite sign proves it false: r - l ≤ 0 refutes l < r.
  const OPPOSITE: Partial<Record<Sign, Sign>> = { pos: 'nonpos', nonneg: 'neg', neg: 'nonneg', nonpos: 'pos' };
  const opposite = OPPOSITE[s] ?? null;
  const no = opposite && proveSign(kb, t, opposite);
  return no ? { value: false, proof: relabel(no, op('not', p)) } : null;
}

/** The sign proof, stated as the relation the user asked about. */
function relabel(proof: Proof, prop: Term): Proof {
  return key(proof.prop) === key(prop) ? proof : { ...proof, prop };
}
