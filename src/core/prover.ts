/*
 * Reasoning: forward chaining on arrival of facts, backward chaining for
 * questions, contradiction detection and the four-valued decision.
 */
import { decide } from './deciders';
import type { Fact, KB, Proof, Theorem } from './kb';
import {
  canonical, isGround, key, op, renamer, show, substitute, unify,
  type Subst, type Term,
} from './terms';
import { findWitnesses, type Witnesses } from './witness';

export const FORWARD_LIMIT = 5000;
export const BACKWARD_DEPTH = 8;

export class Contradiction extends Error {
  constructor(readonly fact: Fact, readonly reason: string, readonly other: Proof | null) {
    super(`Contradiction : ${show(fact.prop)} — ${reason}`);
  }
}

// ================================================================ forward

function* matchPremises(kb: KB, premises: Term[], s: Subst): Generator<[Subst, Proof[]]> {
  if (premises.length === 0) {
    yield [s, []];
    return;
  }
  const g = substitute(premises[0], s);
  const rest = premises.slice(1);
  if (isGround(g)) {
    const d = decide(g);
    if (d) {
      if (d.value) for (const [s2, ps] of matchPremises(kb, rest, s)) yield [s2, [deciderProof(g, d.by), ...ps]];
      return;
    }
    const f = kb.facts.get(key(g));
    if (f) for (const [s2, ps] of matchPremises(kb, rest, s)) yield [s2, [f.proof, ...ps]];
    return;
  }
  for (const f of kb.facts.values()) {
    const u = unify(g, f.prop, s);
    if (u) for (const [s2, ps] of matchPremises(kb, rest, u)) yield [s2, [f.proof, ...ps]];
  }
}

function deciderProof(prop: Term, by: string): Proof {
  return { prop, kind: 'decider', label: by, children: [] };
}

function checkConsistency(kb: KB, f: Fact): void {
  const p = f.prop;
  const d = decide(p);
  if (d && !d.value) throw new Contradiction(f, `c'est faux (${d.by})`, null);
  if (p.t === 'op' && p.op === 'not') {
    const inner = p.args[0];
    const known = kb.facts.get(key(inner));
    if (known) throw new Contradiction(f, `alors que ${show(inner)} est établi`, known.proof);
    const di = decide(inner);
    if (di && di.value) throw new Contradiction(f, `alors que ${show(inner)} est vrai (${di.by})`, null);
  } else {
    const neg = kb.facts.get(key(op('not', p)));
    if (neg) throw new Contradiction(f, `alors que sa négation est établie`, neg.proof);
  }
}

/**
 * Adds a fact and everything the forward theorems derive from it.
 * Throws Contradiction (the caller restores the previous context).
 */
export function assertFact(kb: KB, prop: Term, proof: Proof): void {
  const queue: Fact[] = [{ prop: canonical(prop), proof }];
  let steps = 0;
  while (queue.length > 0) {
    const f = queue.shift()!;
    const p = f.prop;
    if (p.t === 'op' && p.op === 'and') {
      for (const part of p.args) queue.push({ prop: part, proof: f.proof });
      continue;
    }
    const k = key(p);
    if (kb.facts.has(k)) continue;
    checkConsistency(kb, f);
    kb.facts.set(k, f);
    if (++steps > FORWARD_LIMIT) break;

    for (const th of kb.theorems) {
      if (!th.forward) continue;
      th.premises.forEach((_, i) => {
        const rn = renamer();
        const prems = th.premises.map(rn);
        const s = unify(prems[i], p, new Map());
        if (!s) return;
        const others = prems.filter((_, j) => j !== i);
        for (const [s2, proofs] of matchPremises(kb, others, s)) {
          const concl = substitute(rn(th.conclusion), s2);
          if (!isGround(concl) || kb.facts.has(key(concl))) continue;
          const ordered = [...proofs.slice(0, i), f.proof, ...proofs.slice(i)];
          queue.push({ prop: concl, proof: { prop: concl, kind: th.admitted ? 'admitted' : 'thm', label: th.name, children: ordered } });
        }
      });
    }
  }
}

// ================================================================ backward

function* solve(kb: KB, goal: Term, s: Subst, depth: number, path: Set<string>): Generator<[Subst, Proof]> {
  const g = substitute(goal, s);
  if (isGround(g)) {
    const d = decide(g);
    if (d) {
      if (d.value) yield [s, deciderProof(g, d.by)];
      return;
    }
    if (g.t === 'op' && g.op === 'not') {
      const di = decide(g.args[0]);
      if (di && !di.value) {
        yield [s, deciderProof(g, di.by)];
        return;
      }
    }
    const f = kb.facts.get(key(g));
    if (f) {
      yield [s, f.proof];
      return;
    }
  } else {
    for (const f of kb.facts.values()) {
      const u = unify(g, f.prop, s);
      if (u) yield [u, f.proof];
    }
  }
  if (depth <= 0) return;
  const k = key(g);
  if (path.has(k)) return;
  const nextPath = new Set(path).add(k);
  for (const th of kb.theorems) {
    const rn = renamer();
    const concl = rn(th.conclusion);
    const u = unify(concl, g, s);
    if (!u) continue;
    for (const [s2, proofs] of solveAll(kb, th.premises.map(rn), u, depth - 1, nextPath)) {
      yield [s2, { prop: substitute(concl, s2), kind: th.admitted ? 'admitted' : 'thm', label: th.name, children: proofs }];
    }
  }
}

function* solveAll(kb: KB, goals: Term[], s: Subst, depth: number, path: Set<string>): Generator<[Subst, Proof[]]> {
  if (goals.length === 0) {
    yield [s, []];
    return;
  }
  // Most constrained goal first (fewest unbound variables), so the order in
  // which a theorem lists its premises does not matter.
  // Among equally constrained goals, prefer one a known fact already matches.
  let best = 0;
  let bestScore = Infinity;
  goals.forEach((g, i) => {
    const sg = substitute(g, s);
    const matchesFact = [...kb.facts.values()].some((f) => unify(sg, f.prop, new Map()) !== null);
    const score = countVars(sg) * 2 - (matchesFact ? 1 : 0);
    if (score < bestScore) [best, bestScore] = [i, score];
  });
  const rest = goals.filter((_, i) => i !== best);
  for (const [s1, p1] of solve(kb, goals[best], s, depth, path)) {
    for (const [s2, others] of solveAll(kb, rest, s1, depth, path)) {
      const proofs = [...others];
      proofs.splice(best, 0, p1); // keep the theorem's premise order in the proof
      yield [s2, proofs];
    }
  }
}

function countVars(t: Term, seen = new Set<string>()): number {
  if (t.t === 'var') seen.add(t.name);
  if (t.t === 'op') t.args.forEach((a) => countVars(a, seen));
  return seen.size;
}

export function prove(kb: KB, prop: Term): Proof | null {
  for (const [, proof] of solve(kb, canonical(prop), new Map(), BACKWARD_DEPTH, new Set())) return proof;
  return null;
}

// ================================================================ decision

export type Value = 'True' | 'False' | 'Independent' | 'Unknown';

export interface Answer {
  value: Value;
  proof?: Proof;
  /** For False obtained by contradiction: what assuming the proposition led to. */
  refutation?: Contradiction;
  witnesses?: Witnesses;
}

function negate(a: Answer): Answer {
  switch (a.value) {
    case 'True': return { ...a, value: 'False' };
    case 'False': return { ...a, value: 'True' };
    case 'Independent': return { value: 'Independent', witnesses: a.witnesses && { whenTrue: a.witnesses.whenFalse, whenFalse: a.witnesses.whenTrue } };
    default: return a;
  }
}

export function decideProp(kb: KB, prop: Term): Answer {
  const p = canonical(prop);
  if (p.t === 'op') {
    switch (p.op) {
      case 'not': return negate(decideProp(kb, p.args[0]));
      case 'and': {
        const a = decideProp(kb, p.args[0]);
        if (a.value === 'False') return a;
        const b = decideProp(kb, p.args[1]);
        if (b.value === 'False') return b;
        if (a.value === 'True' && b.value === 'True') return { value: 'True' };
        return independentOrUnknown(kb, p);
      }
      case 'or': {
        const a = decideProp(kb, p.args[0]);
        if (a.value === 'True') return a;
        const b = decideProp(kb, p.args[1]);
        if (b.value === 'True') return b;
        if (a.value === 'False' && b.value === 'False') return { value: 'False' };
        return independentOrUnknown(kb, p);
      }
      case 'implies':
        return decideProp(kb, op('or', op('not', p.args[0]), p.args[1]));
    }
  }

  // 1. Direct computation.
  if (isGround(p)) {
    const d = decide(p);
    if (d) return { value: d.value ? 'True' : 'False', proof: deciderProof(p, d.by) };
  }
  // 2. A proof from hypotheses and theorems.
  const proof = prove(kb, p);
  if (proof) return { value: 'True', proof };
  // 3. A proof of the negation.
  const negProof = prove(kb, op('not', p));
  if (negProof) return { value: 'False', proof: negProof };
  // 4. A refutation: assuming p leads to a contradiction.
  const trial = kb.clone();
  try {
    assertFact(trial, p, { prop: p, kind: 'absurd', label: 'supposé, pour raisonner par l\'absurde', children: [] });
  } catch (e) {
    if (e instanceof Contradiction) return { value: 'False', refutation: e };
    throw e;
  }
  // 5. Two examples compatible with the hypotheses, one each way.
  return independentOrUnknown(kb, p);
}

function independentOrUnknown(kb: KB, p: Term): Answer {
  const w = findWitnesses(kb, p);
  return w ? { value: 'Independent', witnesses: w } : { value: 'Unknown' };
}

// ================================================================ theorems

/** Turns "∀ vars, P₁ ∧ … ∧ Pₙ ⇒ C" into a rule; the listed names become pattern variables. */
export function makeTheorem(name: string, vars: string[], body: Term, forward: boolean, admitted: boolean): Theorem {
  const toVar = (t: Term): Term => {
    if (t.t === 'sym' && vars.includes(t.name)) return { t: 'var', name: t.name };
    if (t.t === 'op') return { t: 'op', op: t.op, args: t.args.map(toVar) };
    return t;
  };
  const b = canonical(toVar(body));
  const flatten = (t: Term): Term[] => (t.t === 'op' && t.op === 'and' ? t.args.flatMap(flatten) : [t]);
  if (b.t === 'op' && b.op === 'implies') {
    return { name, premises: flatten(b.args[0]), conclusion: b.args[1], forward, admitted };
  }
  return { name, premises: [], conclusion: b, forward, admitted };
}
