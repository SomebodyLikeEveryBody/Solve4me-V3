/*
 * Reasoning: forward chaining on arrival of facts, backward chaining for
 * questions, contradiction detection and the four-valued decision.
 */
import { decide } from './deciders';
import { decideLinear, linearProof } from './linear';
import { formatRefs, type Fact, type KB, type Proof, type Theorem } from './kb';
import {
  canonical, isGround, key, op, renamer, show, substitute, unify,
  type Subst, type Term,
} from './terms';
import { findWitnesses, type Witnesses } from './witness';

export const FORWARD_LIMIT = 5000;
export const BACKWARD_DEPTH = 8;
/** Maximum number of goals explored for one question: beyond it, the answer is Unknown. */
export const BACKWARD_BUDGET = 20000;

/**
 * State of one backward search. `failed` remembers ground goals already
 * shown unprovable at a given depth, so the same dead end is not explored
 * again through another path. A failure is only remembered if no cycle was
 * cut while exploring it: a goal that failed because it needed one of its
 * own ancestors may well succeed from another path.
 */
interface Search {
  steps: number;
  cuts: number;
  failed: Map<string, number>;
}

export class Contradiction extends Error {
  constructor(readonly fact: Fact, readonly reason: string, readonly other: Proof | null) {
    super(`Contradiction: ${show(fact.prop)} — ${reason}`);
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
    const lin = decideLinear(kb, g);
    if (lin) {
      if (lin.value) for (const [s2, ps] of matchPremises(kb, rest, s)) yield [s2, [linearProof(g, lin), ...ps]];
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

/** The user's statements a proof rests on, e.g. [1, 4]. */
function sources(proof: Proof, acc = new Set<number>()): number[] {
  if (proof.kind === 'hyp' && proof.at !== undefined) acc.add(proof.at);
  for (const c of proof.children) sources(c, acc);
  return [...acc].sort((a, b) => a - b);
}

/** "y ≠ 1 in statement 1" when stated as such, "y ≠ 1 from statement 1" when derived. */
function located(kb: KB, fact: Fact): string {
  const ns = sources(fact.proof);
  if (!ns.length) return show(fact.prop);
  return `${show(fact.prop)} ${fact.proof.kind === 'hyp' ? 'in' : 'from'} ${formatRefs(kb.refStyle, ns)}`;
}

function checkConsistency(kb: KB, f: Fact): void {
  const p = f.prop;
  const d = decide(p);
  if (d && !d.value) throw new Contradiction(f, `it is false (${d.by})`, null);
  const lin = decideLinear(kb, p, f);
  if (lin && !lin.value && !lin.facts.length) throw new Contradiction(f, `it is false (${lin.by})`, null);
  if (lin && !lin.value) {
    throw new Contradiction(f, `by ${lin.by}, it contradicts ${lin.facts.map((x) => located(kb, x)).join(', ')}`, lin.facts[0]?.proof ?? null);
  }
  if (p.t === 'op' && p.op === 'not') {
    const inner = p.args[0];
    const known = kb.facts.get(key(inner));
    if (known) throw new Contradiction(f, `whereas ${located(kb, known)} is established`, known.proof);
    const di = decide(inner);
    if (di && di.value) throw new Contradiction(f, `whereas ${show(inner)} is true (${di.by})`, null);
  } else {
    const neg = kb.facts.get(key(op('not', p)));
    if (neg) throw new Contradiction(f, `whereas its negation ${located(kb, neg)} is established`, neg.proof);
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
      // Each part gets its own proof node, so that `why` shows the part actually used.
      for (const part of p.args) {
        const proof: Proof = f.proof.kind === 'hyp'
          ? { ...f.proof, prop: part }
          : { prop: part, kind: 'decider', label: 'part of a conjunction', children: [f.proof] };
        queue.push({ prop: part, proof });
      }
      continue;
    }
    // x ∉ {a, b, …}: x differs from each element (kept as a fact as well).
    const inner = p.t === 'op' && p.op === 'not' ? p.args[0] : null;
    if (inner && inner.t === 'op' && inner.op === 'in' && inner.args[1].t === 'op' && inner.args[1].op === 'finite') {
      const [x, set] = inner.args as [Term, Extract<Term, { t: 'op' }>];
      for (const e of set.args) {
        const ne = op('not', op('eq', x, e));
        queue.push({ prop: ne, proof: { prop: ne, kind: 'decider', label: 'definition of a finite set', children: [f.proof] } });
      }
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

function* solve(kb: KB, goal: Term, s: Subst, depth: number, path: Set<string>, search: Search): Generator<[Subst, Proof]> {
  if (++search.steps > BACKWARD_BUDGET) return;
  const g = substitute(goal, s);
  const ground = isGround(g);
  const k = key(g);
  if (ground && (search.failed.get(k) ?? -1) >= depth) return;
  let found = false;
  const cutsBefore = search.cuts;
  for (const r of solveGoal(kb, g, s, depth, path, search)) {
    found = true;
    yield r;
  }
  const clean = search.cuts === cutsBefore && search.steps <= BACKWARD_BUDGET;
  if (ground && !found && clean) search.failed.set(k, Math.max(depth, search.failed.get(k) ?? -1));
}

function* solveGoal(kb: KB, g: Term, s: Subst, depth: number, path: Set<string>, search: Search): Generator<[Subst, Proof]> {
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
    const lin = decideLinear(kb, g);
    if (lin) {
      if (lin.value) yield [s, linearProof(g, lin)];
      return;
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
  if (path.has(k)) {
    search.cuts++;
    return;
  }
  const nextPath = new Set(path).add(k);
  // Theorems whose premises are fully determined by the goal come first:
  // sq_nonneg (∀ a, a ∈ ℝ ⇒ 0 ≤ a²) before le_trans, which has to guess a middle term.
  const candidates: { th: Theorem; concl: Term; premises: Term[]; u: Subst; free: number }[] = [];
  for (const th of kb.theorems) {
    const rn = renamer();
    const concl = rn(th.conclusion);
    const u = unify(concl, g, s);
    if (!u) continue;
    const premises = th.premises.map(rn);
    const free = premises.reduce((n, pr) => n + countVars(substitute(pr, u)), 0);
    candidates.push({ th, concl, premises, u, free });
  }
  candidates.sort((x, y) => x.free - y.free);
  for (const { th, concl, premises, u } of candidates) {
    for (const [s2, proofs] of solveAll(kb, premises, u, depth - 1, nextPath, search)) {
      yield [s2, { prop: substitute(concl, s2), kind: th.admitted ? 'admitted' : 'thm', label: th.name, children: proofs }];
    }
  }
}

function* solveAll(kb: KB, goals: Term[], s: Subst, depth: number, path: Set<string>, search: Search): Generator<[Subst, Proof[]]> {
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
  for (const [s1, p1] of solve(kb, goals[best], s, depth, path, search)) {
    for (const [s2, others] of solveAll(kb, rest, s1, depth, path, search)) {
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

/**
 * Iterative deepening: all proofs of depth 1 are tried, then depth 2, and so
 * on. A short proof (n ∈ ℕ ⇒ 0 ≤ n) is thus always found before the search
 * goes deep into a long, hopeless path. The step budget is shared.
 */
export function prove(kb: KB, prop: Term): Proof | null {
  const goal = canonical(prop);
  let steps = 0;
  for (let depth = 1; depth <= BACKWARD_DEPTH && steps <= BACKWARD_BUDGET; depth++) {
    const search: Search = { steps, cuts: 0, failed: new Map() };
    for (const [, proof] of solve(kb, goal, new Map(), depth, new Set(), search)) return proof;
    steps = search.steps;
  }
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
      case 'not': {
        const inner = decideProp(kb, p.args[0]);
        const res = negate(inner);
        // A computation that found "r - 1 = 0" false is shown as a proof of "r - 1 ≠ 0".
        if (res.proof && res.proof.kind === 'decider' && key(res.proof.prop) !== key(p)) {
          const only = res.proof.children.length === 1 ? res.proof.children[0] : null;
          // If the computation only restated a known fact, show that fact's proof directly.
          res.proof = only && key(only.prop) === key(p) ? only : { ...res.proof, prop: p };
        }
        return res;
      }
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

  // 1. Direct computation: numbers, then linear bounds on a single object.
  if (isGround(p)) {
    const d = decide(p);
    if (d) return { value: d.value ? 'True' : 'False', proof: deciderProof(p, d.by) };
    const lin = decideLinear(kb, p);
    if (lin) return { value: lin.value ? 'True' : 'False', proof: linearProof(p, lin) };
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
    assertFact(trial, p, { prop: p, kind: 'absurd', label: 'assumed, for a proof by contradiction', children: [] });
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
