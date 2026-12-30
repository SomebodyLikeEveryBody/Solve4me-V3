/*
 * Reasoning: forward chaining on arrival of facts, backward chaining for
 * questions, contradiction detection and the four-valued decision.
 */
import { decide } from './deciders';
import { decideLinear, linearProof, opaqueTerms } from './linear';
import { proveMembership } from './closure';
import { decideBySigns } from './signs';
import { formatRefs, type Fact, type KB, type Proof, type Theorem } from './kb';
import {
  canonical, isGround, key, op, renamer, show, substitute, symbolsOf, unify,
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

/**
 * A new fact that cannot hold. `reason` is a verb phrase completing the fact:
 * "y = 1" + "contradicts y ≠ 1 from statement 1 (linear arithmetic)".
 * `other`: the proof of the fact it contradicts, if any.
 */
/** A rule name inside a sentence: "(linear arithmetic)". */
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
    const cl = proveMembership(kb, g) ?? signProof(kb, g);
    if (cl) {
      for (const [s2, ps] of matchPremises(kb, rest, s)) yield [s2, [cl, ...ps]];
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
  return locatedList(kb, [fact]);
}

/** A list of facts, grouped by where they come from: "r ≠ 3, r ≠ 4 and 3 ≤ r in statement 9". */
function locatedList(kb: KB, facts: Fact[]): string {
  const groups: { texts: string[]; where: string }[] = [];
  for (const f of facts) {
    const ns = sources(f.proof);
    // As the user wrote it when it is their hypothesis.
    const text = show(f.proof.kind === 'hyp' ? f.proof.prop : f.prop);
    const where = ns.length ? ` ${f.proof.kind === 'hyp' ? 'in' : 'from'} ${formatRefs(kb.refStyle, ns)}` : '';
    const last = groups[groups.length - 1];
    if (last && last.where === where) last.texts.push(text);
    else groups.push({ texts: [text], where });
  }
  const and = (xs: string[]) => (xs.length < 2 ? xs.join('') : `${xs.slice(0, -1).join(', ')} and ${xs[xs.length - 1]}`);
  return and(groups.map((g) => `${and(g.texts)}${g.where}`));
}

function checkConsistency(kb: KB, f: Fact): void {
  const p = f.prop;
  const d = decide(p);
  if (d && !d.value) throw new Contradiction(f, `is false (${lower(d.by)})`, null);
  const lin = decideLinear(kb, p, f);
  if (lin && !lin.value && !lin.facts.length) throw new Contradiction(f, `is false (${lower(lin.by)})`, null);
  if (lin && !lin.value) {
    // The short name of the method: the wording of the step ("the sum of the premises") is for proofs.
    const method = lower(lin.by.split(':')[0]);
    throw new Contradiction(f, `contradicts ${locatedList(kb, lin.facts)} (${method})`, lin.facts[0]?.proof ?? null);
  }
  if (p.t === 'op' && p.op === 'not') {
    const inner = p.args[0];
    const known = kb.facts.get(key(inner));
    if (known) throw new Contradiction(f, `contradicts ${located(kb, known)}`, known.proof);
    const di = decide(inner);
    if (di && di.value) throw new Contradiction(f, `contradicts ${show(inner)}, which is true (${lower(di.by)})`, null);
  } else {
    const neg = kb.facts.get(key(op('not', p)));
    if (neg) throw new Contradiction(f, `contradicts its negation ${located(kb, neg)}`, neg.proof);
  }
}

/**
 * Adds a fact and everything the forward theorems derive from it.
 * Throws Contradiction (the caller restores the previous context).
 */
/**
 * The factors of a product that contain an object: (x - 1)·(x + 1) → x - 1, x + 1;
 * 2·(x - 1)² → x - 1 (constant factors and exponents left out). Null if not a product.
 */
function factorsOf(t: Term): Term[] | null {
  const out: Term[] = [];
  const walk = (u: Term): void => {
    if (u.t === 'op' && u.op === 'mul') return u.args.forEach(walk);
    if (u.t === 'op' && u.op === 'neg') return walk(u.args[0]);
    const [e, n] = u.t === 'op' ? u.args : [];
    if (u.t === 'op' && u.op === 'pow' && n.t === 'num' && n.q === 1n && n.p > 0n) return walk(e);
    if (symbolsOf(u).size === 0) return; // constant factors are left out
    if (!out.some((v) => key(v) === key(u))) out.push(u);
  };
  if (!(t.t === 'op' && (t.op === 'mul' || t.op === 'pow' || t.op === 'neg'))) return null;
  walk(t);
  return out;
}

/** What the zero product rule gives from a fact P ≠ 0 or P = 0, P a product. */
function zeroProductFacts(p: Term): { prop: Term; rule: string }[] {
  const isZero = (t: Term) => t.t === 'num' && t.p === 0n;
  const negated = p.t === 'op' && p.op === 'not';
  const rel = negated ? (p as Extract<Term, { t: 'op' }>).args[0] : p;
  if (rel.t !== 'op' || rel.op !== 'eq') return [];
  const [l, r] = rel.args;
  const product = isZero(r) ? l : isZero(l) ? r : null;
  if (!product) return [];
  const factors = factorsOf(product);
  if (!factors || factors.length === 0) return [];
  const zero: Term = { t: 'num', p: 0n, q: 1n };
  if (negated) {
    if (factors.length === 1 && key(factors[0]) === key(product)) return [];
    return factors.map((a) => ({ prop: op('not', op('eq', a, zero)), rule: 'Zero product rule: a·b ≠ 0 ⇒ a ≠ 0 ∧ b ≠ 0' }));
  }
  // A constant factor must be a nonzero number: π·x = 0 is left to other rules.
  if (mayHaveZeroConstant(product)) return [];
  // a·b = 0 is a disjunction, for reasoning by cases.
  if (factors.length > 1) {
    const or = factors.map((a) => op('eq', a, zero)).reduce((acc, e) => op('or', acc, e));
    return [{ prop: or, rule: 'Zero product rule: a·b = 0 ⇒ a = 0 ∨ b = 0' }];
  }
  if (key(factors[0]) === key(product)) return [];
  return [{ prop: op('eq', factors[0], zero), rule: 'Zero product rule: aⁿ = 0 ⇒ a = 0' }];
}

/** Whether a product has a constant factor not known here to be nonzero: 0, or a constant other than a number. */
function mayHaveZeroConstant(t: Term): boolean {
  if (t.t === 'num') return t.p === 0n;
  if (t.t !== 'op') return false;
  if (t.op === 'mul' || t.op === 'neg') return t.args.some(mayHaveZeroConstant);
  if (t.op === 'pow') return mayHaveZeroConstant(t.args[0]);
  return symbolsOf(t).size === 0; // √2 - √2…: not known to be nonzero here
}

export function assertFact(kb: KB, prop: Term, proof: Proof): void {
  const queue: Fact[] = [{ prop: canonical(prop), proof }];
  let steps = 0;
  while (queue.length > 0) {
    const f = queue.shift()!;
    const p = f.prop;
    if (p.t === 'op' && p.op === 'and') {
      // Each part gets its own proof node, so that `why` shows the part actually used.
      // Shown as the user wrote it (p > 0 rather than 0 < p) when the conjunction is theirs.
      // Nested conjunctions (a ∧ b ∧ c) are flattened, in reading order.
      const flat = (t: Term): Term[] => (t.t === 'op' && t.op === 'and' ? t.args.flatMap(flat) : [t]);
      const parts = flat(p);
      const asWritten = flat(f.proof.prop);
      const written = asWritten.length === parts.length ? asWritten : parts;
      for (const [i, part] of parts.entries()) {
        const proof: Proof = f.proof.kind === 'hyp'
          ? { ...f.proof, prop: written[i] }
          : { prop: part, kind: 'decider', label: 'Part of a conjunction', children: [f.proof] };
        queue.push({ prop: part, proof });
      }
      continue;
    }
    // A ⊊ B: A ⊆ B and A ≠ B (kept as a fact as well).
    if (p.t === 'op' && p.op === 'subsetneq') {
      const [a, b] = p.args;
      for (const part of [op('subseteq', a, b), op('not', op('eq', a, b))]) {
        queue.push({ prop: part, proof: { prop: part, kind: 'decider', label: 'Definition of a strict inclusion: A ⊊ B ⇔ A ⊆ B ∧ A ≠ B', children: [f.proof] } });
      }
    }
    // Zero product rule: a·b ≠ 0 gives a ≠ 0 and b ≠ 0; aⁿ = 0 (one factor only) gives a = 0.
    for (const z of zeroProductFacts(p)) {
      queue.push({ prop: z.prop, proof: { prop: z.prop, kind: 'decider', label: z.rule, children: [f.proof] } });
    }
    // x ∈ {a}: x = a.
    if (p.t === 'op' && p.op === 'in' && p.args[1].t === 'op' && p.args[1].op === 'finite' && p.args[1].args.length === 1) {
      const eq = op('eq', p.args[0], p.args[1].args[0]);
      queue.push({ prop: eq, proof: { prop: eq, kind: 'decider', label: 'Elements of a finite set: x ∈ {a} ⇒ x = a', children: [f.proof] } });
    }
    // x ∉ {a, b, …}: x differs from each element (kept as a fact as well).
    const inner = p.t === 'op' && p.op === 'not' ? p.args[0] : null;
    if (inner && inner.t === 'op' && inner.op === 'in' && inner.args[1].t === 'op' && inner.args[1].op === 'finite') {
      const [x, set] = inner.args as [Term, Extract<Term, { t: 'op' }>];
      for (const e of set.args) {
        const ne = op('not', op('eq', x, e));
        queue.push({ prop: ne, proof: { prop: ne, kind: 'decider', label: 'Elements of a finite set: x ∉ {a, b, …} ⇒ x ≠ a ∧ x ≠ b ∧ …', children: [f.proof] } });
      }
    }
    // x ∈ [a, b[: a ≤ x and x < b (an infinite bound gives nothing).
    if (p.t === 'op' && p.op === 'in' && p.args[1].t === 'op' && ['icc', 'ico', 'ioc', 'ioo'].includes(p.args[1].op)) {
      const [x, interval] = p.args as [Term, Extract<Term, { t: 'op' }>];
      const [a, b] = interval.args;
      const closedLeft = interval.op === 'icc' || interval.op === 'ico';
      const closedRight = interval.op === 'icc' || interval.op === 'ioc';
      const infinite = (t: Term) => t.t === 'op' && (t.op === 'inf' || (t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf'));
      // An infinite end is always open: [a, +∞[.
      const written = `${closedLeft && !infinite(a) ? '[' : ']'}${infinite(a) ? '-∞' : 'a'}, ${infinite(b) ? '+∞' : 'b'}${closedRight && !infinite(b) ? ']' : '['}`;
      const bounds: Term[] = [];
      if (!infinite(a)) bounds.push(op(closedLeft ? 'le' : 'lt', a, x));
      if (!infinite(b)) bounds.push(op(closedRight ? 'le' : 'lt', x, b));
      const statement = [
        !infinite(a) ? (closedLeft ? 'a ≤ x' : 'a < x') : null,
        !infinite(b) ? (closedRight ? 'x ≤ b' : 'x < b') : null,
      ].filter(Boolean).join(' ∧ ');
      for (const bound of bounds) {
        queue.push({ prop: bound, proof: { prop: bound, kind: 'decider', label: `Definition of an interval: x ∈ ${written} ⇒ ${statement}`, children: [f.proof] } });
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
          queue.push({ prop: concl, proof: { prop: concl, kind: th.admitted ? 'admitted' : 'thm', label: th.name, rule: theoremRule(th), children: ordered } });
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
    const cl = proveMembership(kb, g) ?? signProof(kb, g);
    if (cl) {
      yield [s, cl];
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
      yield [s2, { prop: substitute(concl, s2), kind: th.admitted ? 'admitted' : 'thm', label: th.name, rule: theoremRule(th), children: proofs }];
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
    case 'Independent': {
      const w = a.witnesses;
      return { value: 'Independent', witnesses: w && { whenTrue: w.whenFalse, whenFalse: w.whenTrue, someTrue: w.someFalse, someFalse: w.someTrue } };
    }
    default: return a;
  }
}

/** A relation the sign rules prove true (0 < 1/|x|): its proof, or null. */
function signProof(kb: KB, g: Term): Proof | null {
  const d = decideBySigns(kb, g);
  return d && d.value ? d.proof : null;
}

/**
 * A copy of the context with the signs of the non-linear terms of p that
 * the theorems can prove (0 ≤ |a|, 0 ≤ a²…), or null if there are none.
 */
function signsOf(kb: KB, p: Term): KB | null {
  const terms = opaqueTerms(p);
  if (!terms.length) return null;
  let trial: KB | null = null;
  for (const t of terms) {
    // cos and sin of a real number lie in [-1, 1].
    if (t.t === 'op' && (t.op === 'fn:cos' || t.op === 'fn:sin')) {
      const real = prove(kb, op('in', t.args[0], { t: 'set', name: 'R' }));
      if (real) {
        const name = t.op.slice(3);
        const label = `Bounds of ${name}: -1 ≤ ${name}(u) ≤ 1 for u ∈ ℝ`;
        const minusOne: Term = { t: 'num', p: -1n, q: 1n };
        const one: Term = { t: 'num', p: 1n, q: 1n };
        for (const bound of [op('le', minusOne, t), op('le', t, one)]) {
          if (kb.facts.has(key(bound))) continue;
          trial ??= kb.clone();
          try {
            assertFact(trial, bound, { prop: bound, kind: 'decider', label, children: [real] });
          } catch {
            return null;
          }
        }
      }
    }
    for (const sign of [op('le', { t: 'num', p: 0n, q: 1n }, t), op('lt', { t: 'num', p: 0n, q: 1n }, t)]) {
      if (kb.facts.has(key(sign))) continue;
      const proof = prove(kb, sign);
      if (!proof) continue;
      trial ??= kb.clone();
      try {
        assertFact(trial, sign, proof);
      } catch {
        return null; // a contradiction here is found by the other steps
      }
    }
  }
  return trial;
}

/**
 * x ∈ {a, b, …} for an object x: True if x = a for one of the elements, False
 * if x ≠ a for each of them; null otherwise (or if x is a number: computed).
 */
function decideFiniteMembership(kb: KB, x: Term, set: Term): Answer | null {
  if (isGround(x) && x.t !== 'sym' && !hasObjects(x)) return null;
  if (set.t !== 'op' || set.op !== 'finite' || set.args.length === 0) return null;
  const differences: Proof[] = [];
  for (const e of set.args) {
    const same = decideProp(kb, op('eq', x, e));
    if (same.value === 'True' && same.proof) {
      const prop = op('in', x, set);
      return { value: 'True', proof: { prop, kind: 'decider', label: 'Elements of a finite set: x = a ⇒ x ∈ {a, b, …}', children: [{ ...same.proof, prop: op('eq', x, e) }] } };
    }
    const differ = decideProp(kb, op('not', op('eq', x, e)));
    if (differ.value !== 'True' || !differ.proof) return null;
    differences.push(differ.proof);
  }
  const prop = op('not', op('in', x, set));
  return { value: 'False', proof: { prop, kind: 'decider', label: 'Elements of a finite set: x ≠ a ∧ x ≠ b ∧ … ⇒ x ∉ {a, b, …}', children: differences } };
}

/**
 * x ∈ [a, b[ for an object x, by its bounds: True if a ≤ x and x < b, False if
 * one of them is false; null otherwise. An infinite end gives no condition.
 */
function decideIntervalMembership(kb: KB, x: Term, set: Term): Answer | null {
  if (!hasObjects(x) || set.t !== 'op' || !['icc', 'ico', 'ioc', 'ioo'].includes(set.op)) return null;
  const [a, b] = set.args;
  const infinite = (t: Term) => t.t === 'op' && (t.op === 'inf' || (t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf'));
  const bounds: Term[] = [];
  if (!infinite(a)) bounds.push(set.op === 'icc' || set.op === 'ico' ? op('le', a, x) : op('lt', a, x));
  if (!infinite(b)) bounds.push(set.op === 'icc' || set.op === 'ioc' ? op('le', x, b) : op('lt', x, b));
  if (bounds.length === 0) return null;
  const rule = 'Definition of an interval: x ∈ [a, b] ⇔ a ≤ x ∧ x ≤ b';
  const proofs: Proof[] = [];
  for (const bound of bounds) {
    const d = decideProp(kb, bound);
    if (d.value === 'False' && d.proof) {
      const prop = op('not', op('in', x, set));
      // ¬(a ≤ x) is x < a; a proof that only restates a known fact is that fact's proof.
      const [l, r] = (bound as Extract<Term, { t: 'op' }>).args;
      const opposite = canonical(bound.t === 'op' && bound.op === 'le' ? op('lt', r, l) : op('le', r, l));
      const only = d.proof.children.length === 1 ? d.proof.children[0] : null;
      const step = only && key(canonical(only.prop)) === key(opposite) ? only : { ...d.proof, prop: opposite };
      return { value: 'False', proof: { prop, kind: 'decider', label: rule, children: [step] } };
    }
    if (d.value !== 'True' || !d.proof) return null;
    proofs.push(d.proof);
  }
  return { value: 'True', proof: { prop: op('in', x, set), kind: 'decider', label: rule, children: proofs } };
}

/**
 * x ∈ A ∖ B, A ∪ B or A ∩ B for an object x, from x ∈ A and x ∈ B:
 * t ∈ ℝ* from t ∈ ℝ and t ∉ {0}. Null if a part is not decided.
 */
function decideSetOperation(kb: KB, x: Term, set: Term): Answer | null {
  if (!hasObjects(x) || set.t !== 'op' || !['setminus', 'union', 'inter'].includes(set.op)) return null;
  const [A, B] = set.args;
  const inA = decideProp(kb, op('in', x, A));
  const inB = decideProp(kb, op('in', x, B));
  const decided = (a: Answer) => (a.value === 'True' || a.value === 'False') && a.proof;
  const step = (a: Answer, s: Term): Proof => ({ ...a.proof!, prop: a.value === 'True' ? op('in', x, s) : op('not', op('in', x, s)) });
  const RULES: Record<string, string> = {
    setminus: 'Definition of a set difference: x ∈ A ∖ B ⇔ x ∈ A ∧ x ∉ B',
    union: 'Definition of a union: x ∈ A ∪ B ⇔ x ∈ A ∨ x ∈ B',
    inter: 'Definition of an intersection: x ∈ A ∩ B ⇔ x ∈ A ∧ x ∈ B',
  };
  const answer = (value: boolean, children: Proof[]): Answer => ({
    value: value ? 'True' : 'False',
    proof: { prop: value ? op('in', x, set) : op('not', op('in', x, set)), kind: 'decider', label: RULES[set.op], children },
  });
  const t = (a: Answer) => decided(a) && a.value === 'True';
  const f = (a: Answer) => decided(a) && a.value === 'False';
  switch (set.op) {
    case 'setminus':
      if (t(inA) && f(inB)) return answer(true, [step(inA, A), step(inB, B)]);
      if (f(inA)) return answer(false, [step(inA, A)]);
      if (t(inB)) return answer(false, [step(inB, B)]);
      return null;
    case 'union':
      if (t(inA)) return answer(true, [step(inA, A)]);
      if (t(inB)) return answer(true, [step(inB, B)]);
      if (f(inA) && f(inB)) return answer(false, [step(inA, A), step(inB, B)]);
      return null;
    default:
      if (t(inA) && t(inB)) return answer(true, [step(inA, A), step(inB, B)]);
      if (f(inA)) return answer(false, [step(inA, A)]);
      if (f(inB)) return answer(false, [step(inB, B)]);
      return null;
  }
}

/** Whether a term contains a declared object (a symbol). */
function hasObjects(t: Term): boolean {
  return t.t === 'sym' || (t.t === 'op' && t.args.some(hasObjects));
}

/** The cases of a fact a ∨ b, x ∈ {a, b, …} (x = a, x = b…) or x ∈ A ∪ B (x ∈ A, x ∈ B); null if it has a single case. */
function casesOf(fact: Term): Term[] | null {
  // a ∨ b ∨ …: each member is a case.
  if (fact.t === 'op' && fact.op === 'or') {
    const members = (t: Term): Term[] => (t.t === 'op' && t.op === 'or' ? t.args.flatMap(members) : [t]);
    const cases = members(fact);
    return hasObjects(fact) && cases.length <= MAX_CASES ? cases : null;
  }
  if (fact.t !== 'op' || fact.op !== 'in' || !hasObjects(fact.args[0])) return null;
  const [x, set] = fact.args;
  const parts = (t: Term): Term[] => (t.t === 'op' && t.op === 'union' ? t.args.flatMap(parts) : [t]);
  const cases = parts(set).flatMap((u): Term[] => (u.t === 'op' && u.op === 'finite' ? u.args.map((e) => op('eq', x, e)) : [op('in', x, u)]));
  return cases.length >= 2 && cases.length <= MAX_CASES ? cases : null;
}

const MAX_CASES = 8;

/**
 * Reasoning by cases: with a fact x ∈ {-1, 1} or z ∈ ]-∞, -2[ ∪ ]2, +∞[, p is
 * decided in each case. True (or False) if it is so in every possible case; a
 * case that contradicts the hypotheses is impossible and left out. Null if a
 * case is not decided, or if the cases disagree.
 */
function decideByCases(kb: KB, p: Term, written: Term = p): Answer | null {
  const objects = new Set(objectsOf(p));
  // The facts that give values first (x ∈ {-1, 1}: cases x = -1, x = 1), then unions of sets,
  // then disjunctions (x - 1 = 0 ∨ x + 1 = 0): the plainest cases, and no case split inside a case.
  const rank = (t: Term) => (t.t === 'op' && t.op === 'in' ? (t.args[1].t === 'op' && t.args[1].op === 'finite' ? 0 : 1) : 2);
  const facts = [...kb.facts.values()].sort((a, b) => rank(a.prop) - rank(b.prop));
  for (const fact of facts) {
    const cases = casesOf(fact.prop);
    if (!cases) continue;
    const about = fact.prop.t === 'op' && fact.prop.op === 'in' ? fact.prop.args[0] : fact.prop;
    if (!objectsOf(about).some((o) => objects.has(o))) continue;
    // The cases as the user wrote them (x > 1 rather than 1 < x), for a disjunction of theirs.
    const flatOr = (t: Term): Term[] => (t.t === 'op' && t.op === 'or' ? t.args.flatMap(flatOr) : [t]);
    const asWritten = fact.proof.kind === 'hyp' && fact.prop.t === 'op' && fact.prop.op === 'or' ? flatOr(fact.proof.prop) : [];
    const shownCase = (i: number): Term => (asWritten.length === cases.length ? asWritten[i] : cases[i]);
    const children: Proof[] = [fact.proof];
    let value: 'True' | 'False' | null = null;
    let decided = true;
    for (const [i, c] of cases.entries()) {
      const trial = kb.clone();
      trial.facts.delete(key(fact.prop)); // no second split on the same fact
      try {
        assertFact(trial, c, { prop: shownCase(i), kind: 'hyp', label: 'case', children: [] });
      } catch (e) {
        if (!(e instanceof Contradiction)) throw e;
        children.push({ prop: c, kind: 'decider', label: `impossible: ${lower(e.reason)}`, text: `case ${show(shownCase(i))}`, children: [] });
        continue;
      }
      // x = a: p computed with a in place of x, if that settles it ((-1)⁴ = 1).
      const [cx, cv] = c.t === 'op' ? c.args : [];
      const value0 = c.t === 'op' && c.op === 'eq' && cx.t === 'sym' && !trial.facts.has(key(p)) ? decideProp(trial, replaceObject(p, cx.name, cv)) : null;
      const a: Answer = value0 && (value0.value === 'True' || value0.value === 'False') && value0.proof && cx.t === 'sym'
        ? { ...value0, proof: { prop: value0.value === 'True' ? p : op('not', p), kind: 'decider', label: `${cx.name} replaced by ${show(cv)}`, children: [{ ...value0.proof, prop: value0.value === 'True' ? replaceObject(p, cx.name, cv) : op('not', replaceObject(p, cx.name, cv)) }] } }
        : decideProp(trial, p);
      // Refuted in this case: assuming p contradicts the case.
      if (a.value === 'False' && !a.proof && a.refutation) {
        const r = a.refutation;
        a.proof = { prop: op('not', p), kind: 'decider', label: `assuming ${show(p)} leads to ${show(r.fact.prop)}, which ${r.reason}`, children: [r.fact.proof] };
      }
      if ((a.value !== 'True' && a.value !== 'False') || !a.proof || (value !== null && a.value !== value)) {
        decided = false;
        break;
      }
      value = a.value;
      const shown = a.value === 'True' ? p : op('not', p);
      children.push({ ...a.proof, prop: shown, text: `case ${show(shownCase(i))}: ${show(a.value === 'True' ? written : op('not', written))}` });
    }
    if (!decided || value === null) continue;
    const proved = value === 'True' ? p : op('not', p);
    const named = fact.proof.kind === 'hyp' ? fact.proof.prop : fact.prop; // as the user wrote it
    return { value, proof: { prop: proved, kind: 'decider', label: `Reasoning by cases: ${show(named)}`, children } };
  }
  return null;
}

/** t with the object `name` replaced by `value`. */
function replaceObject(t: Term, name: string, value: Term): Term {
  if (t.t === 'sym') return t.name === name ? value : t;
  return t.t === 'op' ? { ...t, args: t.args.map((a) => replaceObject(a, name, value)) } : t;
}

/** The names of the objects in a term. */
function objectsOf(t: Term): string[] {
  return t.t === 'sym' ? [t.name] : t.t === 'op' ? t.args.flatMap(objectsOf) : [];
}

const lower = (s: string): string => s.charAt(0).toLowerCase() + s.slice(1);

export function decideProp(kb: KB, prop: Term): Answer {
  const p = canonical(prop);
  // A known fact as it stands (a ∨ b, x ∈ [-1, 1]): its own proof.
  const known = kb.facts.get(key(p));
  if (known) return { value: 'True', proof: known.proof };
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
        if (a.value === 'True' && b.value === 'True') {
          const both = a.proof && b.proof ? { prop: p, kind: 'decider' as const, label: 'Both hold: a ∧ b', children: [a.proof, b.proof] } : undefined;
          return { value: 'True', proof: both };
        }
        return (isGround(p) ? decideByCases(kb, p, prop) : null) ?? independentOrUnknown(kb, p);
      }
      case 'or': {
        const a = decideProp(kb, p.args[0]);
        const one = (r: Answer): Answer => (r.proof ? { value: 'True', proof: { prop: p, kind: 'decider', label: 'One of them holds: a ⇒ a ∨ b', children: [r.proof] } } : r);
        if (a.value === 'True') return one(a);
        const b = decideProp(kb, p.args[1]);
        if (b.value === 'True') return one(b);
        if (a.value === 'False' && b.value === 'False') return { value: 'False' };
        // x = 1 ∨ x = 2 from x ∈ {1, 2}: true in each case.
        return (isGround(p) ? decideByCases(kb, p, prop) : null) ?? independentOrUnknown(kb, p);
      }
      case 'implies':
        return decideProp(kb, op('or', op('not', p.args[0]), p.args[1]));
      case 'in': {
        const byElements = decideFiniteMembership(kb, p.args[0], p.args[1]) ?? decideIntervalMembership(kb, p.args[0], p.args[1]) ?? decideSetOperation(kb, p.args[0], p.args[1]);
        if (byElements) return byElements;
        break;
      }
    }
  }

  // 1. Direct computation: numbers, then linear bounds on a single object.
  if (isGround(p)) {
    const d = decide(p);
    if (d) return { value: d.value ? 'True' : 'False', proof: deciderProof(p, d.by) };
    const lin = decideLinear(kb, p);
    if (lin) return { value: lin.value ? 'True' : 'False', proof: linearProof(p, lin) };
    const cl = proveMembership(kb, p);
    if (cl) return { value: 'True', proof: cl };
    const bySigns = decideBySigns(kb, p);
    if (bySigns) return { value: bySigns.value ? 'True' : 'False', proof: bySigns.proof };
    // Linear arithmetic sees |u - 1| or x² as plain objects: what theorems say about
    // their sign (0 ≤ |a|) is proved first, then given to it as facts.
    const signs = signsOf(kb, p);
    if (signs) {
      const withSigns = decideLinear(signs, p);
      if (withSigns) return { value: withSigns.value ? 'True' : 'False', proof: linearProof(p, withSigns) };
    }
  }
  // 2. A proof from hypotheses and theorems.
  const proof = prove(kb, p);
  if (proof) return { value: 'True', proof };
  // 3. A proof of the negation.
  const negProof = prove(kb, op('not', p));
  if (negProof) return { value: 'False', proof: negProof };
  // 4. Case analysis on a fact x ∈ {a, b} or x ∈ A ∪ B about an object of p.
  if (isGround(p)) {
    const byCases = decideByCases(kb, p, prop);
    if (byCases) return byCases;
  }
  // 5. A refutation: assuming p leads to a contradiction.
  const trial = kb.clone();
  try {
    assertFact(trial, p, { prop: p, kind: 'absurd', label: 'assumed, for a proof by contradiction', children: [] });
  } catch (e) {
    if (e instanceof Contradiction) return { value: 'False', refutation: e };
    throw e;
  }
  // 6. Two examples compatible with the hypotheses, one each way.
  return independentOrUnknown(kb, p);
}

function independentOrUnknown(kb: KB, p: Term): Answer {
  const w = findWitnesses(kb, p);
  return w ? { value: 'Independent', witnesses: w } : { value: 'Unknown' };
}

// ================================================================ theorems

/** Turns "∀ vars, P₁ ∧ … ∧ Pₙ ⇒ C" into a rule; the listed names become pattern variables. */
/** How a theorem is cited in a proof: "Set difference, right side: x ∈ A ∖ B ⇒ x ∉ B". */
function theoremRule(th: Theorem): string {
  return `${th.title}${th.admitted ? ' (admitted)' : ''}: ${th.statement}`;
}

export function makeTheorem(name: string, title: string, vars: string[], body: Term, forward: boolean, admitted: boolean): Theorem {
  const toVar = (t: Term): Term => {
    if (t.t === 'sym' && vars.includes(t.name)) return { t: 'var', name: t.name };
    if (t.t === 'op') return { t: 'op', op: t.op, args: t.args.map(toVar) };
    return t;
  };
  const b = canonical(toVar(body));
  const flatten = (t: Term): Term[] => (t.t === 'op' && t.op === 'and' ? t.args.flatMap(flatten) : [t]);
  const statement = show(body);
  if (b.t === 'op' && b.op === 'implies') {
    return { name, title, premises: flatten(b.args[0]), conclusion: b.args[1], forward, admitted, statement };
  }
  return { name, title, premises: [], conclusion: b, forward, admitted, statement };
}
