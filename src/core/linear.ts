/*
 * Linear arithmetic, decided by computation.
 *
 * Every relation whose two sides are linear combinations of objects
 * (x ≠ y, x - y ≠ 0, 2x + y ≤ 3, x < y …) is turned into a constraint
 *     c₁·x₁ + … + cₙ·xₙ + k  ⋈  0      with ⋈ one of =, <, ≤, ≠
 * and exact rational coefficients. A sub-term that is not linear (x², √x,
 * f(x)) is an opaque object of its own: x² + 1 > x² is still linear.
 *
 * A proposition P is proved when the known facts together with ¬P have no
 * solution. That is checked by:
 *   - Gaussian elimination of the equalities (x = y + 1 replaces x everywhere);
 *   - Fourier-Motzkin elimination of the inequalities: variables are removed
 *     one by one by adding inequalities with positive weights, until either a
 *     false constant inequality (0 < 0) appears, or none is left;
 *   - for the ≠ facts: a system with them has no solution exactly when the
 *     system without them has none, or forces one of them to be an equality.
 *
 * Every derived constraint remembers the facts it was built from, so a
 * contradiction gives the facts the proof rests on, which `why` shows.
 *
 * Integers. A constraint whose objects are all proved integers (n ∈ ℤ,
 * n ∈ ℕ, or sums and products of such) is rounded: with coprime integer
 * coefficients, n > 2 becomes n ≥ 3, 2n ≤ 5 becomes n ≤ 2, and 2n + 4m = 3
 * has no solution. Rounding is applied to the facts and to every derived
 * constraint. An integer n ≠ c is split into n ≤ c - 1 or n ≥ c + 1 when the
 * rest is not enough. This is not complete (the Omega test would be), but
 * every conclusion is valid.
 *
 * Soundness: each step is an algebraic identity with rational coefficients,
 * valid whatever the objects are, or a rounding valid for integers.
 */
import type { Fact, KB, Proof } from './kb';
import { key, type Term } from './terms';

// ------------------------------------------------------------------ rationals

interface Q { p: bigint; q: bigint }

function gcd(a: bigint, b: bigint): bigint {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}
function q(p: bigint, d: bigint = 1n): Q {
  if (d < 0n) [p, d] = [-p, -d];
  const g = gcd(p, d) || 1n;
  return { p: p / g, q: d / g };
}
const ZERO = q(0n);
const ONE = q(1n);
const add = (a: Q, b: Q) => q(a.p * b.q + b.p * a.q, a.q * b.q);
const mul = (a: Q, b: Q) => q(a.p * b.p, a.q * b.q);
const neg = (a: Q) => q(-a.p, a.q);
const inv = (a: Q) => q(a.q, a.p);
const abs = (a: Q) => (a.p < 0n ? neg(a) : a);
const qKey = (a: Q) => `${a.p}/${a.q}`;

// ------------------------------------------------------------------ linear forms

/** Σ coef·atom + k. Atoms are keyed by key(term). */
interface Form { c: Map<string, Q>; k: Q }

const constant = (k: Q): Form => ({ c: new Map(), k });

function combine(u: Form, a: Q, v: Form, b: Q): Form {
  const c = new Map<string, Q>();
  for (const [x, cx] of u.c) c.set(x, mul(a, cx));
  for (const [x, cx] of v.c) {
    const s = add(c.get(x) ?? ZERO, mul(b, cx));
    if (s.p === 0n) c.delete(x);
    else c.set(x, s);
  }
  return { c, k: add(mul(a, u.k), mul(b, v.k)) };
}
const scale = (u: Form, a: Q): Form => combine(u, a, constant(ZERO), ZERO);

/** Operations that make a set, a proposition or a tuple: never an arithmetic atom. */
const NOT_ARITHMETIC = new Set([
  'finite', 'icc', 'ioo', 'ico', 'ioc', 'Pow', 'FA', 'Fun', 'setminus', 'union', 'inter', 'tuple',
  'and', 'or', 'not', 'implies', 'in', 'eq', 'lt', 'le', 'gt', 'ge', 'subset',
]);

function hasObject(t: Term): boolean {
  if (t.t === 'sym') return true;
  return t.t === 'op' && t.args.some(hasObject);
}

function hasVar(t: Term): boolean {
  if (t.t === 'var') return true;
  return t.t === 'op' && t.args.some(hasVar);
}

/** The term behind each atom key, to know whether it is an integer. */
const atomTerms = new Map<string, Term>();

/** An object the arithmetic does not look into: x, x², √x, f(x)… */
function atom(t: Term): Form | null {
  if (t.t === 'set' || t.t === 'var' || hasVar(t)) return null;
  if (t.t === 'op' && NOT_ARITHMETIC.has(t.op)) return null;
  const k = key(t);
  atomTerms.set(k, t);
  return { c: new Map([[k, ONE]]), k: ZERO };
}

function linearize(t: Term): Form | null {
  switch (t.t) {
    case 'num': return constant(q(t.p, t.q));
    case 'sym': return atom(t);
    case 'op': {
      const [l, r] = t.args.length <= 2 ? t.args.map(linearize) : [null, null];
      switch (t.op) {
        case 'add': return l && r ? combine(l, ONE, r, ONE) : null;
        case 'sub': return l && r ? combine(l, ONE, r, neg(ONE)) : null;
        case 'neg': return l ? scale(l, neg(ONE)) : null;
        case 'mul':
          if (l && r && !l.c.size) return scale(r, l.k);
          if (l && r && !r.c.size) return scale(l, r.k);
          return atom(t); // x·y: an object of its own
        case 'div':
          if (l && r && !r.c.size && r.k.p !== 0n) return scale(l, inv(r.k));
          return atom(t);
      }
      return atom(t);
    }
  }
  return null;
}

// ------------------------------------------------------------------ constraints

type Rel = 'eq' | 'lt' | 'le' | 'ne';

interface Constraint {
  f: Form;
  rel: Rel;
  /** The facts this constraint was derived from. */
  from: Set<Fact>;
  /** Whether an integer rounding was used to obtain it. */
  rounded?: boolean;
}

/** A contradiction: the facts it rests on, and whether integer rounding was used. */
interface Cert { from: Set<Fact>; rounded: boolean }

/** The constraint `form ⋈ 0` stated by a relation, if both sides are linear. */
function constraintOf(p: Term): { f: Form; rel: Rel } | null {
  if (p.t !== 'op') return null;
  const diff = (a: Term, b: Term): Form | null => {
    const u = linearize(a);
    const v = linearize(b);
    return u && v ? combine(u, ONE, v, neg(ONE)) : null;
  };
  const make = (a: Term, b: Term, rel: Rel) => {
    const f = diff(a, b);
    return f ? { f, rel } : null;
  };
  const [a, b] = p.args;
  switch (p.op) {
    case 'lt': return make(a, b, 'lt');
    case 'le': return make(a, b, 'le');
    case 'gt': return make(b, a, 'lt');
    case 'ge': return make(b, a, 'le');
    case 'eq': return make(a, b, 'eq');
    case 'not': {
      const i = p.args[0];
      if (i.t !== 'op') return null;
      const [u, v] = i.args;
      switch (i.op) {
        case 'eq': return make(u, v, 'ne');
        case 'lt': return make(v, u, 'le'); // ¬(u < v): v ≤ u
        case 'le': return make(v, u, 'lt');
        case 'gt': return make(u, v, 'le');
        case 'ge': return make(u, v, 'lt');
      }
    }
  }
  return null;
}

/** ¬(f ⋈ 0), as a constraint. */
function negation(f: Form, rel: Rel): { f: Form; rel: Rel } {
  switch (rel) {
    case 'lt': return { f: scale(f, neg(ONE)), rel: 'le' }; // f ≥ 0
    case 'le': return { f: scale(f, neg(ONE)), rel: 'lt' }; // f > 0
    case 'eq': return { f, rel: 'ne' };
    case 'ne': return { f, rel: 'eq' };
  }
}

/** A constant constraint is false (0 < 0, 1 ≤ 0, 2 = 0, 0 ≠ 0). */
function falseConstant(c: { f: Form; rel: Rel }): boolean {
  if (c.f.c.size) return false;
  const s = c.f.k.p; // sign of the constant
  return { lt: s >= 0n, le: s > 0n, eq: s !== 0n, ne: s === 0n }[c.rel];
}

function union(...sets: Set<Fact>[]): Set<Fact> {
  const u = new Set<Fact>();
  for (const s of sets) for (const f of s) u.add(f);
  return u;
}

const cert = (c: Constraint): Cert => ({ from: c.from, rounded: !!c.rounded });
const merge = (...cs: Cert[]): Cert => ({ from: union(...cs.map((c) => c.from)), rounded: cs.some((c) => c.rounded) });

// ------------------------------------------------------------------ integers

/** For each object proved to be an integer: the facts proving it. */
type Ints = Map<string, Set<Fact>>;

const INTEGER_SETS = ['N', 'Z'] as const;

/** Whether a term is an integer, from the facts: the facts proving it, or null. */
function integerProof(kb: KB, t: Term): Set<Fact> | null {
  if (t.t === 'num') return t.q === 1n ? new Set() : null;
  if (t.t === 'sym') {
    for (const name of INTEGER_SETS) {
      const f = kb.facts.get(key({ t: 'op', op: 'in', args: [t, { t: 'set', name }] }));
      if (f) return new Set([f]);
    }
    return null;
  }
  if (t.t !== 'op') return null;
  if (t.op === 'pow') {
    const [b, e] = t.args;
    const pb = integerProof(kb, b);
    return pb && e.t === 'num' && e.q === 1n && e.p >= 0n ? pb : null;
  }
  if (t.op === 'add' || t.op === 'sub' || t.op === 'mul' || t.op === 'neg') {
    const ps = t.args.map((a) => integerProof(kb, a));
    return ps.every((x) => x) ? union(...(ps as Set<Fact>[])) : null;
  }
  return null;
}

function lcm(a: bigint, b: bigint): bigint {
  return (a / gcd(a, b)) * b;
}
const floorQ = (a: Q): bigint => (a.p >= 0n ? a.p / a.q : -((-a.p + a.q - 1n) / a.q));
const ceilQ = (a: Q): bigint => -floorQ(neg(a));

/**
 * Rounds a constraint whose objects are all integers. Returns the constraint
 * (unchanged when it does not apply), or null for a ≠ that always holds.
 */
function round(c: Constraint, ints: Ints): Constraint | null {
  if (!c.f.c.size || ![...c.f.c.keys()].every((x) => ints.has(x))) return c;
  // Scale to coprime integer coefficients: Σ aᵢ·xᵢ + k with aᵢ ∈ ℤ, gcd(aᵢ) = 1.
  let den = 1n;
  for (const v of c.f.c.values()) den = lcm(den, v.q);
  let g = 0n;
  for (const v of c.f.c.values()) g = gcd(g, v.p * (den / v.q));
  const f = scale(c.f, q(den, g));
  const k = f.k;
  const why = union(c.from, ...[...c.f.c.keys()].map((x) => ints.get(x)!));
  const withConstant = (n: bigint): Form => ({ c: f.c, k: q(n) });
  switch (c.rel) {
    case 'eq':
      // Σ aᵢ·xᵢ is an integer: it cannot equal a non-integer.
      if (k.q !== 1n) return { f: constant(ONE), rel: 'eq', from: why, rounded: true };
      return { ...c, f };
    case 'lt':
      // Σ aᵢ·xᵢ < -k  ⇔  Σ aᵢ·xᵢ ≤ ⌈-k⌉ - 1  ⇔  Σ aᵢ·xᵢ + ⌊k⌋ + 1 ≤ 0
      return { f: withConstant(floorQ(k) + 1n), rel: 'le', from: why, rounded: true };
    case 'le':
      if (k.q === 1n) return { ...c, f };
      // Σ aᵢ·xᵢ ≤ -k  ⇔  Σ aᵢ·xᵢ ≤ ⌊-k⌋  ⇔  Σ aᵢ·xᵢ + ⌈k⌉ ≤ 0
      return { f: withConstant(ceilQ(k)), rel: 'le', from: why, rounded: true };
    case 'ne':
      return k.q !== 1n ? null : { ...c, f };
  }
}

function roundAll(cs: Constraint[], ints: Ints): Constraint[] {
  return cs.map((c) => round(c, ints)).filter((c): c is Constraint => c !== null);
}

/** Above this many constraints, Fourier-Motzkin gives up (no proof, never a wrong one). */
const LIMIT = 3000;

/**
 * Whether the equalities and inequalities have no solution. Returns the
 * contradiction, or null when there is a solution (or the computation was
 * too large).
 */
function contradiction(input: Constraint[], ints: Ints): Cert | null {
  let cs = roundAll(input, ints);
  for (const c of cs) if (falseConstant(c)) return cert(c);
  // 1. Gaussian elimination: an equality c·x + rest = 0 replaces x by -rest/c.
  for (;;) {
    const i = cs.findIndex((c) => c.rel === 'eq' && c.f.c.size > 0);
    if (i < 0) break;
    const e = cs[i];
    const [x, cx] = e.f.c.entries().next().value as [string, Q];
    cs = roundAll(cs.filter((_, j) => j !== i).map((c) => {
      const cy = c.f.c.get(x);
      if (!cy) return c;
      return {
        f: combine(c.f, ONE, e.f, neg(mul(cy, inv(cx)))),
        rel: c.rel,
        from: union(c.from, e.from),
        rounded: c.rounded || e.rounded,
      };
    }), ints);
    for (const c of cs) if (falseConstant(c)) return cert(c);
  }
  // 2. Fourier-Motzkin on the inequalities.
  let ineqs = cs.filter((c) => c.f.c.size > 0);
  while (ineqs.length) {
    // Eliminate the object producing the fewest new inequalities.
    const count = new Map<string, [number, number]>();
    for (const c of ineqs) {
      for (const [x, cx] of c.f.c) {
        const n = count.get(x) ?? [0, 0];
        n[cx.p > 0n ? 0 : 1]++;
        count.set(x, n);
      }
    }
    let best = '';
    let cost = Infinity;
    for (const [x, [pos, negs]] of count) {
      const k = pos * negs - pos - negs;
      if (k < cost) [best, cost] = [x, k];
    }
    const pos: Constraint[] = [];
    const negs: Constraint[] = [];
    const rest: Constraint[] = [];
    for (const c of ineqs) {
      const cx = c.f.c.get(best);
      if (!cx) rest.push(c);
      else (cx.p > 0n ? pos : negs).push(c);
    }
    const next = new Map<string, Constraint>();
    const keep = (raw: Constraint): Cert | null => {
      const c = round(raw, ints)!; // never null: only ≠ can be dropped
      if (!c.f.c.size) return falseConstant(c) ? cert(c) : null;
      // Same inequality up to a positive factor: keep the strict one.
      const [, first] = c.f.c.entries().next().value as [string, Q];
      const n = scale(c.f, inv(abs(first)));
      const k = [...n.c].map(([x, v]) => `${x}:${qKey(v)}`).join(',') + `|${qKey(n.k)}`;
      const old = next.get(k);
      if (!old || (c.rel === 'lt' && old.rel === 'le')) next.set(k, c);
      return null;
    };
    for (const c of rest) keep(c);
    for (const a of pos) {
      for (const b of negs) {
        const ca = a.f.c.get(best)!;
        const cb = b.f.c.get(best)!;
        // (-cb)·a + ca·b: both weights positive, `best` cancels.
        const f = combine(a.f, neg(cb), b.f, ca);
        const rel: Rel = a.rel === 'lt' || b.rel === 'lt' ? 'lt' : 'le';
        const found = keep({ f, rel, from: union(a.from, b.from), rounded: a.rounded || b.rounded });
        if (found) return found;
      }
    }
    if (next.size > LIMIT) return null;
    ineqs = [...next.values()];
  }
  return null;
}

/** At most this many integer case splits (n ≠ c into n < c or n > c) per question. */
const SPLITS = 16;

/**
 * Like `contradiction`, with ≠ constraints too. A set where several
 * hyperplanes are removed is empty only if it was already empty, or lies
 * in one of the hyperplanes: then d = 0 is forced for some d ≠ 0.
 * For integers this is not enough (n ≠ 3, n ≠ 4, 3 ≤ n ≤ 4): an integer
 * d ≠ 0 is then split into d ≤ -1 or d ≥ 1.
 */
function contradictionWithNe(input: Constraint[], ints: Ints, budget = { splits: SPLITS }): Cert | null {
  const cs = roundAll(input, ints);
  const plain = cs.filter((c) => c.rel !== 'ne');
  const base = contradiction(plain, ints);
  if (base) return base;
  const nes = cs.filter((c) => c.rel === 'ne');
  for (const d of nes) {
    const below = contradiction([...plain, { ...d, rel: 'lt' }], ints);
    if (!below) continue;
    const above = contradiction([...plain, { ...d, f: scale(d.f, neg(ONE)), rel: 'lt' }], ints);
    if (above) return merge(below, above, cert(d));
  }
  for (const d of nes) {
    if (!d.f.c.size || ![...d.f.c.keys()].every((x) => ints.has(x)) || budget.splits <= 0) continue;
    budget.splits--;
    // d is an integer combination (rounded above): d ≠ 0 ⇔ d ≤ -1 or d ≥ 1.
    const others = cs.filter((c) => c !== d);
    const why = union(d.from, ...[...d.f.c.keys()].map((x) => ints.get(x)!));
    const low = contradictionWithNe([...others, { f: combine(d.f, ONE, constant(ONE), ONE), rel: 'le', from: why }], ints, budget);
    if (!low) continue;
    const high = contradictionWithNe([...others, { f: combine(d.f, neg(ONE), constant(ONE), ONE), rel: 'le', from: why }], ints, budget);
    if (high) return merge(low, high, { from: why, rounded: true });
  }
  return null;
}

// ------------------------------------------------------------------ deciding

export interface LinearDecision { value: boolean; by: string; facts: Fact[] }

const BY = 'linear arithmetic';
const BY_INTEGERS = 'linear arithmetic on integers';

/** Linear constraints of the facts, computed once per fact. */
const factConstraint = new WeakMap<Fact, { f: Form; rel: Rel } | null>();
function constraintOfFact(f: Fact): { f: Form; rel: Rel } | null {
  if (!factConstraint.has(f)) factConstraint.set(f, constraintOf(f.prop));
  return factConstraint.get(f)!;
}

/** The constraints that can matter: those linked to the goal's objects, directly or through other constraints. */
function relevant(kb: KB, goal: Form, except?: Fact): Constraint[] {
  const all: Constraint[] = [];
  for (const fact of kb.facts.values()) {
    if (fact === except) continue;
    const c = constraintOfFact(fact);
    if (c && c.f.c.size) all.push({ ...c, from: new Set([fact]) });
  }
  const objects = new Set(goal.c.keys());
  const chosen = new Set<Constraint>();
  for (let grew = true; grew; ) {
    grew = false;
    for (const c of all) {
      if (chosen.has(c) || ![...c.f.c.keys()].some((x) => objects.has(x))) continue;
      chosen.add(c);
      for (const x of c.f.c.keys()) objects.add(x);
      grew = true;
    }
  }
  return all.filter((c) => chosen.has(c));
}

/** The objects of the goal and facts that are proved integers. */
function integers(kb: KB, cs: { f: Form }[], except?: Fact): Ints {
  const ints: Ints = new Map();
  for (const c of cs) {
    for (const x of c.f.c.keys()) {
      if (ints.has(x)) continue;
      const t = atomTerms.get(x);
      const proof = t && integerProof(kb, t);
      if (proof && !(except && proof.has(except))) ints.set(x, proof);
    }
  }
  return ints;
}

/** Whether the facts imply `f ⋈ 0`, or null. */
function implies(facts: Constraint[], f: Form, rel: Rel, ints: Ints): Cert | null {
  const none = new Set<Fact>();
  if (rel === 'eq') {
    // f = 0: neither f < 0 nor f > 0 is possible.
    const a = contradictionWithNe([...facts, { f, rel: 'lt', from: none }], ints);
    const b = a && contradictionWithNe([...facts, { f: scale(f, neg(ONE)), rel: 'lt', from: none }], ints);
    return a && b ? merge(a, b) : null;
  }
  const n = negation(f, rel);
  return contradictionWithNe([...facts, { ...n, from: none }], ints);
}

/** Answers per state of the facts: the same goal is often asked many times during a proof search. */
const cache = new WeakMap<Map<string, Fact>, Map<string, LinearDecision | null>>();

/** Settles a linear relation from the known facts, or null. */
export function decideLinear(kb: KB, p: Term, except?: Fact): LinearDecision | null {
  const goal = constraintOf(p);
  if (!goal) return null;
  // The objects cancel out (x² + 1 > x²): a constant comparison, true or false by itself.
  if (!goal.f.c.size) {
    const holds = !falseConstant(goal);
    // Only when something cancelled: a plain number comparison is left to exact computation.
    return hasObject(p) ? { value: holds, by: BY, facts: [] } : null;
  }
  let perState = cache.get(kb.facts);
  if (!perState) cache.set(kb.facts, (perState = new Map()));
  const id = `${kb.facts.size}|${key(p)}|${except ? key(except.prop) : ''}`;
  if (perState.has(id)) return perState.get(id)!;

  const facts = relevant(kb, goal.f, except);
  const ints = integers(kb, [goal, ...facts], except);
  let result: LinearDecision | null = null;
  // With no fact, only integer rounding can decide (n ∈ ℤ: 2n ≠ 1).
  if (facts.length || ints.size) {
    const order = [...kb.facts.values()];
    const sorted = (s: Set<Fact>) => [...s].sort((a, b) => order.indexOf(a) - order.indexOf(b));
    const decided = (value: boolean, c: Cert): LinearDecision => ({ value, by: c.rounded ? BY_INTEGERS : BY, facts: sorted(c.from) });
    const yes = implies(facts, goal.f, goal.rel, ints);
    if (yes) result = decided(true, yes);
    else {
      const n = negation(goal.f, goal.rel);
      const no = implies(facts, n.f, n.rel, ints);
      if (no) result = decided(false, no);
    }
  }
  perState.set(id, result);
  return result;
}

/** Proof node for a linear decision: the facts it relied on are its premises. */
export function linearProof(prop: Term, d: LinearDecision): Proof {
  // The goal is literally a known fact (y ≠ 1 from y ≠ 1): show that fact's proof, without a redundant step.
  if (d.value && d.facts.length === 1 && key(d.facts[0].prop) === key(prop)) return d.facts[0].proof;
  return { prop, kind: 'decider', label: d.by, children: d.facts.map((f) => f.proof) };
}
