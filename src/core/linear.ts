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
import { key, op, type Term } from './terms';
import { proveMembership } from './closure';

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
  'finite', 'icc', 'ioo', 'ico', 'ioc', 'periodic', 'affset', 'Pow', 'FA', 'Fun', 'setminus', 'union', 'inter', 'tuple',
  'and', 'or', 'not', 'implies', 'in', 'eq', 'lt', 'le', 'gt', 'ge', 'subseteq', 'subsetneq',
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

export interface LinearDecision {
  value: boolean;
  by: string;
  facts: Fact[];
  /** A proof in several steps, when one step would hide the reasoning (an equality, an integer rounding). */
  explain?: () => Proof | null;
}

const BY = 'Linear arithmetic';
const BY_INTEGERS = 'Linear arithmetic, with integer rounding';

/** Normal form of a constraint, to compare two of them: first coefficient ±1 (1 for = and ≠). */
function normalKey(f: Form, rel: Rel): string {
  const [, first] = f.c.entries().next().value as [string, Q];
  const n = scale(f, inv(rel === 'eq' || rel === 'ne' ? first : abs(first)));
  return [...n.c].map(([x, v]) => `${x}:${qKey(v)}`).sort().join(',') + `|${qKey(n.k)}|${rel}`;
}

/**
 * How the goal follows from the facts, in words, when it is simple to say:
 *   - the same relation, rearranged   (x - 1 ≠ 0 from x ≠ 1)
 *   - a consequence of it             (x > 0 from x > 2)
 *   - the sum of the premises         (x < y + 1 from x < z and z ≤ y + 1)
 */
function describe(goal: { f: Form; rel: Rel }, facts: Fact[]): string {
  const cs = facts.map(constraintOfFact);
  if (!goal.f.c.size || cs.some((c) => !c || !c.f.c.size)) return BY;
  const known = cs as { f: Form; rel: Rel }[];
  if (known.length === 1 && normalKey(known[0].f, known[0].rel) === normalKey(goal.f, goal.rel)) {
    return `${BY}: the same relation, rearranged`;
  }
  // Linear arithmetic used this fact alone (and plain numbers): x > 2 gives x > 0, q < 0 gives q ≠ 0.
  if (known.length === 1) return `${BY}: a consequence of it`;
  // u ≤ v and u ≠ v give u < v.
  if (goal.rel === 'lt' && known.length === 2) {
    const target = normalKey(goal.f, 'le');
    const rels = known.map((c) => (normalKey(c.f, c.rel === 'ne' ? 'le' : c.rel) === target || normalKey(scale(c.f, q(-1n)), 'le') === target) ? c.rel : '').sort().join(',');
    if (rels === 'le,ne') return `${BY}: ≤ and ≠ give <`;
  }
  if ((goal.rel !== 'lt' && goal.rel !== 'le') || known.some((c) => c.rel === 'ne')) return BY;
  // Sum S of the premises (each S_i ⋈ 0). The goal g ⋈ 0 follows if g = λ·S + δ with λ > 0
  // (any λ ≠ 0 when all premises are equalities) and a constant δ of the right sign.
  let sum = constant(q(0n));
  for (const c of known) sum = combine(sum, ONE, c.f, ONE);
  if (sum.c.size !== goal.f.c.size) return BY;
  const [x, gx] = goal.f.c.entries().next().value as [string, Q];
  const sx = sum.c.get(x);
  if (!sx) return BY;
  const lambda = mul(gx, inv(sx));
  for (const [y, gy] of goal.f.c) {
    const sy = sum.c.get(y);
    if (!sy || qKey(mul(lambda, sy)) !== qKey(gy)) return BY;
  }
  const onlyEqualities = known.every((c) => c.rel === 'eq');
  if (!onlyEqualities && lambda.p < 0n) return BY;
  const delta = add(goal.f.k, neg(mul(lambda, sum.k)));
  const strict = !onlyEqualities && known.some((c) => c.rel === 'lt');
  // λ·S is < 0 (strict), ≤ 0, or = 0 (equalities): g = λ·S + δ.
  const ok = onlyEqualities
    ? (goal.rel === 'lt' ? delta.p < 0n : delta.p <= 0n)
    : (goal.rel === 'lt' && !strict ? delta.p < 0n : delta.p <= 0n);
  if (!ok) return BY;
  if (known.length === 1) return `${BY}: a consequence of it`;
  // The sum, then scaled to the goal's coefficients: 2x + y ≤ 3 and y ≥ 1 give 2x ≤ 2, so x ≤ 1.
  const factor = abs(lambda);
  const scaled = factor.p === 1n && factor.q === 1n ? '' : factor.p === 1n ? `, divided by ${factor.q}` : `, multiplied by ${factor.p}${factor.q === 1n ? '' : `/${factor.q}`}`;
  return `${BY}: the sum of the premises${scaled}`;
}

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

/** The non-linear sub-terms a relation treats as objects of their own: |x - 1|, x², √x… */
export function opaqueTerms(p: Term): Term[] {
  const goal = constraintOf(p);
  if (!goal) return [];
  return [...goal.f.c.keys()].map((k) => atomTerms.get(k)!).filter((t) => t && t.t === 'op');
}

/** Answers per state of the facts: the same goal is often asked many times during a proof search. */
const cache = new WeakMap<Map<string, Fact>, Map<string, LinearDecision | null>>();

/** Settles a linear relation from the known facts, or null. */
/**
 * Settles a linear relation from the known facts, or null.
 * `realsOnly`: without integer rounding (used to explain a rounding step).
 */
export function decideLinear(kb: KB, p: Term, except?: Fact, realsOnly = false): LinearDecision | null {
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
  const id = `${kb.facts.size}|${key(p)}|${except ? key(except.prop) : ''}|${realsOnly}`;
  if (perState.has(id)) return perState.get(id)!;

  // The goal is a known fact as such: nothing to compute.
  const known = kb.facts.get(key(p));
  if (known && known !== except) {
    const r: LinearDecision = { value: true, by: BY, facts: [known] };
    perState.set(id, r);
    return r;
  }
  const facts = relevant(kb, goal.f, except);
  const ints = integers(kb, [goal, ...facts], except);
  let result: LinearDecision | null = null;
  // With no fact, only integer rounding can decide (n ∈ ℤ: 2n ≠ 1).
  if (facts.length || ints.size) {
    const order = [...kb.facts.values()];
    const sorted = (s: Set<Fact>) => [...s].sort((a, b) => order.indexOf(a) - order.indexOf(b));
    const decided = (value: boolean, c: Cert, g: { f: Form; rel: Rel }): LinearDecision =>
      ({ value, by: c.rounded ? BY_INTEGERS : describe(g, sorted(c.from)), facts: sorted(c.from) });
    // Integer rounding only when the reals are not enough: the proof then does not cite n ∈ ℤ for nothing.
    const attempt = (g: { f: Form; rel: Rel }): Cert | null =>
      implies(facts, g.f, g.rel, new Map()) ?? (ints.size && !realsOnly ? implies(facts, g.f, g.rel, ints) : null);
    const yes = attempt(goal);
    if (yes) result = decided(true, yes, goal);
    else {
      const n = negation(goal.f, goal.rel);
      const no = attempt(n);
      if (no) result = decided(false, no, n);
    }
  }
  if (result) {
    const r = result;
    // What is proved: p itself, or its negation for a False answer.
    const proved = r.value ? p : negationTerm(p);
    if (proved) r.explain = () => explainInSteps(kb, proved, r, except);
  }
  perState.set(id, result);
  return result;
}

/** ¬p as a relation: ¬(a < b) is b ≤ a, ¬(a = b) is a ≠ b. */
function negationTerm(p: Term): Term | null {
  if (p.t !== 'op') return null;
  const [a, b] = p.args;
  switch (p.op) {
    case 'lt': return op('le', b, a);
    case 'le': return op('lt', b, a);
    case 'gt': return op('le', a, b);
    case 'ge': return op('lt', a, b);
    case 'eq': return op('not', op('eq', a, b));
    case 'not': return a.t === 'op' && a.op === 'eq' ? a : null;
  }
  return null;
}

/**
 * A linear decision written in several steps, as one would by hand:
 *  - an equality from two inequalities: d = g from d ≤ g and g ≤ d (antisymmetry);
 *  - an integer rounding as its own step: p ≥ 4 from p > 3 and p ∈ ℤ.
 * Null when one step says it all (the caller then shows the facts used).
 */
function explainInSteps(kb: KB, p: Term, d: LinearDecision, except?: Fact): Proof | null {
  if (p.t !== 'op') return null;
  // A chain g ≤ c ≤ d: transitivity, with the premises in the order of the chain.
  if (d.by !== BY_INTEGERS) {
    const chain = transitivity(p, d.facts);
    if (chain) return chain;
  }
  const generic = d.by === BY || d.by === BY_INTEGERS;
  // An equality from two inequalities, unless it is just a computation on equalities.
  if (p.op === 'eq' && generic && d.facts.some((f) => constraintOfFact(f)?.rel !== 'eq')) {
    const [l, r] = p.args;
    const halves = [op('le', l, r), op('le', r, l)];
    const proofs: Proof[] = [];
    for (const h of halves) {
      const dh = decideLinear(kb, h, except);
      if (!dh || !dh.value) return null;
      proofs.push(linearProof(h, dh));
    }
    return { prop: p, kind: 'decider', label: 'Antisymmetry of ≤: a ≤ b ∧ b ≤ a ⇒ a = b', children: proofs };
  }
  if (d.by === BY_INTEGERS) return roundingStep(kb, p, except);
  return null;
}

/**
 * The goal a ⋈ z as a chain a ⋈ b ⋈ … ⋈ z of the facts, each used once:
 * g ≤ c and c ≤ d give g ≤ d. A comparison of plain numbers may close either
 * end: x > 2 gives x > 0 through 2 > 0. Null if the facts do not form a chain.
 */
function transitivity(p: Term, facts: Fact[]): Proof | null {
  const goal = canonicalOf(p);
  if (goal.t !== 'op' || !['lt', 'le', 'eq'].includes(goal.op) || !facts.length) return null;
  const links = facts.map((f) => ({ f, rel: canonicalOf(f.prop) }));
  if (links.some(({ rel }) => rel.t !== 'op' || !['lt', 'le', 'eq'].includes(rel.op))) return null;
  // Equalities only for an equality goal, and an equality goal from equalities only.
  if ((goal.op === 'eq') !== links.every(({ rel }) => (rel as { op: string }).op === 'eq')) return null;
  const [start, end] = goal.args;
  const value = (t: Term): number | null => (t.t === 'num' ? Number(t.p) / Number(t.q) : null);
  const ordered: Proof[] = [];
  const used = new Set<number>();
  let strict = false;
  let at = start;
  /** A numeric step from `from` to `to`: 0 < 2, 1 ≤ 3… */
  const numeric = (from: Term, to: Term): boolean => {
    const a = value(from);
    const b = value(to);
    if (a === null || b === null || a > b || (a === b && key(from) !== key(to))) return false;
    if (a === b) return true;
    // Written like the goal: x > 0 is read from the right, so 2 > 0 rather than 0 < 2.
    const rel = goal.args[0].t === 'num' ? op('gt', to, from) : op('lt', from, to);
    ordered.push({ prop: rel, kind: 'decider', label: 'Exact computation', children: [] });
    strict = true;
    return goal.op !== 'eq';
  };
  for (let guard = 0; key(at) !== key(end) && guard <= links.length + 1; guard++) {
    // The next link starting where we are (an equality can be read both ways).
    let found = -1;
    let next: Term = at;
    links.forEach(({ rel }, i) => {
      if (found >= 0 || used.has(i)) return;
      const r = rel as Extract<Term, { t: 'op' }>;
      if (key(r.args[0]) === key(at)) [found, next] = [i, r.args[1]];
      else if (r.op === 'eq' && key(r.args[1]) === key(at)) [found, next] = [i, r.args[0]];
    });
    if (found < 0) {
      // A numeric link, at the start (0 < 2 ≤ x) or towards the end (x ≤ 2 < 3).
      const firstNumeric = links.find(({ rel }, i) => !used.has(i) && value((rel as { args: Term[] }).args[0]) !== null);
      if (!ordered.length && firstNumeric && numeric(at, (firstNumeric.rel as { args: Term[] }).args[0])) {
        at = (firstNumeric.rel as { args: Term[] }).args[0];
        continue;
      }
      if (used.size === links.length && numeric(at, end)) {
        at = end;
        break;
      }
      return null;
    }
    used.add(found);
    if ((links[found].rel as { op: string }).op === 'lt') strict = true;
    ordered.push(links[found].f.proof);
    at = next;
  }
  if (key(at) !== key(end) || used.size !== links.length || ordered.length < 2) return null;
  if (goal.op === 'lt' && !strict) return null;
  // Read from the right (x > 2 > 0) when the goal is: then the links come in that order.
  if (goal.args[0].t === 'num') ordered.reverse();
  const kinds = new Set(links.map(({ rel }) => (rel as { op: string }).op));
  if (strict) kinds.add('lt'); // a numeric link is strict
  const statement = goal.op === 'eq'
    ? 'Transitivity of =: a = b ∧ b = c ⇒ a = c'
    : !kinds.has('lt')
      ? 'Transitivity of ≤: a ≤ b ∧ b ≤ c ⇒ a ≤ c'
      : kinds.size === 1
        ? 'Transitivity of <: a < b ∧ b < c ⇒ a < c'
        : 'Transitivity of order: a < b ∧ b ≤ c ⇒ a < c';
  if (goal.op !== 'le' || !strict) return { prop: p, kind: 'decider', label: statement, children: ordered };
  // A strict chain for a ≤ goal: first a < c, then a ≤ c.
  const strictGoal = goal.args[0].t === 'num' ? op('gt', end, start) : op('lt', start, end);
  const chain: Proof = { prop: strictGoal, kind: 'decider', label: statement, children: ordered };
  return { prop: p, kind: 'decider', label: 'Strict implies weak: a < b ⇒ a ≤ b', children: [chain] };
}

/**
 * p ≥ 4 for an integer p, from p > 3: "Integer rounding: n ∈ ℤ ∧ n > 3 ⇒ n ≥ 4".
 * The weaker, strict relation must follow from the facts without rounding.
 */
function roundingStep(kb: KB, p: Term, except?: Fact): Proof | null {
  const c = constraintOf(p);
  if (!c || (c.rel !== 'lt' && c.rel !== 'le') || !c.f.c.size) return null;
  // Σ aᵢ·xᵢ + k ⋈ 0 with coprime integer aᵢ, the first one positive.
  let den = 1n;
  for (const v of c.f.c.values()) den = lcm(den, v.q);
  let g = 0n;
  for (const v of c.f.c.values()) g = gcd(g, v.p * (den / v.q));
  const [, first] = c.f.c.entries().next().value as [string, Q];
  const upper = first.p > 0n; // F ≤ K when the first coefficient is positive, F ≥ K otherwise
  const f = scale(c.f, q(upper ? den : -den, g));
  // F ⋈ -k, as an integer bound K.
  const bound = neg(f.k);
  const K = c.rel === 'lt'
    ? (upper ? ceilQ(bound) - 1n : floorQ(bound) + 1n)
    : (upper ? floorQ(bound) : ceilQ(bound));
  const F = formTerm(f);
  if (!F) return null;
  const int = proveMembership(kb, op('in', F, { t: 'set', name: 'Z' })) ?? kb.facts.get(key(op('in', F, { t: 'set', name: 'Z' })))?.proof;
  if (!int) return null;
  const n = (x: bigint): Term => ({ t: 'num', p: x, q: 1n });
  // The strict relation one unit away: F < K + 1 gives F ≤ K, F > K - 1 gives F ≥ K.
  const relaxed = upper ? op('lt', F, n(K + 1n)) : op('gt', F, n(K - 1n));
  const dr = decideLinear(kb, relaxed, except, true);
  if (!dr || !dr.value) return null;
  const rule = upper
    ? `Integer rounding: n ∈ ℤ ∧ n < ${K + 1n} ⇒ n ≤ ${K}`
    : `Integer rounding: n ∈ ℤ ∧ n > ${K - 1n} ⇒ n ≥ ${K}`;
  const shown = upper ? op('le', F, n(K)) : op('ge', F, n(K));
  const step: Proof = { prop: shown, kind: 'decider', label: rule, children: [int, linearProof(relaxed, dr)] };
  if (key(canonicalOf(shown)) === key(canonicalOf(p))) return { ...step, prop: p };
  // The question is a multiple of the rounded relation (2·n ≥ 6 from n ≥ 3): one more step.
  return { prop: p, kind: 'decider', label: `${BY}: a consequence of it`, children: [step] };
}

/** The same relation in a canonical form, to compare two writings (p ≥ 4 and 4 ≤ p). */
function canonicalOf(t: Term): Term {
  if (t.t === 'op' && t.op === 'gt') return op('lt', t.args[1], t.args[0]);
  if (t.t === 'op' && t.op === 'ge') return op('le', t.args[1], t.args[0]);
  return t;
}

/** Σ aᵢ·xᵢ as a term (the constant is left out): 2·n + m. */
function formTerm(f: Form): Term | null {
  let t: Term | null = null;
  for (const [x, cx] of f.c) {
    const a = atomTerms.get(x);
    if (!a) return null;
    const one = cx.p === 1n && cx.q === 1n;
    const minusOne = cx.p === -1n && cx.q === 1n;
    const coef: Term = { t: 'num', p: cx.p < 0n ? -cx.p : cx.p, q: cx.q };
    const part: Term = one || minusOne ? a : op('mul', coef, a);
    if (!t) t = cx.p < 0n ? op('neg', part) : part;
    else t = op(cx.p < 0n ? 'sub' : 'add', t, part);
  }
  return t;
}

/** Proof node for a linear decision: the facts it relied on are its premises. */
export function linearProof(prop: Term, d: LinearDecision): Proof {
  // The goal is literally a known fact (y ≠ 1 from y ≠ 1): show that fact's proof, without a redundant step.
  if (d.value && d.facts.length === 1 && key(canonicalOf(d.facts[0].prop)) === key(canonicalOf(prop))) return d.facts[0].proof;
  const steps = d.explain?.();
  if (steps) return { ...steps, prop: d.value ? prop : steps.prop };
  return { prop, kind: 'decider', label: d.by, children: d.facts.map((f) => f.proof) };
}

// ------------------------------------------------------------------ projection on one object

/** A bound of an object: x ⋈ v, and the facts it comes from. */
export interface Bound { value: Term; strict: boolean; from: Fact[] }

/** What the linear facts say about one object once the others are eliminated. */
export interface Projection {
  lower: Bound | null;
  upper: Bound | null;
  /** x = v, when the facts force it. */
  equal: Bound | null;
  /** x ≠ v, from facts on x alone. */
  different: Bound[];
  /** Other objects were eliminated (x < y, y < 3 gives x < 3). */
  others: Term[];
  /** A ≠ involving another object was left out: the bounds are then only necessary. */
  partial: boolean;
}

const toTerm = (a: Q): Term => ({ t: 'num', p: a.p, q: a.q });

/**
 * The bounds of x from the linear facts: the other objects are eliminated
 * (equalities by substitution, inequalities by Fourier-Motzkin), which is the
 * exact projection for real objects. Null if no linear fact mentions x.
 */
export function projectOn(kb: KB, x: Term): Projection | null {
  const goal = linearize(x);
  if (!goal || goal.c.size !== 1) return null;
  const [xKey] = goal.c.keys();
  const facts = relevant(kb, goal);
  if (!facts.length) return null;
  const others = new Set<string>();
  for (const c of facts) for (const k of c.f.c.keys()) if (k !== xKey) others.add(k);
  let partial = facts.some((c) => c.rel === 'ne' && c.f.c.size > 1);
  let cs: Constraint[] = facts.filter((c) => c.rel !== 'ne' || c.f.c.size === 1);
  // 1. Equalities: another object is replaced; an equality on x alone is kept.
  for (;;) {
    const i = cs.findIndex((c) => c.rel === 'eq' && [...c.f.c.keys()].some((k) => k !== xKey));
    if (i < 0) break;
    const e = cs[i];
    const [y, cy] = [...e.f.c.entries()].find(([k]) => k !== xKey)!;
    cs = cs.filter((_, j) => j !== i).map((c) => {
      const cc = c.f.c.get(y);
      if (!cc) return c;
      return { f: combine(c.f, ONE, e.f, neg(mul(cc, inv(cy)))), rel: c.rel, from: union(c.from, e.from) };
    });
  }
  // 2. Fourier-Motzkin on every object but x.
  for (;;) {
    const y = [...new Set(cs.flatMap((c) => [...c.f.c.keys()]))].find((k) => k !== xKey);
    if (!y) break;
    const ne = cs.filter((c) => c.rel === 'ne' && c.f.c.has(y));
    if (ne.length) partial = true;
    const eq = cs.filter((c) => c.rel === 'eq' && c.f.c.has(y));
    const pos = cs.filter((c) => (c.rel === 'lt' || c.rel === 'le') && (c.f.c.get(y)?.p ?? 0n) > 0n);
    const negs = cs.filter((c) => (c.rel === 'lt' || c.rel === 'le') && (c.f.c.get(y)?.p ?? 0n) < 0n);
    const rest = cs.filter((c) => !c.f.c.has(y));
    if (eq.length) return null; // not expected after step 1
    const next = [...rest];
    for (const a of pos) {
      for (const b of negs) {
        const ca = a.f.c.get(y)!;
        const cb = b.f.c.get(y)!;
        next.push({ f: combine(a.f, neg(cb), b.f, ca), rel: a.rel === 'lt' || b.rel === 'lt' ? 'lt' : 'le', from: union(a.from, b.from) });
      }
    }
    if (next.length > LIMIT) return null;
    cs = next;
  }
  // 3. The constraints left are a·x + k ⋈ 0: the tightest bound each way.
  const order = [...kb.facts.values()];
  const sorted = (s: Set<Fact>) => [...s].sort((a, b) => order.indexOf(a) - order.indexOf(b));
  let lower: { v: Q; strict: boolean; from: Set<Fact> } | null = null;
  let upper: { v: Q; strict: boolean; from: Set<Fact> } | null = null;
  let equal: { v: Q; from: Set<Fact> } | null = null;
  const different: Bound[] = [];
  const cmpQ = (a: Q, b: Q) => { const d = a.p * b.q - b.p * a.q; return d < 0n ? -1 : d > 0n ? 1 : 0; };
  for (const c of cs) {
    const a = c.f.c.get(xKey);
    if (!a) continue;
    const v = neg(mul(c.f.k, inv(a))); // a·x + k ⋈ 0 at x = v
    if (c.rel === 'eq') { equal = { v, from: c.from }; continue; }
    if (c.rel === 'ne') { different.push({ value: toTerm(v), strict: false, from: sorted(c.from) }); continue; }
    const strict = c.rel === 'lt';
    if (a.p > 0n) {
      // x < v (or ≤): an upper bound, the smaller the tighter, strict before large at the same value.
      if (!upper || cmpQ(v, upper.v) < 0 || (cmpQ(v, upper.v) === 0 && strict && !upper.strict)) upper = { v, strict, from: c.from };
    } else if (!lower || cmpQ(v, lower.v) > 0 || (cmpQ(v, lower.v) === 0 && strict && !lower.strict)) {
      lower = { v, strict, from: c.from };
    }
  }
  const bound = (b: { v: Q; strict?: boolean; from: Set<Fact> } | null): Bound | null =>
    b && { value: toTerm(b.v), strict: !!b.strict, from: sorted(b.from) };
  return {
    lower: bound(lower),
    upper: bound(upper),
    equal: bound(equal),
    different,
    others: [...others].map((k) => atomTerms.get(k)!).filter((t) => t),
    partial,
  };
}

/** Whether a relation is linear in plain objects (2x + y < 3, not x·y < 3 or x² < 4). */
export function isLinearInObjects(p: Term): boolean {
  const c = constraintOf(p);
  return !!c && [...c.f.c.keys()].every((k) => atomTerms.get(k)?.t === 'sym');
}
