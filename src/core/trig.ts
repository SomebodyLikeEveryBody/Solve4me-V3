/*
 * Trigonometric equations and inequalities, solved exactly.
 *
 *   f(u) ⋈ c         f = sin, cos or tan, u = a·x + b, c a real constant
 *   P(f(u)) = 0      a polynomial in t = f(u) (2·sin(x)² - sin(x) - 1 = 0)
 *   f(u) = f(v)      f = sin or cos, u and v affine in x
 *
 * With α = arcsin(c) (arccos, arctan), exact for the known values (π/6…):
 *   sin(u) = c ⇔ u ∈ (2πℤ + α) ∪ (2πℤ + π - α)
 *   cos(u) = c ⇔ u ∈ (2πℤ + α) ∪ (2πℤ - α)
 *   tan(u) = c ⇔ u ∈ πℤ + α
 * An inequality gives an interval on one period, repeated: sin(u) > c ⇔
 * u ∈ ]α, π - α[ + 2πℤ. Then u = a·x + b is solved for x, and when x is known
 * to lie in a bounded interval, the solutions there are listed.
 */
import { evaluate, exactRoots, isRealValue, polynomialIn } from '../cas/giac';
import { parseStatement } from '../syntax/parse';
import type { KB, Proof } from './kb';
import { enclose } from './intervals';
import { projectOn } from './linear';
import { compare, intervalsOf, isInfinite, periodic, periodicWithin, plus, times, unionOf, type Interval } from './periodic';
import { fold, key, op, show, symbolsOf, type Term } from './terms';

type Fn = 'sin' | 'cos' | 'tan';
type Rel = 'eq' | 'neq' | 'lt' | 'le' | 'gt' | 'ge';

export interface TrigSolutions { set: Term; proof: Proof }

const num = (p: bigint, q = 1n): Term => ({ t: 'num', p, q });
const R: Term = { t: 'set', name: 'R' };
const Z: Term = { t: 'set', name: 'Z' };
const PI: Term = op('pi');
const EMPTY = op('finite');
const REL_TEXT: Record<Rel, string> = { eq: '=', neq: '≠', lt: '<', le: '≤', gt: '>', ge: '≥' };
const FLIP: Record<Rel, Rel> = { eq: 'eq', neq: 'neq', lt: 'gt', le: 'ge', gt: 'lt', ge: 'le' };

const note = (text: string, label: string, children: Proof[] = []): Proof =>
  ({ prop: num(0n), text, kind: 'decider', label, children });

/** Giac's simplest form of a closed expression (π/6 for arcsin(1/2)). */
async function simplified(t: Term): Promise<Term> {
  if (t.t === 'num') return t;
  try {
    const st = parseStatement(await evaluate(fold(t)));
    return st.kind === 'eval' ? st.expr : t;
  } catch {
    return t;
  }
}

const hasX = (t: Term, x: string) => symbolsOf(t).has(x);

/** The trigonometric sub-terms that contain x: sin(2·x), cos(x)… */
function trigAtoms(t: Term, x: string, out: Term[] = []): Term[] {
  if (t.t !== 'op') return out;
  if (['fn:sin', 'fn:cos', 'fn:tan'].includes(t.op) && hasX(t, x)) {
    if (!out.some((u) => key(u) === key(t))) out.push(t);
    return out;
  }
  t.args.forEach((a) => trigAtoms(a, x, out));
  return out;
}

function replaceAtom(t: Term, atom: Term, by: Term): Term {
  if (key(t) === key(atom)) return by;
  return t.t === 'op' ? { ...t, args: t.args.map((a) => replaceAtom(a, atom, by)) } : t;
}

/** u = a·x + b with a ≠ 0 and closed a, b; null otherwise. */
async function affineIn(u: Term, x: string): Promise<[Term, Term] | null> {
  const p = await polynomialIn(u, x).catch(() => null);
  if (!p || p.degree !== 1) return null;
  const [a, b] = p.coefficients;
  if (symbolsOf(a).size || symbolsOf(b).size) return null;
  return [a, b];
}

/** Sign of a closed real number, from enclosures. */
function signOf(t: Term): -1 | 0 | 1 | null {
  return compare(t, num(0n));
}

/** The bounds of x known from the hypotheses: an interval (possibly unbounded), or null. */
export function boundsOf(kb: KB, x: string): Interval | null {
  let lo: Term = op('neg', op('inf'));
  let hi: Term = op('inf');
  let loClosed = false;
  let hiClosed = false;
  const tighten = (l: Term, lc: boolean, h: Term, hc: boolean) => {
    const a = compare(l, lo);
    if (a === 1 || (a === 0 && !lc)) [lo, loClosed] = [l, lc];
    const b = compare(h, hi);
    if (b === -1 || (b === 0 && !hc)) [hi, hiClosed] = [h, hc];
  };
  for (const f of kb.facts.values()) {
    const p = f.prop;
    if (p.t !== 'op' || p.op !== 'in' || key(p.args[0]) !== x) continue;
    for (const i of intervalsOf(p.args[1]) ?? []) {
      if ((intervalsOf(p.args[1]) ?? []).length !== 1) continue;
      tighten(i.lo, i.op === 'icc' || i.op === 'ico', i.hi, i.op === 'icc' || i.op === 'ioc');
    }
  }
  const proj = projectOn(kb, { t: 'sym', name: x });
  if (proj?.lower) tighten(proj.lower.value, !proj.lower.strict, op('inf'), false);
  if (proj?.upper) tighten(op('neg', op('inf')), false, proj.upper.value, !proj.upper.strict);
  if (isInfinite(lo) && isInfinite(hi)) return null;
  const o = loClosed ? (hiClosed ? 'icc' : 'ico') : hiClosed ? 'ioc' : 'ioo';
  return { op: o, lo, hi };
}

/** The points of p·ℤ + θ in a bounded interval, in increasing order; null if an end cannot be compared. */
function latticeWithin(p: Term, theta: Term, J: Interval): Term[] | null {
  const r = enclose(op('div', op('sub', J.lo, theta), p));
  const s = enclose(op('div', op('sub', J.hi, theta), p));
  if (!r || !s) return null;
  const floor = (v: { p: bigint; q: bigint }) => (v.p >= 0n ? v.p / v.q : -((-v.p + v.q - 1n) / v.q));
  const out: Term[] = [];
  const first = floor(r.lo) - 1n;
  const last = floor(s.hi) + 1n;
  if (last - first > 400n) return null;
  for (let k = first; k <= last; k++) {
    const point = plus(theta, times(num(k), p));
    const a = compare(point, J.lo);
    const b = compare(point, J.hi);
    if (a === null || b === null) return null;
    const after = a > 0 || (a === 0 && (J.op === 'icc' || J.op === 'ico'));
    const before = b < 0 || (b === 0 && (J.op === 'icc' || J.op === 'ioc'));
    if (after && before) out.push(point);
  }
  return out;
}

// ------------------------------------------------------------------ f(u) = c

/** α = arcsin(c), arccos(c) or arctan(c), simplified (π/6), and whether it is a known value. */
async function angleOf(f: Fn, c: Term): Promise<{ alpha: Term; known: boolean }> {
  const alpha = await simplified(op(`fn:arc${f}`, c));
  const hasArc = (u: Term): boolean => u.t === 'op' && (u.op.startsWith('fn:arc') || u.args.some(hasArc));
  const known = !hasArc(alpha);
  return { alpha, known };
}

/** Lattices p·ℤ + θ, merged: θ and θ + p/2 give (p/2)·ℤ + θ, θ and θ + p are one. */
function merge(lattices: [Term, Term][]): [Term, Term][] {
  const out: [Term, Term][] = [];
  for (const [p, theta] of lattices) {
    let done = false;
    for (let i = 0; i < out.length && !done; i++) {
      const [q, eta] = out[i];
      if (compare(p, q) !== 0) continue;
      const relation = shiftRatio(theta, eta, p);
      if (relation === 'same') done = true;
      else if (relation === 'half') {
        // The step halved; the offset taken in [0, step[ (π/2 rather than -π/2).
        const step = times(num(1n, 2n), p);
        let first = compare(theta, eta) === -1 ? theta : eta;
        while (compare(first, num(0n)) === -1) first = plus(first, step);
        while (compare(first, step) !== -1 && compare(first, step) !== null) first = plus(first, times(num(-1n), step));
        out[i] = [step, first];
        done = true;
      }
    }
    if (!done) out.push([p, theta]);
  }
  return out;
}

/**
 * Whether (θ - η)/p is an integer ('same' lattice) or a half-integer ('half'),
 * computed exactly for rational multiples of π; null otherwise.
 */
function shiftRatio(theta: Term, eta: Term, p: Term): 'same' | 'half' | null {
  const d = stripPi(plus(theta, times(num(-1n), eta)));
  const s = stripPi(p);
  if (!d || !s) return null;
  const ratio = fold(op('div', d, s));
  if (ratio.t !== 'num') return null;
  if (ratio.q === 1n) return 'same';
  if (ratio.q === 2n) return 'half';
  return null;
}

/** s for t = s·π (s rational, 0 included), on the shapes plus and times produce; null otherwise. */
function stripPi(t: Term): Term | null {
  if (t.t === 'num') return t.p === 0n ? t : null;
  if (t.t !== 'op') return null;
  if (t.op === 'pi') return num(1n);
  if (t.op === 'neg') { const a = stripPi(t.args[0]); return a && fold(op('neg', a)); }
  if (t.op === 'mul' && t.args[0].t === 'num') { const a = stripPi(t.args[1]); return a && fold(op('mul', t.args[0], a)); }
  if (t.op === 'div' && t.args[1].t === 'num') { const a = stripPi(t.args[0]); return a && fold(op('div', a, t.args[1])); }
  return null;
}

/** u with f(u) = c: lattices over u (step, offset), with the steps of the proof. */
async function equationIn(f: Fn, c: Term, u: Term): Promise<{ lattices: [Term, Term][]; steps: Proof[] }> {
  const fu = op(`fn:${f}`, u);
  if (f !== 'tan') {
    const above = compare(c, num(1n));
    const below = compare(c, num(-1n));
    if (above === 1 || below === -1) {
      return { lattices: [], steps: [note(`${show(fu)} = ${show(c)} has no solution`, `Bounds of ${f}: -1 ≤ ${f}(u) ≤ 1`)] };
    }
  }
  const { alpha, known } = await angleOf(f, c);
  const fa = op(`fn:${f}`, alpha);
  const steps: Proof[] = [];
  if (known) steps.push(note(`${show(fu)} = ${show(c)} ⇔ ${show(fu)} = ${show(fa)}`, `Known value: ${show(fa)} = ${show(c)}`));
  else steps.push(note(`${show(fu)} = ${show(c)} ⇔ ${show(fu)} = ${show(fa)}`, `${show(alpha)} is the number of ${f === 'tan' ? ']-π/2, π/2[' : f === 'sin' ? '[-π/2, π/2]' : '[0, π]'} whose ${f === 'sin' ? 'sine' : f === 'cos' ? 'cosine' : 'tangent'} is ${show(c)}`));
  const twoPi = times(num(2n), PI);
  const raw: [Term, Term][] = f === 'sin' ? [[twoPi, alpha], [twoPi, plus(PI, times(num(-1n), alpha))]]
    : f === 'cos' ? [[twoPi, alpha], [twoPi, times(num(-1n), alpha)]]
    : [[PI, alpha]];
  const lattices = merge(raw);
  const RULE: Record<Fn, string> = {
    sin: 'Equal sines: sin a = sin b ⇔ a ∈ 2πℤ + b ∨ a ∈ 2πℤ + π - b',
    cos: 'Equal cosines: cos a = cos b ⇔ a ∈ 2πℤ + b ∨ a ∈ 2πℤ - b',
    tan: 'Equal tangents: tan a = tan b ⇔ a ∈ πℤ + b',
  };
  steps.push(note(`${show(fu)} = ${show(fa)} ⇔ ${show(u)} ∈ ${show(latticeSet(lattices))}`, RULE[f]));
  return { lattices, steps };
}

function latticeSet(lattices: [Term, Term][]): Term {
  return lattices.length ? unionOf(lattices.map(([p, t]) => op('affset', Z, p, t))) : EMPTY;
}

// ------------------------------------------------------------------ f(u) ⋈ c

/** The set of u with f(u) ⋈ c (an inequality): ∅, ℝ, ℝ minus a lattice, a lattice, or I + pℤ. */
async function inequalityIn(f: Fn, rel: 'lt' | 'le' | 'gt' | 'ge', c: Term, u: Term): Promise<{ set: Term; steps: Proof[] }> {
  const fu = op(`fn:${f}`, u);
  const twoPi = times(num(2n), PI);
  const lattice = (p: Term, t: Term) => op('affset', Z, p, t);
  const half = times(num(1n, 2n), PI);
  const statement = `${show(fu)} ${REL_TEXT[rel]} ${show(c)}`;
  if (f !== 'tan') {
    // At or beyond the bounds -1 and 1.
    const top = compare(c, num(1n));
    const bottom = compare(c, num(-1n));
    if (top === null || bottom === null) throw new Error('trig: cannot compare the constant with ±1');
    const extreme = (value: 1 | -1): Term => (f === 'sin' ? lattice(twoPi, times(num(BigInt(value)), half)) : lattice(twoPi, value === 1 ? num(0n) : PI));
    const label = `Bounds of ${f}: -1 ≤ ${f}(u) ≤ 1`;
    let set: Term | null = null;
    if (top >= 0) {
      if (rel === 'gt') set = EMPTY;
      else if (rel === 'ge') set = top > 0 ? EMPTY : extreme(1);
      else if (rel === 'lt') set = top > 0 ? R : op('setminus', R, extreme(1));
      else set = R;
    } else if (bottom <= 0) {
      if (rel === 'lt') set = EMPTY;
      else if (rel === 'le') set = bottom < 0 ? EMPTY : extreme(-1);
      else if (rel === 'gt') set = bottom < 0 ? R : op('setminus', R, extreme(-1));
      else set = R;
    }
    if (set) return { set, steps: [note(`${statement} ⇔ ${show(u)} ∈ ${show(set)}`, label)] };
  }
  const { alpha, known } = await angleOf(f, c);
  const fa = op(`fn:${f}`, alpha);
  const steps: Proof[] = [];
  if (known) steps.push(note(`${statement} ⇔ ${show(fu)} ${REL_TEXT[rel]} ${show(fa)}`, `Known value: ${show(fa)} = ${show(c)}`));
  const minus = (a: Term) => times(num(-1n), a);
  let I: Term;
  let step: Term;
  let rule: string;
  const iv = (o: string, lo: Term, hi: Term) => op(o, lo, hi);
  if (f === 'sin') {
    step = twoPi;
    const other = plus(PI, minus(alpha));
    I = rel === 'gt' ? iv('ioo', alpha, other) : rel === 'ge' ? iv('icc', alpha, other)
      : rel === 'lt' ? iv('ioo', other, plus(twoPi, alpha)) : iv('icc', other, plus(twoPi, alpha));
    rule = `Variations of sin on a period, with α = ${show(alpha)}: sin(u) > sin(α) ⇔ u ∈ ]α, π - α[ + 2πℤ`;
  } else if (f === 'cos') {
    step = twoPi;
    I = rel === 'gt' ? iv('ioo', minus(alpha), alpha) : rel === 'ge' ? iv('icc', minus(alpha), alpha)
      : rel === 'lt' ? iv('ioo', alpha, plus(twoPi, minus(alpha))) : iv('icc', alpha, plus(twoPi, minus(alpha)));
    rule = `Variations of cos on a period, with α = ${show(alpha)}: cos(u) > cos(α) ⇔ u ∈ ]-α, α[ + 2πℤ`;
  } else {
    step = PI;
    I = rel === 'gt' ? iv('ioo', alpha, half) : rel === 'ge' ? iv('ico', alpha, half)
      : rel === 'lt' ? iv('ioo', minus(half), alpha) : iv('ioc', minus(half), alpha);
    rule = `tan is increasing on ]-π/2, π/2[, with α = ${show(alpha)}: tan(u) > tan(α) ⇔ u ∈ ]α, π/2[ + πℤ`;
  }
  const set = periodic(I, step);
  steps.push(note(`${show(fu)} ${REL_TEXT[rel]} ${show(known ? fa : c)} ⇔ ${show(u)} ∈ ${show(set)}`, rule));
  return { set, steps };
}

// ------------------------------------------------------------------ from u to x

/** {x | a·x + b ∈ S}: (S - b)/a, for the sets produced above. */
function toX(S: Term, a: Term, b: Term): Term {
  if (S.t !== 'op') return S;
  const negative = signOf(a) === -1;
  const at = (v: Term) => times(fold(op('div', num(1n), a)), plus(v, times(num(-1n), b)));
  const scaleStep = (p: Term) => {
    const s = times(fold(op('div', num(1n), a)), p);
    return negative ? times(num(-1n), s) : s;
  };
  switch (S.op) {
    case 'finite': return op('finite', ...S.args.map(at));
    case 'affset': return op('affset', Z, scaleStep(S.args[1]), at(S.args[2]));
    case 'union': return op('union', toX(S.args[0], a, b), toX(S.args[1], a, b));
    case 'setminus': return op('setminus', toX(S.args[0], a, b), toX(S.args[1], a, b));
    case 'periodic': {
      const flip = (o: string) => (o === 'ico' ? 'ioc' : o === 'ioc' ? 'ico' : o);
      const moved = (intervalsOf(S.args[0]) ?? []).map((i) => (negative ? op(flip(i.op), at(i.hi), at(i.lo)) : op(i.op, at(i.lo), at(i.hi))));
      return periodic(unionOf(moved), scaleStep(S.args[1]));
    }
  }
  return S;
}

/** S restricted to the bounds J of x: lattices listed, periodic sets cut; unbounded J kept as an intersection. */
function within(S: Term, J: Interval | null): Term | null {
  if (!J) return S;
  const bounded = !isInfinite(J.lo) && !isInfinite(J.hi);
  const Jt = op(J.op, J.lo, J.hi);
  if (!bounded) return op('inter', S, Jt);
  const points = (T: Term): Term[] | null => {
    if (T.t === 'op' && T.op === 'finite') return T.args;
    if (T.t === 'op' && T.op === 'affset') return latticeWithin(T.args[1], T.args[2], J);
    if (T.t === 'op' && T.op === 'union') {
      const l = points(T.args[0]);
      const r = points(T.args[1]);
      return l && r ? [...l, ...r] : null;
    }
    return null;
  };
  const sortPoints = (ps: Term[]) => {
    // The same value twice (π/2 from two families): kept once. compare gives null for two equal irrationals, hence key first.
    const unique = ps.filter((p, i) => ps.findIndex((q) => key(q) === key(p) || compare(p, q) === 0) === i);
    return unique.sort((p, q) => compare(p, q) ?? 0);
  };
  if (S.t === 'set' && S.name === 'R') return Jt;
  const listed = points(S);
  if (listed) return op('finite', ...sortPoints(listed));
  if (S.t === 'op' && S.op === 'setminus' && S.args[0].t === 'set') {
    const out = points(S.args[1]);
    return out ? (out.length ? op('setminus', Jt, op('finite', ...sortPoints(out))) : Jt) : null;
  }
  if (S.t === 'op' && S.op === 'periodic') return periodicWithin(S.args[0], S.args[1], J);
  return op('inter', S, Jt);
}

// ------------------------------------------------------------------ entry point

/**
 * Solves a relation on x ∈ ℝ that is trigonometric (see the header), or
 * returns null when it is not of these shapes.
 */
export async function solveTrig(kb: KB, relation: Term, shown: Term, x: string): Promise<TrigSolutions | null> {
  if (relation.t !== 'op' || !['eq', 'neq', 'lt', 'le', 'gt', 'ge'].includes(relation.op)) return null;
  const rel0 = relation.op as Rel;
  const [L, Rt] = relation.args;
  const atoms = trigAtoms(relation, x);
  if (!atoms.length) return null;
  const steps: Proof[] = [];
  let setU: Term | null = null;
  let u: Term | null = null;

  // sin(u) = cos(v) is sin(u) = sin(π/2 - v).
  if ((rel0 === 'eq' || rel0 === 'neq') && atoms.length === 2 && L.t === 'op' && Rt.t === 'op'
    && ((L.op === 'fn:sin' && Rt.op === 'fn:cos') || (L.op === 'fn:cos' && Rt.op === 'fn:sin'))) {
    const [s, c] = L.op === 'fn:sin' ? [L, Rt] : [Rt, L];
    const other = op('fn:sin', op('sub', times(num(1n, 2n), PI), c.args[0]));
    const again = await solveTrig(kb, op(rel0, s, other), shown, x);
    if (again) again.proof.children.unshift(note(`${show(c)} = ${show(other)}`, 'Complementary angles: cos(a) = sin(π/2 - a)'));
    return again;
  }
  // sin(u) = sin(v), cos(u) = cos(v).
  if ((rel0 === 'eq' || rel0 === 'neq') && atoms.length === 2 && L.t === 'op' && Rt.t === 'op' && L.op === Rt.op && (L.op === 'fn:sin' || L.op === 'fn:cos')) {
    const [uu, vv] = [L.args[0], Rt.args[0]];
    const d = await affineIn(op('sub', uu, vv), x).catch(() => null);
    const s = await affineIn(op('add', uu, vv), x).catch(() => null);
    const twoPi = times(num(2n), PI);
    const sine = L.op === 'fn:sin';
    // sin: u - v ∈ 2πℤ or u + v ∈ 2πℤ + π; cos: u - v ∈ 2πℤ or u + v ∈ 2πℤ.
    const parts: Term[] = [];
    for (const [form, offset] of [[d, num(0n)], [s, sine ? PI : num(0n)]] as const) {
      if (!form) continue;
      parts.push(toX(op('affset', Z, twoPi, offset), form[0], form[1]));
    }
    if (parts.length) {
      const set = unionOf(parts);
      const rule = sine ? 'Equal sines: sin a = sin b ⇔ a - b ∈ 2πℤ ∨ a + b ∈ 2πℤ + π' : 'Equal cosines: cos a = cos b ⇔ a - b ∈ 2πℤ ∨ a + b ∈ 2πℤ';
      steps.push(note(`${show(L)} = ${show(Rt)} ⇔ ${x} ∈ ${show(set)}`, rule));
      const final = rel0 === 'eq' ? set : op('setminus', R, set);
      const kept = within(final, boundsOf(kb, x));
      if (!kept) return null;
      return { set: kept, proof: note(`${x} ∈ ${show(kept)}`, `Solutions in ℝ of ${show(shown)}`, steps) };
    }
    return null;
  }

  if (atoms.length !== 1) return null;
  const atom = atoms[0] as Extract<Term, { t: 'op' }>;
  const f = atom.op.slice(3) as Fn;
  u = atom.args[0];
  const form = await affineIn(u, x);
  if (!form) return null;
  const [a, b] = form;
  // The relation as a polynomial in t = f(u).
  // A name for t that the relation does not use (Giac gets it back as a plain name).
  const used = symbolsOf(relation);
  let t = 't';
  for (let i = 0; used.has(t); i++) t = `t${i}`;
  const Q = replaceAtom(op('sub', L, Rt), atom, { t: 'sym', name: t });
  if (hasX(Q, x)) return null;
  const poly = await polynomialIn(Q, t).catch(() => null);
  if (!poly || poly.degree < 1) return null;
  const fu = show(atom);

  if (rel0 === 'eq' || rel0 === 'neq') {
    // The values of t: one for degree 1, the real roots otherwise.
    let values: Term[];
    if (poly.degree === 1) {
      const [c1, c0] = poly.coefficients;
      values = [await simplified(op('div', op('neg', c0), c1))];
    } else {
      const roots = await exactRoots(Q, t);
      if (!roots) return null;
      values = [];
      for (const r of roots) if (await isRealValue(r)) values.push(await simplified(r));
      steps.push(note(`${show(shown)} ⇔ ${fu} ∈ ${show(op('finite', ...values))}`, `With t = ${fu}: ${show(poly.expanded)} = 0 ⇔ t ∈ ${show(op('finite', ...values))}`));
    }
    let lattices: [Term, Term][] = [];
    for (const c of values) {
      const r = await equationIn(f, c, u);
      steps.push(...r.steps);
      lattices = merge([...lattices, ...r.lattices]);
    }
    setU = latticeSet(lattices);
    if (rel0 === 'neq') {
      // tan(u) ≠ c: the poles are not solutions either.
      const poles = f === 'tan' ? [op('affset', Z, PI, times(num(1n, 2n), PI))] : [];
      const out = unionOf([...lattices.map(([p, th]) => op('affset', Z, p, th)), ...poles]);
      setU = lattices.length || poles.length ? op('setminus', R, out) : R;
    }
  } else {
    if (poly.degree !== 1) return null;
    const [c1, c0] = poly.coefficients;
    const s = signOf(c1);
    if (s === null || s === 0) return null;
    const c = await simplified(op('div', op('neg', c0), c1));
    const rel = (s > 0 ? rel0 : FLIP[rel0]) as 'lt' | 'le' | 'gt' | 'ge';
    if (!(atom === L && key(Rt) === key(c)) && poly.degree === 1) {
      steps.push(note(`${show(shown)} ⇔ ${fu} ${REL_TEXT[rel]} ${show(c)}`, s > 0 ? 'Linear in ' + fu : `Linear in ${fu}, divided by a negative number`));
    }
    const r = await inequalityIn(f, rel, c, u);
    steps.push(...r.steps);
    setU = r.set;
  }
  // From u = a·x + b to x.
  const isX = key(u) === x;
  const setX = isX ? setU : toX(setU, a, b);
  if (!isX) steps.push(note(`${show(u)} ∈ ${show(setU)} ⇔ ${x} ∈ ${show(setX)}`, `Solved for ${x}: ${show(u)} is affine in ${x}`));
  const J = boundsOf(kb, x);
  const kept = within(setX, J);
  if (!kept) return null;
  if (J && key(kept) !== key(setX)) {
    steps.push(note(`${x} ∈ ${show(op(J.op, J.lo, J.hi))}: ${x} ∈ ${show(kept)}`, `The solutions in ${show(op(J.op, J.lo, J.hi))}`));
  }
  return { set: kept, proof: note(`${x} ∈ ${show(kept)}`, `Solutions in ℝ of ${show(shown)}`, steps) };
}
