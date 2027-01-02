/*
 * Helpers of the engine: proofs as text, term shapes, numbers.
 */
import { type Proof } from './kb';
import { Contradiction, type Answer } from './prover';
import { fold, key, num, op, show, symbolsOf, type Term } from './terms';
import { applyRule, isLambda, partsOf, type Lambda } from './functions';
import { solve } from './solve';
import { S4MError } from './errors';


/** round, floor, ceil and approx: functions computed exactly, by Giac, once their argument is closed. */
export function isRounding(t: Term): t is Extract<Term, { t: 'op' }> {
  return t.t === 'op' && (t.op === 'fn:round' || t.op === 'fn:floor' || t.op === 'fn:ceil' || t.op === 'fn:approx');
}

/** Something computed once, at the statement: a rounding, approx, or solve(…). */
export function containsRounding(t: Term): boolean {
  if (t.t !== 'op') return false;
  return t.op === 'solve' || t.op === 'nsolve' || t.op === 'image' || t.op === 'fn:re' || t.op === 'fn:im' || t.op === 'setof' || t.op === 'select' || ['ifactor', 'divisors', 'gcd', 'lcm', 'mod'].includes(t.op) || t.args.some(containsRounding) || isRounding(t);
}

export function proofMentions(p: Proof, mentions: (t: Term) => boolean): boolean {
  return mentions(p.prop) || p.children.some((c) => proofMentions(c, mentions));
}

// ------------------------------------------------------------------ output

export function formatAnswer(a: Answer): string {
  if (a.value === 'Independent' && a.witnesses) {
    const w = a.witnesses;
    return `Independent — true for ${example(w.whenTrue, w.someTrue)}, false for ${example(w.whenFalse, w.someFalse)}`;
  }
  return a.value;
}

/** x = 1, or "some x ∈ ]1, 2[ (intermediate value theorem)" for an example known to exist in an interval. */
function example(m: Map<string, Term>, some: string | undefined, detailed = false): string {
  if (some !== undefined) {
    const [[k, v]] = [...m];
    return `some ${k} ∈ ${show(v)}${detailed ? `: ${some}` : ' (intermediate value theorem)'}`;
  }
  return [...m].map(([k, v]) => `${k} = ${show(v)}`).join(', ');
}

/** `known`: the hypotheses on the question's objects, shown under an Independent answer. */
export function explain(a: Answer, known?: { objects: string[]; lines: string[] }): string {
  if (a.proof) return `${a.value}\n${renderProof(a.proof)}`;
  if (a.refutation) {
    const c = a.refutation;
    return `${a.value}, by contradiction: assuming it leads to ${show(readable(c.fact.prop))}, which ${c.reason}.\n${renderProof(c.fact.proof)}`;
  }
  if (a.value === 'Independent' && a.witnesses) {
    const w = a.witnesses;
    const head = `Independent\nTrue for ${example(w.whenTrue, w.someTrue, true)}\nFalse for ${example(w.whenFalse, w.someFalse, true)}`;
    if (!known || !known.lines.length) return `${head}\nThe hypotheses do not settle it.`;
    const tree = known.lines.map((l, i) => `${i === known.lines.length - 1 ? '└─' : '├─'} ${l}`);
    return [head, `The hypotheses on ${listOf(known.objects)} do not settle it:`, ...tree].join('\n');
  }
  if (a.value === 'Independent') return `${formatAnswer(a)}\nThe hypotheses do not settle it.`;
  return `${a.value}\nNo proof or refutation found with the available theorems.`;
}

export function explainContradiction(c: Contradiction): string {
  // The statement as the user wrote it (b > a), not its internal form (a < b).
  const stated = c.fact.proof.kind === 'hyp' ? c.fact.proof.prop : readable(c.fact.prop);
  const message = `Contradiction: ${show(stated)} ${c.reason}. Nothing was added to the context.`;
  // A bare hypothesis would only repeat the statement: show instead why the fact it contradicts holds.
  const bare = c.fact.proof.kind === 'hyp' && !c.fact.proof.children.length;
  if (!bare) return `${message}\n${renderProof(c.fact.proof)}`;
  return c.other && (c.other.kind !== 'hyp' || c.other.children.length) ? `${message}\n${renderProof(c.other)}` : message;
}

/*
 * How proofs are written. A `why` should read like a proof written by hand:
 *  - each line states a proposition as the user would write it (p > 0, not 0 < p);
 *  - each reason says why in words: a rule is cited by its name and its
 *    general statement ("Set difference, right side: x ∈ A ∖ B ⇒ x ∉ B");
 *  - everything used is cited, facts about plain numbers (0 < 1, 2 ∈ ℝ)
 *    included, but a step already proved above is not proved twice;
 *  - premises come in the order they were written.
 */
export const KIND_LABEL: Record<Proof['kind'], (p: Proof) => string> = {
  hyp: (p) => p.label,
  // A base theorem by its statement; a theorem of the user by its name, which they chose.
  thm: (p) => p.rule ?? p.label,
  admitted: (p) => p.rule ?? `${p.label} (admitted)`,
  decider: (p) => p.label,
  absurd: (p) => p.label,
};

/** 0 < p is written p > 0: a number on the left of a comparison reads backwards. */
export function readable(t: Term): Term {
  if (t.t === 'op' && (t.op === 'lt' || t.op === 'le') && t.args[0].t === 'num' && t.args[1].t !== 'num') {
    return op(t.op === 'lt' ? 'gt' : 'ge', t.args[1], t.args[0]);
  }
  return t;
}

export function renderProof(proof: Proof): string {
  const lines: string[] = [];
  const shown = new Set<string>(); // steps already proved above, with their reasons
  const walk = (p: Proof, prefix: string, last: boolean, root: boolean): void => {
    const head = root ? '' : `${prefix}${last ? '└─ ' : '├─ '}`;
    // The user's own words are kept as written; derived steps are put in reading order.
    const text = p.text ?? show(p.kind === 'hyp' ? p.prop : readable(p.prop));
    const children = p.children;
    const id = `${p.text ?? key(p.prop)}|${KIND_LABEL[p.kind](p)}`; // a case of a reasoning by cases is its own step
    if (children.length && shown.has(id)) {
      lines.push(`${head}${text}   [shown above]`);
      return;
    }
    shown.add(id);
    lines.push(`${head}${text}   [${KIND_LABEL[p.kind](p)}]`);
    const childPrefix = root ? '' : prefix + (last ? '   ' : '│  ');
    // Each case of a reasoning by cases has its own assumption: what was shown in one
    // case (s ≠ 0 from s < 0) is not "shown above" for the next (s ≠ 0 from s > 1).
    const isCase = p.text?.startsWith('case ') ?? false;
    const before = isCase ? new Set(shown) : null;
    children.forEach((c, i) => walk(c, childPrefix, i === children.length - 1, false));
    if (before) {
      shown.clear();
      before.forEach((s) => shown.add(s));
    }
  };
  walk(proof, '', true, true);
  return lines.join('\n');
}

/** A product with at least two non-constant factors (a power counts as a product): worth deciding on. */
export function isProduct(t: Term): boolean {
  if (t.t !== 'op') return false;
  if (t.op === 'neg') return isProduct(t.args[0]);
  if (t.op === 'pow') return t.args[1].t === 'num' && t.args[1].p > 1n && symbolsOf(t.args[0]).size > 0;
  if (t.op !== 'mul') return false;
  const factors = (u: Term): Term[] => (u.t === 'op' && u.op === 'mul' ? u.args.flatMap(factors) : [u]);
  const nonConstant = factors(t).filter((f) => symbolsOf(f).size > 0);
  return nonConstant.length >= 2 || nonConstant.some(isProduct);
}

/** ¬P, written as a reader would: ¬(x > 1) is x ≤ 1, ¬(a = b) is a ≠ b. */
export function negationOf(p: Term): Term {
  if (p.t === 'op') {
    const [a, b] = p.args;
    switch (p.op) {
      case 'lt': return op('ge', a, b);
      case 'le': return op('gt', a, b);
      case 'gt': return op('le', a, b);
      case 'ge': return op('lt', a, b);
      case 'not': return a;
    }
  }
  return op('not', p);
}

/** Whether a term holds a number written with decimals (the result of approx or round). */
export function hasDecimals(t: Term): boolean {
  return t.t === 'num' ? t.decimals !== undefined : t.t === 'op' && t.args.some(hasDecimals);
}

/** Whether a term is a computed a + b·ⅈ: numbers, ⅈ, and + − · between them. */
export function isAlgebraicForm(t: Term): boolean {
  const only = (u: Term): boolean => u.t === 'num' || (u.t === 'op' && (u.op === 'imag' || (['add', 'sub', 'mul', 'neg'].includes(u.op) && u.args.every(only))));
  const hasImag = (u: Term): boolean => u.t === 'op' && (u.op === 'imag' || u.args.some(hasImag));
  return only(t) && hasImag(t);
}

/** f(a) with f a rule: the rule at a ((x ↦ 1/x)(3) is 1/3), wherever it occurs. */
export function betaReduce(t: Term, isSet: (t: Term) => boolean): Term {
  if (t.t !== 'op') return t;
  const args = t.args.map((a) => betaReduce(a, isSet));
  if (t.op === 'apply' && isLambda(args[0])) {
    if (args.length !== 2) throw new S4MError(`a function of one variable takes one argument (${show(t)})`);
    // f(A) for a set A: its image, computed with the statement.
    if (isSet(args[1])) return op('image', args[0], args[1]);
    // A function with complex values: its √ and ln have no condition of sign (√(-4) = 2ⅈ);
    // that the argument has an image was checked against D_f.
    const f = isRealSet(partsOf(args[0]).arrival) ? args[0] : complexValued(args[0]);
    // A rule by pieces, without a name: its pieces at the argument, chosen later.
    const { x: v, body } = partsOf(f);
    if (body.t === 'op' && body.op === 'pieces') {
      return op('select', { t: 'var', name: 'ƒ' }, args[1], ...body.args.map((p) => {
        const [e, c] = (p as Extract<Term, { t: 'op' }>).args;
        return op('piece', substituteVariable(e, v, args[1]), c.t === 'op' && c.op === 'otherwise' ? c : substituteVariable(c, v, args[1]));
      }));
    }
    return betaReduce(applyRule(f, args[1]), isSet); // the rule may use other functions: q(x) = p(x) - 1
  }
  return fold({ t: 'op', op: t.op, args });
}

/** Products by 1 and 0, sums with 0 taken out (ⅈ·1 + 0 is ⅈ), then numbers folded. */
export function tidy(t: Term): Term {
  if (t.t !== 'op') return t;
  const args = t.args.map(tidy);
  const is = (u: Term, v: bigint) => u.t === 'num' && u.q === 1n && u.p === v;
  const [a, b] = args;
  if (t.op === 'mul') {
    if (is(a, 0n) || is(b, 0n)) return num(0n);
    if (is(a, 1n)) return b;
    if (is(b, 1n)) return a;
  }
  if (t.op === 'add') {
    if (is(a, 0n)) return b;
    if (is(b, 0n)) return a;
  }
  if (t.op === 'sub' && is(b, 0n)) return a;
  if (t.op === 'div' && is(b, 1n)) return a;
  return fold({ t: 'op', op: t.op, args });
}

/** ℝ ∩ A is A (A ⊆ ℝ assumed in a domain of definition), ℝ ∖ … kept. */
export function tidySet(t: Term): Term {
  if (t.t !== 'op') return t;
  const args = t.args.map(tidySet);
  const whole = (u: Term) => u.t === 'set' && (u.name === 'R' || u.name === 'C');
  if (t.op === 'inter' && whole(args[0])) return args[1];
  if (t.op === 'inter' && whole(args[1])) return args[0];
  return { t: 'op', op: t.op, args };
}

/** Whether a set is made of real numbers only: ℕ … ℝ, intervals, a·S + b with real a, b and S… (not ℂ, not ⅈℝ). */
export function isRealSet(t: Term): boolean {
  const hasImag = (u: Term): boolean => u.t === 'op' && (u.op === 'imag' || u.args.some(hasImag));
  if (t.t === 'set') return t.name !== 'C';
  if (t.t !== 'op') return false;
  if (['icc', 'ico', 'ioc', 'ioo'].includes(t.op)) return true;
  if (t.op === 'finite') return !t.args.some(hasImag);
  if (t.op === 'affset') return isRealSet(t.args[0]) && !hasImag(t.args[1]) && !hasImag(t.args[2]);
  if (t.op === 'setminus') return isRealSet(t.args[0]);
  if (t.op === 'periodic') return true;
  if (t.op === 'inter') return t.args.some(isRealSet);
  if (t.op === 'union') return t.args.every(isRealSet);
  return false;
}

/** The rule with √ and ln on ℂ (csqrt, cln): no condition of sign when the values may be complex. */
export function complexValued(f: Lambda): Lambda {
  const go = (t: Term): Term => {
    if (t.t !== 'op') return t;
    const args = t.args.map(go);
    if (t.op === 'fn:sqrt') return { t: 'op', op: 'csqrt', args };
    if (t.op === 'fn:ln') return { t: 'op', op: 'cln', args };
    return { t: 'op', op: t.op, args };
  };
  return go(f) as Lambda;
}

/** Whether a term contains a bound variable (the x of a rule or of {x ∈ A | P}). */
export function hasVariable(t: Term): boolean {
  return t.t === 'var' || (t.t === 'op' && t.args.some(hasVariable));
}

export function gcdBig(a: bigint, b: bigint): bigint {
  a = a < 0n ? -a : a; b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}
export function lcmBig(a: bigint, b: bigint): bigint {
  return (a / gcdBig(a, b)) * b;
}
/** g = gcd(a, b) and x with a·x ≡ g (mod b): a·x + b·y = g. */
export function egcd(a: bigint, b: bigint): [bigint, bigint] {
  let [r0, r1, x0, x1] = [a, b, 1n, 0n];
  while (r1 !== 0n) {
    const q = r0 / r1;
    [r0, r1] = [r1, r0 - q * r1];
    [x0, x1] = [x1, x0 - q * x1];
  }
  return r0 < 0n ? [-r0, -x0] : [r0, x0];
}
export function isSquare(n: bigint): boolean {
  if (n < 0n) return false;
  let x = BigInt(Math.floor(Math.sqrt(Number(n))));
  while (x * x > n) x--;
  while ((x + 1n) * (x + 1n) <= n) x++;
  return x * x === n;
}

/** A condition on |u| with a bound k free of the variable: its two halves. Null otherwise. */
export function absoluteCondition(c: Term): { kind: 'and' | 'or'; parts: Term[] } | null {
  if (c.t !== 'op' || !['lt', 'le', 'gt', 'ge'].includes(c.op)) return null;
  let [l, r] = c.args;
  let rel = c.op;
  // 4 - |x| ≥ 0 is |x| ≤ 4: the terms of l - r, one of them ±|u|, the others free of the variable.
  const terms: { t: Term; sign: 1 | -1 }[] = [];
  const walk = (u: Term, sign: 1 | -1): void => {
    if (u.t === 'op' && u.op === 'add') { walk(u.args[0], sign); walk(u.args[1], sign); }
    else if (u.t === 'op' && u.op === 'sub') { walk(u.args[0], sign); walk(u.args[1], sign === 1 ? -1 : 1); }
    else if (u.t === 'op' && u.op === 'neg') walk(u.args[0], sign === 1 ? -1 : 1);
    else terms.push({ t: u, sign });
  };
  walk(l, 1);
  walk(r, -1);
  const abs = terms.filter((x) => x.t.t === 'op' && x.t.op === 'fn:abs');
  if (abs.length === 1 && terms.every((x) => x === abs[0] || !hasVariable(x.t))) {
    const others = terms.filter((x) => x !== abs[0]).map((x) => (x.sign === 1 ? x.t : op('neg', x.t)));
    const rest = others.length ? others.reduce((u, v) => op('add', u, v)) : num(0n);
    // ±|u| + rest rel 0: |u| rel -rest (sign +), or |u| (reversed rel) rest (sign -).
    if (abs[0].sign === 1) { l = abs[0].t; r = fold(op('neg', rest)); }
    else { l = abs[0].t; r = fold(rest); rel = ({ lt: 'gt', le: 'ge', gt: 'lt', ge: 'le' } as Record<string, string>)[rel]; }
  }
  // k ≥ |u| is |u| ≤ k.
  if (r.t === 'op' && r.op === 'fn:abs' && !(l.t === 'op' && l.op === 'fn:abs')) {
    [l, r] = [r, l];
    rel = ({ lt: 'gt', le: 'ge', gt: 'lt', ge: 'le' } as Record<string, string>)[rel];
  }
  if (l.t !== 'op' || l.op !== 'fn:abs' || hasVariable(r)) return null;
  const u = l.args[0];
  const minus = op('neg', r);
  if (rel === 'lt' || rel === 'le') return { kind: 'and', parts: [op(rel === 'lt' ? 'gt' : 'ge', u, minus), op(rel, u, r)] };
  return { kind: 'or', parts: [op(rel === 'gt' ? 'lt' : 'le', u, minus), op(rel, u, r)] };
}

/** t with the bound variable x replaced by v. */
export function substituteVariable(t: Term, x: string, v: Term): Term {
  return t.t === 'var' && t.name === x ? v : t.t === 'op' ? { ...t, args: t.args.map((a) => substituteVariable(a, x, v)) } : t;
}

/** A few rational numbers of a set (union of intervals, ℝ ∖ {…}, a finite set), to look for a counterexample. */
export function samplesOf(t: Term): Term[] {
  const n = (p: bigint, q = 1n): Term => fold({ t: 'num', p, q });
  if (t.t === 'set') return [n(1n), n(2n), n(-1n), n(1n, 2n)];
  if (t.t !== 'op') return [];
  if (t.op === 'finite') return t.args;
  if (t.op === 'union' || t.op === 'setminus') return [...samplesOf(t.args[0]), ...(t.op === 'union' ? samplesOf(t.args[1]) : [])];
  if (['icc', 'ico', 'ioc', 'ioo'].includes(t.op)) {
    const [a, b] = t.args;
    const finite = (u: Term): u is { t: 'num'; p: bigint; q: bigint } => u.t === 'num';
    if (finite(a) && finite(b)) return [n(a.p * b.q + b.p * a.q, 2n * a.q * b.q), a, b];
    if (finite(a)) return [n(a.p + a.q, a.q), n(a.p + 2n * a.q, a.q), a];
    if (finite(b)) return [n(b.p - b.q, b.q), n(b.p - 2n * b.q, b.q), b];
    return [n(1n), n(-1n)];
  }
  return [];
}

/** x; x and y; x, y and z. */
export function listOf(names: string[]): string {
  return names.length <= 1 ? names.join('') : `${names.slice(0, -1).join(', ')} and ${names[names.length - 1]}`;
}
