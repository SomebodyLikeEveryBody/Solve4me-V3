/*
 * Functions defined by a rule: D_f, Im_f, pieces, restrictions, images, equality.
 */
import { polynomialIn, realValueLocus, differenceIsZero, evaluate } from '../cas/giac';
import { parseStatement } from '../syntax/parse';
import { formatRefs, type Proof } from './kb';
import { assertFact, Contradiction, type Answer } from './prover';
import { fold, isPolynomial, key, num, op, replaceSymbols, show, sym, symbolsOf, type Term } from './terms';
import { decide as decideExactly, finiteSet } from './deciders';
import { applyRule, conditionsOf, imageOf, intervalTerm, isAuto, isLambda, partsOf, type Lambda, type Range } from './functions';
import { normalizeRealSet } from './setcompare';
import { solve, type Solutions } from './solve';
import { S4MError } from './errors';
import { hasVariable, isRealSet, negationOf, samplesOf, substituteVariable, tidySet } from './engine-helpers';
import { SetsEngine } from './engine-sets';

export abstract class FunctionsEngine extends SetsEngine {
  /**
   * f(A), A a set: the image of A ∩ D_f by the rule, computed exactly when its
   * shape allows it (as for a deduced arrival set).
   */
  protected async imageOfSet(f: Lambda, set: Term): Promise<Term> {
    const { x, body, start, arrival } = partsOf(f);
    const rule = this.expandDefinitions(body);
    const { image } = await this.analyseRule(x, rule, tidySet(op('inter', start, set)), arrival, arrival);
    if (!image) throw new S4MError(`the image of ${show(set)} could not be computed`);
    return image;
  }

  /**
   * The set of definition and the image of a rule, for a start set and an arrival
   * set (`exact`: given, its values must be in it; null: deduced, within `largest`).
   * The conditions depend on where the values are: √x needs x ≥ 0 for real values,
   * nothing for complex ones (√(-4) = 2ⅈ). For a complex start and real values,
   * the x with a real value come from a catalogue: √x (ℝ₊), ln x (ℝ₊*), and the
   * polynomials with real coefficients (ℝ, ⅈℝ, or both).
   */
  protected async analyse(x: string, rule: Term, start: Term, exact: Term | null, largest: Term): Promise<{ domain: Term | null; image: Term | null }> {
    const found = await this.analyseSets(x, rule, start, exact, largest);
    // No element has an image (ln on ]-∞, 0]): D_f = ∅, and Im_f = ∅.
    const empty = (s: Term | null) => !!s && s.t === 'op' && s.op === 'finite' && s.args.length === 0;
    if (empty(found.domain)) return { domain: found.domain, image: op('finite') };
    return found;
  }

  private async analyseSets(x: string, rule: Term, start: Term, exact: Term | null, largest: Term): Promise<{ domain: Term | null; image: Term | null }> {
    const startReal = isRealSet(start);
    const valuesReal = isRealSet(exact ?? largest);
    const arrivalConditions = exact ? this.membershipConditions(rule, exact) : [];
    if (!arrivalConditions) {
      // An arrival set such as ℕ, ℤ, ℚ, 2ℤ: no inequality says it; see which values fall in it.
      if (!exact || !startReal || !valuesReal) return { domain: null, image: null };
      const conditions = conditionsOf(rule, true);
      const defined = conditions ? await this.domainOf(x, start, conditions, true) : null;
      return defined ? this.discreteArrival(x, rule, defined, exact) : { domain: null, image: null };
    }
    if (startReal) {
      const conditions = conditionsOf(rule, valuesReal);
      const domain = conditions ? await this.domainOf(x, start, [...conditions, ...arrivalConditions], true) : null;
      if (!domain) return { domain, image: null };
      let image = valuesReal ? await this.imageOf(rule, x, domain) : await this.complexImageOnReals(rule, x, domain);
      if (!image && valuesReal && !this.rangesOf(domain)) image = await this.discreteImage(rule, x, domain);
      return { domain, image };
    }
    if (!valuesReal) {
      const conditions = conditionsOf(rule, false);
      const domain = conditions ? await this.domainOf(x, start, conditions, false) : null;
      return { domain, image: domain ? await this.complexImage(rule, x, domain) : null };
    }
    // Complex start, real values: the real part ℝ ∩ … and the imaginary part ⅈ·(…).
    const parts = await this.realValueParts(rule, x);
    if (!parts) return { domain: null, image: null };
    const domains: Term[] = [], images: (Term | null)[] = [];
    if (parts.real) {
      const conditions = conditionsOf(rule, true);
      const d = conditions ? await this.domainOf(x, parts.real, [...conditions, ...arrivalConditions], true) : null;
      if (!d) return { domain: null, image: null };
      domains.push(d);
      images.push(await this.imageOf(rule, x, d));
    }
    if (parts.imaginary) {
      // x = ⅈy: the rule at ⅈy is real (x² gives -y²).
      const onAxis = await this.substituted(rule, x, op('mul', op('imag'), { t: 'var', name: x }));
      const conditions = onAxis ? conditionsOf(onAxis, true) : null;
      const arrivalOnAxis = onAxis && exact ? this.membershipConditions(onAxis, exact) : [];
      const d = onAxis && conditions && arrivalOnAxis ? await this.domainOf(x, parts.imaginary, [...conditions, ...arrivalOnAxis], true) : null;
      if (!d) return { domain: null, image: null };
      domains.push(op('affset', d, op('imag'), num(0n)));
      images.push(onAxis ? await this.imageOf(onAxis, x, d) : null);
    }
    const domain = domains.reduce((a, b) => op('union', a, b));
    const image = images.every((i) => i) ? this.normalized(images.reduce((a, b) => op('union', a!, b!))!) : null;
    return { domain, image };
  }

  /**
   * D_f when the values must be in a set such as ℕ, ℤ, ℚ: all of D if it can be
   * proved for an element of D (n ↦ n² + 1 from ℕ to ℕ); for an affine rule a·x + b
   * into ℤ or ℕ, the x of (1/a)·S - b/a (x ↦ 2x into ℤ: (1/2)ℤ); otherwise the set
   * in comprehension {x ∈ D | g(x) ∈ S}.
   */
  protected async discreteArrival(x: string, rule: Term, defined: Term, arrival: Term): Promise<{ domain: Term | null; image: Term | null }> {
    const saved = this.kb.clone();
    let fresh = `${x}_`;
    while (this.kb.symbols.has(fresh)) fresh += '_';
    const asObject = (t: Term): Term => (t.t === 'var' && t.name === x ? sym(fresh) : t.t === 'op' ? { ...t, args: t.args.map(asObject) } : t);
    let always = false;
    try {
      this.declare(fresh, 'generic', null, null);
      await this.hypothesis(op('in', sym(fresh), defined));
      always = (await this.decideExpanded(op('in', asObject(rule), arrival))).value === 'True';
    } catch {
      always = false;
    } finally {
      this.kb.restore(saved);
    }
    if (always) return { domain: defined, image: this.rangesOf(defined) ? await this.imageOf(rule, x, defined) : await this.discreteImage(rule, x, defined) };
    const integral = arrival.t === 'set' && (arrival.name === 'Z' || arrival.name === 'N');
    const p = integral && isPolynomial(asObject(rule)) ? await polynomialIn(asObject(rule), fresh).catch(() => null) : null;
    if (p && p.degree === 1) {
      const [a, b] = p.coefficients;
      const simplify = async (t: Term) => {
        const st = parseStatement(await evaluate(fold(t)));
        return st.kind === 'eval' ? st.expr : t;
      };
      const step = await simplify(op('div', num(1n), a));
      let shift = await simplify(op('div', op('neg', b), a));
      // 3ℤ - 3 is 3ℤ: a shift by a multiple of the step changes nothing in ℤ.
      const steps = fold(op('div', shift, step));
      if (arrival.t === 'set' && arrival.name === 'Z' && steps.t === 'num' && steps.q === 1n) shift = num(0n);
      const lattice = op('affset', arrival, step, shift);
      const whole = defined.t === 'set' && defined.name === 'R';
      return { domain: whole ? lattice : op('inter', defined, lattice), image: whole ? arrival : null };
    }
    return { domain: op('builder', { t: 'var', name: x }, defined, op('in', rule, arrival)), image: null };
  }

  /**
   * The image of a set that is not made of intervals (ℕ, ℤ, 2ℤ + 1, {0, 1, 2}):
   * listed for a finite set, a·S + b for an affine rule on ℤ, ℕ or a·ℤ + b
   * (n ↦ 2n + 1 on ℤ: 2ℤ + 1), and {g(n) | n ∈ S} otherwise.
   */
  protected async discreteImage(rule: Term, x: string, domain: Term): Promise<Term> {
    const listed = finiteSet(domain);
    if (listed && listed.t === 'op') {
      const values: Term[] = [];
      for (const v of listed.args) values.push(applyRule(op('lambda', { t: 'var', name: x }, rule, domain, domain) as Lambda, v));
      return this.simplifyElements(op('finite', ...values));
    }
    const lattice = (t: Term) => (t.t === 'set' && (t.name === 'Z' || t.name === 'N')) || (t.t === 'op' && t.op === 'affset');
    const fresh = `${x}__`;
    const asSym = (t: Term): Term => (t.t === 'var' && t.name === x ? sym(fresh) : t.t === 'op' ? { ...t, args: t.args.map(asSym) } : t);
    if (lattice(domain) && isPolynomial(asSym(rule))) {
      const p = await polynomialIn(asSym(rule), fresh).catch(() => null);
      if (p && p.degree === 1) {
        try {
          const [c, d] = p.coefficients;
          return this.resolveOperators(op('add', op('mul', c, domain), d)); // c·S + d
        } catch {
          // ℝ-like result: fall through
        }
      }
    }
    return op('setof', { t: 'var', name: x }, rule, domain);
  }

  /**
   * The image of ℂ (or ℂ*) by the usual rules on ℂ: a polynomial of degree ≥ 1
   * takes every value (ℂ; a·z + b on ℂ ∖ {p} misses a·p + b), √z gives
   * {z ∈ ℂ | Re(z) > 0} ∪ ⅈℝ₊, exp gives ℂ*, ln gives {z ∈ ℂ | -π < Im(z) ≤ π},
   * c/(a·z + b) gives ℂ*. Null otherwise.
   */
  protected async complexImage(rule: Term, x: string, domain: Term): Promise<Term | null> {
    const C: Term = { t: 'set', name: 'C' };
    const zero = num(0n);
    const isC = (d: Term) => d.t === 'set' && d.name === 'C';
    const missing = (d: Term): Term | null => (d.t === 'op' && d.op === 'setminus' && isC(d.args[0]) && d.args[1].t === 'op' && d.args[1].op === 'finite' && d.args[1].args.length === 1 ? d.args[1].args[0] : null);
    const isVar = (t: Term) => t.t === 'var' && t.name === x;
    const fresh = `${x}__`;
    const asSym = (t: Term): Term => (t.t === 'var' && t.name === x ? sym(fresh) : t.t === 'op' ? { ...t, args: t.args.map(asSym) } : t);
    const z = { t: 'var', name: 'z' } as Term;
    const builder = (p: Term) => op('builder', z, C, p);
    const affineIn = async (t: Term) => {
      if (!isPolynomial(asSym(t))) return null;
      const p = await polynomialIn(asSym(t), fresh).catch(() => null);
      return p && p.degree === 1 ? p.coefficients : null;
    };
    if (rule.t === 'op' && rule.op === 'fn:sqrt' && isVar(rule.args[0]) && isC(domain)) {
      return op('union', builder(op('gt', op('fn:re', z), zero)), op('affset', op('ico', zero, op('inf')), op('imag'), zero));
    }
    if (rule.t === 'op' && rule.op === 'fn:exp' && (await affineIn(rule.args[0])) && isC(domain)) return op('setminus', C, op('finite', zero));
    if (rule.t === 'op' && rule.op === 'fn:ln' && isVar(rule.args[0])) {
      const pi = op('pi');
      return builder(op('and', op('lt', op('neg', pi), op('fn:im', z)), op('le', op('fn:im', z), pi)));
    }
    if (rule.t === 'op' && rule.op === 'div' && symbolsOf(rule.args[0]).size === 0 && !hasVariable(rule.args[0]) && (await affineIn(rule.args[1]))) {
      return op('setminus', C, op('finite', zero));
    }
    if (isPolynomial(asSym(rule))) {
      const p = await polynomialIn(asSym(rule), fresh).catch(() => null);
      if (!p || p.degree < 1) return null;
      if (isC(domain)) return C;
      const gone = missing(domain);
      if (gone && p.degree === 1) {
        const [a, b] = p.coefficients;
        return op('setminus', C, op('finite', fold(op('add', op('mul', a, gone), b))));
      }
    }
    return null;
  }

  /** The rule with its variable replaced (by ⅈx, -x…), simplified by Giac; null if Giac fails. */
  protected async substituted(rule: Term, x: string, by: Term): Promise<Term | null> {
    const fresh = `${x}__`;
    const toSym = (t: Term): Term => (t.t === 'var' && t.name === x ? sym(fresh) : t.t === 'op' ? { ...t, args: t.args.map(toSym) } : t);
    const toVar = (t: Term): Term => (t.t === 'sym' && t.name === fresh ? { t: 'var', name: x } : t.t === 'op' ? { ...t, args: t.args.map(toVar) } : t);
    const replaced = (t: Term): Term => (t.t === 'var' && t.name === x ? toSym(by) : t.t === 'op' ? { ...t, args: t.args.map(replaced) } : t);
    try {
      const st = parseStatement(await evaluate(replaced(rule)));
      return st.kind === 'eval' ? toVar(st.expr) : null;
    } catch {
      return null;
    }
  }

  /**
   * For a complex variable: the x whose value is real, as a real part (x ∈ S) and
   * an imaginary part (x = ⅈy, y ∈ S). √x: ℝ₊; ln x: ℝ₊*; a polynomial with real
   * coefficients: ℝ, ⅈℝ or both, from Im(P(a + ⅈb)). Null if not in the catalogue.
   */
  protected async realValueParts(rule: Term, x: string): Promise<{ real: Term | null; imaginary: Term | null } | null> {
    const R: Term = { t: 'set', name: 'R' };
    const isVar = (t: Term) => t.t === 'var' && t.name === x;
    if (rule.t === 'op' && rule.op === 'fn:sqrt' && isVar(rule.args[0])) return { real: op('ico', num(0n), op('inf')), imaginary: null };
    if (rule.t === 'op' && rule.op === 'fn:ln' && isVar(rule.args[0])) return { real: op('ioo', num(0n), op('inf')), imaginary: null };
    const hasImag = (t: Term): boolean => t.t === 'op' && (t.op === 'imag' || t.args.some(hasImag));
    const fresh = `${x}__`;
    const asSym = (t: Term): Term => (t.t === 'var' && t.name === x ? sym(fresh) : t.t === 'op' ? { ...t, args: t.args.map(asSym) } : t);
    if (hasImag(rule) || !isPolynomial(asSym(rule))) return null;
    const locus = await realValueLocus(asSym(rule), fresh).catch(() => null);
    if (!locus || locus === 'all') return locus === 'all' ? { real: R, imaginary: null } : null; // a real constant: real everywhere, but D = ℂ is not of this form
    return { real: locus.real ? R : null, imaginary: locus.imaginary ? R : null };
  }

  /**
   * The image of a real D by a rule with complex values: the part where the value
   * is real, and, for √u and ln u, the part where u < 0 (√u = ⅈ√(-u), ln u = ln(-u) + ⅈπ).
   */
  protected async complexImageOnReals(rule: Term, x: string, domain: Term): Promise<Term | null> {
    const realConditions = conditionsOf(rule, true);
    if (!realConditions) return null;
    const realPart = await this.domainOf(x, domain, realConditions, true);
    if (!realPart) return null;
    if ((await this.decideExpanded(op('eq', realPart, domain))).value === 'True') return this.imageOf(rule, x, domain);
    if (rule.t !== 'op' || (rule.op !== 'fn:sqrt' && rule.op !== 'fn:ln')) return null;
    const u = rule.args[0];
    const negativePart = await this.domainOf(x, domain, [op('lt', u, num(0n))], true);
    if (!negativePart) return null;
    const empty = (t: Term) => t.t === 'op' && t.op === 'finite' && t.args.length === 0;
    const images: Term[] = [];
    if (!empty(realPart)) {
      const i = await this.imageOf(rule, x, realPart);
      if (!i) return null;
      images.push(i);
    }
    const mirrored = op(rule.op, op('neg', u)); // √(-u), ln(-u): real on the negative part
    const j = await this.imageOf(mirrored, x, negativePart);
    if (!j) return null;
    images.push(rule.op === 'fn:sqrt' ? op('affset', j, op('imag'), num(0n)) : op('affset', j, num(1n), op('mul', op('imag'), op('pi'))));
    return images.reduce((a, b) => op('union', a, b));
  }

  /**
   * f(a) for a function defined by a rule: a must have an image, a ∈ D_f.
   * Checked before the rule replaces f(a), for a clear message:
   * "f(0) is not defined: 0 ∉ D_f = ℝ*".
   */
  protected async checkApplications(t: Term): Promise<void> {
    if (t.t !== 'op') return;
    for (const a of t.args) await this.checkApplications(a);
    if (t.op !== 'apply' || t.args[0].t !== 'sym') return;
    const info = this.kb.symbols.get(t.args[0].name);
    if (!info?.value || !isLambda(info.value) || !info.domain) return;
    if (this.isSet(this.expandDefinitions(t.args[1]))) return; // f(A): an image, computed on A ∩ D_f
    if (t.args.length !== 2) throw new S4MError(`${t.args[0].name} takes one argument (${show(t)})`);
    const arg = this.expandDefinitions(t.args[1]);
    const domain = info.domain;
    const where = `D_${info.name} = ${show(domain)}`;
    const answer = await this.decideExpanded(op('in', arg, domain));
    if (answer.value === 'True') return;
    if (answer.value === 'False') throw new S4MError(`${show(t)} is not defined: ${show(arg)} ∉ ${where}`);
    throw new S4MError(`${show(t)} needs ${show(t.args[1])} ∈ ${where}, which is not proved.`);
  }

  /**
   * Let f := ƒ(A → B, x ↦ g(x)). The sets to be deduced are computed: the start
   * set is the set of definition (within ℝ, or the set after "within"), the
   * arrival set the image when its shape allows it. D_f, the elements of the
   * start set that have an image in the arrival set, is computed too.
   * f is then a function of 𝓕(A → B), and a map of 𝓕_A(A → B) when D_f = A.
   */
  protected async defineFunction(name: string, given: Lambda): Promise<string> {
    const { x, body, start, arrival } = partsOf(given);
    const rule = this.expandDefinitions(body); // constants of the rule (a := 2) replaced
    const largest = (s: Term) => (isAuto(s) ? (s as Extract<Term, { t: 'op' }>).args[0] : s);
    const startSet = this.resolveOperators(largest(start));
    const arrivalSet = this.resolveOperators(largest(arrival));
    // 1. D_f: where the rule has a value, in the start set and with an image in the arrival set
    //    (the given one, or the largest one for a deduced arrival set).
    // f ∘ g: its sets are already computed.
    const known = (this as unknown as { composed?: WeakMap<Term, { domain: Term; image: Term | null }> }).composed?.get(given);
    // The sets with their objects' definitions replaced too: {a, b, c} with a := 1 is {1, b, c} for the checks.
    const [startChecked, arrivalChecked] = [this.expandDefinitions(largest(start)), this.expandDefinitions(largest(arrival))];
    const analysed = known ?? (await this.analyseRule(x, rule, startChecked, isAuto(arrival) ? null : arrivalChecked, arrivalChecked));
    const domain = analysed.domain;
    if (isAuto(start) && !domain) {
      throw new S4MError(`${show(given)}: the set of definition could not be computed; give the sets, ƒ(A → B, ${x} ↦ …)`);
    }
    const startFinal = isAuto(start) ? domain! : startSet;
    // 2. The arrival set: given, or the image of D_f when it can be computed.
    const notes: string[] = [];
    let arrivalFinal: Term;
    if (!isAuto(arrival)) arrivalFinal = this.resolveOperators(arrival);
    else {
      const image = analysed.image;
      arrivalFinal = image ?? arrivalSet;
      if (!image) notes.push(`not computed (arrival set ${show(arrivalFinal)})`);
    }
    const f = op('lambda', { t: 'var', name: x }, body, startFinal, arrivalFinal) as Lambda;
    this.declare(name, 'defined', null, f);
    const info = this.kb.symbols.get(name)!;
    info.domain = domain;
    // Im_f = f(D_f): the deduced arrival set when it is the image, computed otherwise.
    let image: Term | null = null;
    if (isAuto(arrival) && !notes.length) image = arrivalFinal;
    else if (domain) image = analysed.image;
    // {a} ∪ {b} ∪ {c}, an image by pieces: {a, b, c}.
    const listed = (t: Term): Term[] | null => t.t === 'op' && t.op === 'finite' ? t.args
      : t.t === 'op' && t.op === 'union' ? (() => { const [l, r] = t.args.map(listed); return l && r ? [...l, ...r] : null; })() : null;
    const items = image ? listed(image) : null;
    if (image && items && image.t === 'op' && image.op === 'union') image = op('finite', ...items.filter((u, i) => items.findIndex((v) => key(v) === key(u)) === i));
    info.image = image;
    // 3. Facts: f ∈ 𝓕(A → B), and f ∈ 𝓕_A(A → B) if every element of A has an image.
    const label = `definition, ${formatRefs(this.kb.refStyle, [this.at])}`;
    const isMap = domain ? (await this.decideExpanded(op('eq', domain, startFinal))).value === 'True' : false;
    for (const set of isMap ? ['Fun', 'FA'] : ['Fun']) {
      const fact = op('in', sym(name), op(set, startFinal, arrivalFinal));
      assertFact(this.kb, fact, { prop: fact, kind: 'hyp', label, children: [], at: this.at });
    }
    const lines = [`Let ${name} := ${show(f)}`];
    lines.push(`    D_${name} = ${domain ? show(domain) : 'not computed'}`);
    lines.push(`    Im_${name} = ${image ? show(image) : notes[0] ?? 'not computed'}`);
    return lines.join('\n');
  }

  /**
   * solve v(t) = 7, v defined by a rule: the first step replaces v(t) by the rule at t,
   * v(t) = 7 ⇔ 2·t + 1 = 7 [Definition of v: v(x) = 2·x + 1], and the next one starts from there.
   */
  protected withRuleStep(found: Solutions, prop: Term, expanded: Term): Solutions {
    const rules = this.rulesUsed(prop);
    if (!rules.length) return found;
    const before = `${show(prop)} ⇔ `;
    const after = `${show(expanded)} ⇔ `;
    const children = found.proof.children.map((c) => (c.text?.startsWith(before) ? { ...c, text: after + c.text.slice(before.length) } : c));
    const step: Proof = { prop: expanded, kind: 'decider', label: rules.join('; '), children: [], text: `${show(prop)} ⇔ ${show(expanded)}` };
    return { ...found, proof: { ...found.proof, children: [step, ...children] } };
  }

  /** "Definition of v: v(x) = 2·x + 1, line 8" for each function defined by a rule applied in t (to a number or an object). */
  protected rulesUsed(t: Term): string[] {
    const out: string[] = [];
    const seen = new Set<string>();
    const visit = (u: Term): void => {
      if (u.t !== 'op') return;
      u.args.forEach(visit);
      if (u.op !== 'apply' || u.args[0].t !== 'sym' || seen.has(u.args[0].name)) return;
      const info = this.kb.symbols.get(u.args[0].name);
      if (!info?.value || !isLambda(info.value) || this.isSet(this.expandDefinitions(u.args[1]))) return;
      // A function by pieces is cited with the piece that is used (or case by case).
      const body = partsOf(info.value).body;
      if (body.t === 'op' && body.op === 'pieces') return;
      seen.add(info.name);
      const { x } = partsOf(info.value);
      out.push(`Definition of ${info.name}: ${info.name}(${x}) = ${show(applyRule(info.value, sym(x)))}, ${formatRefs(this.kb.refStyle, [info.at])}`);
    };
    visit(t);
    return out;
  }

  /** The image of D (a union of intervals) by the rule, exactly; null if its shape is not handled. */
  protected async imageOf(rule: Term, x: string, domain: Term): Promise<Term | null> {
    // tan(α·x + β) takes every real value on each interval of its domain.
    if (rule.t === 'op' && rule.op === 'fn:tan') return { t: 'set', name: 'R' };
    const ranges = this.rangesOf(domain);
    if (!ranges) return null;
    if (!ranges.length) return op('finite');
    // Second degree parts (2x² + 3x, x² + 1 under a √): a·(x - h)² + k, from Giac.
    const forms = new Map<string, Term>();
    const fresh = `${x}_`;
    const asObject = (t: Term): Term => (t.t === 'var' && t.name === x ? sym(fresh) : t.t === 'op' ? { ...t, args: t.args.map(asObject) } : t);
    const count = (t: Term): number => (t.t === 'var' && t.name === x ? 1 : t.t === 'op' ? t.args.reduce((n, a) => n + count(a), 0) : 0);
    const visit = async (t: Term): Promise<void> => {
      if (t.t !== 'op') return;
      for (const a of t.args) await visit(a);
      if (count(t) < 2 || !isPolynomial(asObject(t))) return;
      const p = await polynomialIn(asObject(t), fresh).catch(() => null);
      if (!p || p.degree !== 2) return;
      const [a, b, c] = p.coefficients; // highest degree first
      const h = fold(op('div', op('neg', b), op('mul', num(2n), a)));
      const k = fold(op('sub', c, op('div', op('mul', b, b), op('mul', num(4n), a))));
      forms.set(key(t), op('add', op('mul', a, op('pow', op('sub', { t: 'var', name: x }, h), num(2n))), k));
    };
    await visit(rule);
    const images: Term[] = [];
    for (const r of ranges) {
      const image = imageOf(rule, x, r, (t) => forms.get(key(t)) ?? null);
      if (!image) return null;
      images.push(intervalTerm(await this.simplifyRange(image)));
    }
    const union = images.reduce((a, b) => op('union', a, b));
    const member = (n: Term, s: Term) => decideExactly(op('in', n, s))?.value ?? null;
    return normalizeRealSet(union, member as never) ?? union;
  }

  /** The ends of a range simplified by Giac: √4 is 2, 2·(0 - 1)² + 3 is 5. */
  protected async simplifyRange(r: Range): Promise<Range> {
    const simplify = async (t: Term | null): Promise<Term | null> => {
      if (!t) return t;
      const f = fold(t);
      if (f.t === 'num') return f;
      try {
        const st = parseStatement(await evaluate(f));
        return st.kind === 'eval' ? st.expr : f;
      } catch {
        return f;
      }
    };
    // An open end where the rule has no value (ln at 0⁺, reached through √x): Giac gives ±infinity, an infinite end.
    const end = async (e: Range['lo']): Promise<Range['lo']> => {
      if (!e.value) return e;
      const f = fold(e.value);
      if (f.t !== 'num') {
        const text = await evaluate(f).catch(() => '');
        if (/^[-+]?infinity$/.test(text.trim()) && !e.closed) return { value: null, closed: false, sign: text.trim().startsWith('-') ? -1 : 1 };
      }
      return { ...e, value: await simplify(e.value) };
    };
    return { lo: await end(r.lo), hi: await end(r.hi) };
  }

  /**
   * f = g for two functions defined by rules: the same start set, the same arrival
   * set, and the same value at every element of D_f (= D_g): the difference of
   * the rules simplifies to 0. False with a set that differs, or a number of D
   * where the values differ.
   */
  protected async decideFunctionEquality(prop: Term): Promise<Answer | null> {
    const negated = prop.t === 'op' && prop.op === 'not';
    const p = negated ? (prop as Extract<Term, { t: 'op' }>).args[0] : prop;
    if (p.t !== 'op' || p.op !== 'eq') return null;
    const named = (t: Term) => {
      // ƒ(A → B, x ↦ …) itself (f ∘ g once computed): its start set is its set of definition.
      if (isLambda(t)) return { name: show(t), value: t, domain: partsOf(t).start };
      const info = t.t === 'sym' ? this.kb.symbols.get(t.name) : undefined;
      return info?.value && isLambda(info.value) ? info : null;
    };
    const [F, G] = p.args.map(named);
    if (!F || !G) return null;
    const f = partsOf(F.value as Lambda), g = partsOf(G.value as Lambda);
    const steps: Proof[] = [];
    const rule = 'Equality of functions: f = g ⇔ the same start set, the same arrival set, and f(x) = g(x) for every x with an image';
    const done = (value: boolean | null): Answer => {
      if (value === null) return { value: 'Unknown' };
      const proved = value ? p : op('not', p);
      const answer: Answer = { value: value ? 'True' : 'False', proof: { prop: proved, kind: 'decider', label: rule, children: steps } };
      return negated ? { ...answer, value: value ? 'False' : 'True' } : answer;
    };
    for (const [what, a, b] of [['start sets', f.start, g.start], ['arrival sets', f.arrival, g.arrival], ['sets of definition', F.domain, G.domain]] as const) {
      if (!a || !b) return done(null);
      const same = await this.decideExpanded(op('eq', a, b));
      if (same.value === 'False') {
        steps.push({ prop: op('not', op('eq', a, b)), kind: 'decider', label: same.proof?.label ?? 'Computation on sets', children: [], text: `${what}: ${show(a)} ≠ ${show(b)}` });
        return done(false);
      }
      if (same.value !== 'True') return done(null);
      steps.push({ prop: op('eq', a, b), kind: 'decider', label: same.proof?.label ?? 'Computation on sets', children: [], text: `${what}: ${show(a)} = ${show(b)}` });
    }
    // Rules by pieces: compared on each part where a piece of f meets a piece of g.
    const pieced = (l: Lambda) => partsOf(l).body.t === 'op' && (partsOf(l).body as Extract<Term, { t: 'op' }>).op === 'pieces';
    if (pieced(F.value as Lambda) || pieced(G.value as Lambda)) {
      const compared = await this.comparePieces(F.name, F.value as Lambda, F.domain!, G.name, G.value as Lambda, G.domain!);
      if (!compared) return done(null);
      steps.push(...compared.steps);
      return done(compared.value);
    }
    // The rules on a common variable: their difference is 0, or a number of D tells them apart.
    const x = 'x';
    const ruleF = this.expandDefinitions(applyRule(F.value as Lambda, sym(`${x}__`)));
    const ruleG = this.expandDefinitions(applyRule(G.value as Lambda, sym(`${x}__`)));
    const shown = (t: Term) => show(replaceSymbols(t, new Map([[`${x}__`, sym(x)]])));
    if (await differenceIsZero(ruleF, ruleG).catch(() => false)) {
      steps.push({ prop: op('eq', ruleF, ruleG), kind: 'decider', label: 'Identity (Giac): the difference simplifies to 0', children: [], text: `${F.name}(${x}) = ${shown(ruleF)} = ${shown(ruleG)} = ${G.name}(${x})` });
      return done(true);
    }
    for (const candidate of [1n, 2n, -1n, 3n, -2n, 1n, 5n, 10n].map((k) => num(k)).concat([num(1n, 2n), num(-1n, 2n)])) {
      if ((await this.decideExpanded(op('in', candidate, F.domain!))).value !== 'True') continue;
      const at = (t: Term) => replaceSymbols(t, new Map([[`${x}__`, candidate]]));
      const differ = await this.decideExpanded(op('eq', at(ruleF), at(ruleG)));
      if (differ.value === 'False') {
        steps.push({ prop: op('not', op('eq', at(ruleF), at(ruleG))), kind: 'decider', label: 'Exact computation', children: [], text: `${F.name}(${show(candidate)}) = ${show(at(ruleF))} ≠ ${show(at(ruleG))} = ${G.name}(${show(candidate)})` });
        return done(false);
      }
    }
    return done(null);
  }

  /**
   * Two rules, one at least by pieces, on the same set of definition: wherever a
   * piece of f meets a piece of g, their rules must agree (the difference simplifies
   * to 0); otherwise a number of that part where they differ is a counterexample.
   */
  protected async comparePieces(nf: string, f: Lambda, df: Term, ng: string, g: Lambda, dg: Term): Promise<{ value: boolean; steps: Proof[] } | null> {
    const saved = this.kb.clone();
    let fresh = 'x_';
    while (this.kb.symbols.has(fresh)) fresh += '_';
    const X = sym(fresh);
    const pieces = async (l: Lambda, d: Term) => {
      const { x, body } = partsOf(l);
      const list = body.t === 'op' && body.op === 'pieces' ? this.pieceConditions(body.args) : [{ rule: body, condition: op('in', { t: 'var', name: x }, d), shown: '' }];
      const out: { rule: Term; set: Term; shown: string }[] = [];
      for (const p of list) {
        const at = (t: Term) => substituteVariable(t, x, X);
        const where = await this.conditionSet(at(p.condition), fresh);
        if (!where) return null;
        out.push({ rule: this.expandDefinitions(at(p.rule)), set: this.normalized(tidySet(op('inter', d, where))), shown: p.shown });
      }
      return out;
    };
    let pf, pg;
    try {
      this.declare(fresh, 'generic', null, null);
      await this.hypothesis(op('in', X, { t: 'set', name: 'R' }));
      pf = await pieces(f, df);
      pg = await pieces(g, dg);
    } finally {
      this.kb.restore(saved);
    }
    if (!pf || !pg) return null;
    const shownX = (t: Term) => show(replaceSymbols(t, new Map([[fresh, sym('x')]])));
    const steps: Proof[] = [];
    for (const a of pf) {
      for (const b of pg) {
        const common = finiteSet(this.normalized(op('inter', a.set, b.set))) ?? this.normalized(op('inter', a.set, b.set));
        if (common.t === 'op' && common.op === 'finite' && common.args.length === 0) continue;
        if (await differenceIsZero(a.rule, b.rule).catch(() => false)) {
          steps.push({ prop: op('eq', a.rule, b.rule), kind: 'decider', label: 'Identity (Giac): the difference simplifies to 0', children: [], text: `on ${show(common)}: ${nf}(x) = ${shownX(a.rule)}, ${ng}(x) = ${shownX(b.rule)}` });
          continue;
        }
        // Proved for an x of that part, from x ∈ part (|x| = -x for x < 0).
        const before = this.kb.clone();
        let proved = false;
        try {
          this.declare(fresh, 'generic', null, null);
          await this.hypothesis(op('in', X, common));
          proved = (await this.decideExpanded(op('eq', a.rule, b.rule))).value === 'True';
        } catch {
          proved = false;
        } finally {
          this.kb.restore(before);
        }
        if (proved) {
          steps.push({ prop: op('eq', a.rule, b.rule), kind: 'decider', label: `proved for x ∈ ${show(common)}`, children: [], text: `on ${show(common)}: ${nf}(x) = ${shownX(a.rule)} = ${shownX(b.rule)} = ${ng}(x)` });
          continue;
        }
        // A finite part: every point is checked. Otherwise a number of it where the values differ.
        const points = common.t === 'op' && common.op === 'finite' ? common.args : null;
        if (points) {
          let agree = true;
          for (const n of points) {
            const at = (t: Term) => replaceSymbols(t, new Map([[fresh, n]]));
            const same = await this.decideExpanded(op('eq', at(a.rule), at(b.rule)));
            if (same.value === 'False') {
              const [va, vb] = [await this.resolveRounding(fold(at(a.rule))), await this.resolveRounding(fold(at(b.rule)))];
              return { value: false, steps: [{ prop: op('not', op('eq', va, vb)), kind: 'decider', label: 'Exact computation', children: [], text: `${nf}(${show(n)}) = ${show(va)} ≠ ${show(vb)} = ${ng}(${show(n)})` }] };
            }
            if (same.value !== 'True') agree = false;
          }
          if (!agree) return null;
          steps.push({ prop: op('eq', a.rule, b.rule), kind: 'decider', label: 'Exact computation', children: [], text: `on ${show(common)}: ${nf}(x) = ${shownX(a.rule)} and ${ng}(x) = ${shownX(b.rule)} agree` });
          continue;
        }
        for (const n of samplesOf(common)) {
          if ((await this.decideExpanded(op('in', n, common))).value !== 'True') continue;
          const at = (t: Term) => replaceSymbols(t, new Map([[fresh, n]]));
          const differ = await this.decideExpanded(op('eq', at(a.rule), at(b.rule)));
          if (differ.value === 'False') {
            const [va, vb] = [await this.resolveRounding(fold(at(a.rule))), await this.resolveRounding(fold(at(b.rule)))];
            return { value: false, steps: [{ prop: op('not', op('eq', va, vb)), kind: 'decider', label: 'Exact computation', children: [], text: `${nf}(${show(n)}) = ${show(va)} ≠ ${show(vb)} = ${ng}(${show(n)})` }] };
          }
        }
        return null;
      }
    }
    return { value: true, steps };
  }

  /**
   * f ∈ 𝓕(A → B) or f ∈ 𝓕_A(A → B), for f defined by a rule: its start set is A,
   * its images are in B (arrival set included in B), and for a map, D_f = A.
   */
  protected async decideFunctionMembership(prop: Term): Promise<Answer | null> {
    const negated = prop.t === 'op' && prop.op === 'not';
    const p = negated ? (prop as Extract<Term, { t: 'op' }>).args[0] : prop;
    if (p.t !== 'op' || p.op !== 'in' || p.args[0].t !== 'sym') return null;
    const set = p.args[1];
    if (set.t !== 'op' || (set.op !== 'Fun' && set.op !== 'FA')) return null;
    const info = this.kb.symbols.get(p.args[0].name);
    if (!info?.value || !isLambda(info.value)) return null;
    const { start, arrival } = partsOf(info.value);
    const [A, B] = set.args.map((s) => this.expandDefinitions(s));
    const name = info.name;
    const at = formatRefs(this.kb.refStyle, [info.at]);
    const sameStart = await this.decideExpanded(op('eq', start, A));
    const inArrival = await this.decideExpanded(op('subseteq', arrival, B));
    const steps: Proof[] = [];
    let value: boolean | null = true;
    const why = (a: Answer, shown: Term): Proof => (a.proof ? { ...a.proof, prop: shown } : { prop: shown, kind: 'decider', label: 'Computation on sets', children: [] });
    if (sameStart.value === 'False') { value = false; steps.push(why(sameStart, op('not', op('eq', start, A)))); }
    else if (sameStart.value !== 'True') value = null;
    if (value !== false) {
      if (inArrival.value === 'False') { value = false; steps.push(why(inArrival, op('not', op('subseteq', arrival, B)))); }
      else if (inArrival.value !== 'True') value = null;
      else steps.push(why(inArrival, op('subseteq', arrival, B)));
    }
    if (value !== false && set.op === 'FA') {
      if (!info.domain) value = null;
      else {
        const whole = await this.decideExpanded(op('eq', info.domain, start));
        if (whole.value === 'False') {
          value = false;
          steps.push({ prop: op('not', op('eq', info.domain, start)), kind: 'decider', label: whole.proof?.label ?? 'Computation on sets', children: [], text: `D_${name} = ${show(info.domain)} ≠ ${show(start)}` });
        } else if (whole.value !== 'True') value = null;
        else steps.push({ prop: op('eq', info.domain, start), kind: 'decider', label: 'Computation on sets', children: [], text: `D_${name} = ${show(start)}` });
      }
    }
    if (value === null) return { value: 'Unknown' };
    const definition: Proof = { prop: op('eq', sym(name), info.value), kind: 'hyp', label: `definition, ${at}`, children: [], at: info.at };
    const rule = set.op === 'FA'
      ? 'Definition of a map: f ∈ 𝓕_A(A → B) ⇔ every element of A has an image in B'
      : 'Definition of a function: f ∈ 𝓕(A → B) ⇔ f goes from A to B';
    const proved = value ? p : op('not', p);
    const answer: Answer = { value: value ? 'True' : 'False', proof: { prop: proved, kind: 'decider', label: rule, children: [definition, ...steps] } };
    return negated ? { ...answer, value: value ? 'False' : 'True' } : answer;
  }

  /**
   * f(a) for f defined by pieces: op('select', f, a, piece(e1(a), c1(a)), …), the
   * pieces at a; the piece is chosen when its condition is decided (resolveRounding),
   * or the question is decided on each piece in turn (decideByPieces).
   */
  protected piecesAt(t: Term): Term {
    if (t.t !== 'op') return t;
    const args = t.args.map((a) => this.piecesAt(a));
    const u: Term = { t: 'op', op: t.op, args };
    if (t.op !== 'apply' || args[0].t !== 'sym' || args.length !== 2) return u;
    const info = this.kb.symbols.get(args[0].name);
    if (!info?.value || !isLambda(info.value)) return u;
    const { x, body } = partsOf(info.value);
    if (body.t !== 'op' || body.op !== 'pieces' || this.isSet(args[1])) return u;
    const at = (e: Term) => substituteVariable(e, x, args[1]);
    return op('select', { t: 'var', name: info.name }, args[1], ...body.args.map((p) => {
      const [e, c] = (p as Extract<Term, { t: 'op' }>).args;
      return op('piece', at(e), c.t === 'op' && c.op === 'otherwise' ? c : at(c));
    }));
  }

  /** The condition of each piece at a; "otherwise" is: none of the others. */
  protected pieceConditions(pieces: Term[]): { rule: Term; condition: Term; shown: string }[] {
    const conditions = pieces.map((p) => (p as Extract<Term, { t: 'op' }>).args[1]);
    // The opposite of a condition: x ≠ 0 gives x = 0, x < 0 gives x ≥ 0; others are negated as they stand.
    const FLIP: Record<string, string> = { lt: 'ge', le: 'gt', gt: 'le', ge: 'lt' };
    const opposite = (d: Term): Term => {
      if (d.t === 'op' && d.op === 'not') return d.args[0];
      if (d.t === 'op' && d.op === 'neq') return op('eq', d.args[0], d.args[1]);
      if (d.t === 'op' && FLIP[d.op]) return op(FLIP[d.op], d.args[0], d.args[1]);
      if (d.t === 'op' && d.op === 'eq') return op('not', d);
      return op('not', d);
    };
    return pieces.map((p, i) => {
      const [rule, c] = (p as Extract<Term, { t: 'op' }>).args;
      if (!(c.t === 'op' && c.op === 'otherwise')) return { rule, condition: c, shown: show(c) };
      const others = conditions.filter((_, j) => j !== i).map(opposite);
      return { rule, condition: others.length ? others.reduce((a, b) => op('and', a, b)) : op('eq', num(0n), num(0n)), shown: 'otherwise' };
    });
  }

  /** The piece of f at a number (or an object whose piece is known), or null if not decided. */
  protected async pieceAt(args: Term[]): Promise<{ rule: Term; condition: Term; shown: string } | null> {
    for (const piece of this.pieceConditions(args.slice(2))) {
      const holds = await this.decideExpanded(piece.condition);
      if (holds.value === 'True') return { rule: piece.rule, condition: piece.condition, shown: piece.shown === 'otherwise' ? 'no other piece applies' : piece.shown };
      if (holds.value !== 'False') return null;
    }
    return null;
  }

  /** "Definition of f by pieces, line 4" (f named), or "Definition by pieces" (ƒ(…) without a name). */
  protected piecesLabel(f: Term): string {
    const info = f.t === 'var' ? this.kb.symbols.get(f.name) : undefined;
    return info ? `Definition of ${info.name} by pieces, ${formatRefs(this.kb.refStyle, [info.at])}` : 'Definition by pieces';
  }

  /** A question about f(t), f by pieces, its piece not known: decided on each piece (each case). */
  protected async decideByPieces(p: Term): Promise<Answer | null> {
    let found: Extract<Term, { t: 'op' }> | null = null;
    const find = (t: Term): void => {
      if (found || t.t !== 'op') return;
      if (t.op === 'select') { found = t; return; }
      t.args.forEach(find);
    };
    find(p);
    if (!found) return null;
    const node = found as Extract<Term, { t: 'op' }>;
    const replace = (t: Term, by: Term): Term => (t === node ? by : t.t === 'op' ? { ...t, args: t.args.map((a) => replace(a, by)) } : t);
    const children: Proof[] = [];
    let value: 'True' | 'False' | null = null;
    for (const piece of this.pieceConditions(node.args.slice(2))) {
      const saved = this.kb.clone();
      try {
        try {
          assertFact(this.kb, piece.condition, { prop: piece.condition, kind: 'hyp', label: 'case', children: [] });
        } catch (e) {
          if (e instanceof Contradiction) {
            children.push({ prop: piece.condition, kind: 'decider', label: 'impossible here', children: [], text: `case ${piece.shown}` });
            continue;
          }
          throw e;
        }
        const q = replace(p, piece.rule);
        const a = await this.decideExpanded(q);
        if ((a.value !== 'True' && a.value !== 'False') || (value && a.value !== value)) return null;
        value = a.value;
        const shown = a.value === 'True' ? q : negationOf(q);
        children.push({ ...(a.proof ?? { kind: 'decider', label: 'Exact computation', children: [] }), prop: shown, text: `case ${piece.shown === 'otherwise' ? `otherwise (${show(piece.condition)})` : piece.shown}: ${show(node)} = ${show(piece.rule)}, and ${show(shown)}` } as Proof);
      } finally {
        this.kb.restore(saved);
      }
    }
    if (!value) return null;
    const proved = value === 'True' ? p : negationOf(p);
    return { value, proof: { prop: proved, kind: 'decider', label: `Reasoning by cases: ${this.piecesLabel(node.args[0]).replace('Definition of ', 'the pieces of ').replace(' by pieces', '')}`, children } };
  }

  /**
   * solve with f(x), f by pieces: each piece solved on the x where its condition
   * holds, the solutions joined. Null if no piece of f depends on the unknown.
   */
  protected async solveByPieces(p: Term, shown: Term, x: string): Promise<Solutions | null> {
    let found: Extract<Term, { t: 'op' }> | null = null;
    const find = (t: Term): void => {
      if (found || t.t !== 'op') return;
      if (t.op === 'select' && symbolsOf(t.args[1]).has(x)) { found = t; return; }
      t.args.forEach(find);
    };
    find(p);
    if (!found) return null;
    const node = found as Extract<Term, { t: 'op' }>;
    const replace = (t: Term, by: Term): Term => (t === node ? by : t.t === 'op' ? { ...t, args: t.args.map((a) => replace(a, by)) } : t);
    const parts: Term[] = [];
    const steps: Proof[] = [];
    for (const piece of this.pieceConditions(node.args.slice(2))) {
      const where = await this.conditionSet(piece.condition, x);
      if (!where) throw new S4MError(`solve: the condition ${show(piece.condition)} could not be solved`);
      const sub = await this.solutions(replace(p, piece.rule), x, true);
      const kept = this.normalized(tidySet(op('inter', sub.set, where)));
      const listed = finiteSet(kept) ?? kept;
      steps.push({ prop: op('in', sym(x), listed), kind: 'decider', label: sub.proof.label, children: sub.proof.children, text: `case ${piece.shown} (${x} ∈ ${show(where)}): ${show(replace(p, piece.rule))} ⇔ ${x} ∈ ${show(sub.set)}, kept: ${show(listed)}` });
      parts.push(listed);
    }
    const union = parts.reduce((a, b) => op('union', a, b));
    const set = finiteSet(union) ?? this.normalized(union);
    return { set, proof: { prop: op('in', sym(x), set), kind: 'decider', label: `Solutions of ${show(shown)}, piece by piece`, children: steps, text: `${x} ∈ ${show(set)}` } };
  }

  /**
   * D_f and Im_f for a rule by pieces: the set of each condition (in the start set);
   * pieces that overlap must agree there, which must be proved (the rules have a
   * difference that simplifies to 0, or agree at each point of a finite overlap);
   * then D_f and Im_f are the unions over the pieces.
   */
  protected async analyseRule(x: string, rule: Term, start: Term, exact: Term | null, largest: Term): Promise<{ domain: Term | null; image: Term | null }> {
    if (rule.t !== 'op' || rule.op !== 'pieces') return this.analyse(x, rule, start, exact, largest);
    const saved = this.kb.clone();
    let fresh = `${x}_`;
    while (this.kb.symbols.has(fresh)) fresh += '_';
    const asObject = (t: Term): Term => substituteVariable(t, x, sym(fresh));
    const asVariable = (t: Term): Term => (t.t === 'sym' && t.name === fresh ? { t: 'var', name: x } : t.t === 'op' ? { ...t, args: t.args.map(asVariable) } : t);
    const pieces = this.pieceConditions(rule.args.map((p) => {
      const [e, c] = (p as Extract<Term, { t: 'op' }>).args;
      return op('piece', e, c.t === 'op' && c.op === 'otherwise' ? c : c);
    }));
    const sets: Term[] = [];
    try {
      this.declare(fresh, 'generic', null, null);
      await this.hypothesis(op('in', sym(fresh), isRealSet(start) ? { t: 'set', name: 'R' } : { t: 'set', name: 'C' }));
      for (const piece of pieces) {
        const where = await this.conditionSet(asObject(piece.condition), fresh);
        if (!where) throw new S4MError(`the condition ${show(asObject(piece.condition)).split(fresh).join(x)} could not be solved`);
        sets.push(this.normalized(tidySet(op('inter', start, where))));
      }
    } finally {
      this.kb.restore(saved);
    }
    // Overlaps: the values must agree, and be proved to.
    const empty = (s: Term) => s.t === 'op' && s.op === 'finite' && s.args.length === 0;
    for (let i = 0; i < pieces.length; i++) {
      for (let j = i + 1; j < pieces.length; j++) {
        const common = finiteSet(this.normalized(op('inter', sets[i], sets[j]))) ?? this.normalized(op('inter', sets[i], sets[j]));
        if (empty(common)) continue;
        const [ri, rj] = [asObject(pieces[i].rule), asObject(pieces[j].rule)];
        if (await differenceIsZero(ri, rj).catch(() => false)) continue;
        const points = common.t === 'op' && common.op === 'finite' ? common.args : null;
        if (points) {
          let agree = true;
          for (const a of points) {
            const at = (t: Term) => replaceSymbols(t, new Map([[fresh, a]]));
            // A piece may have no value there (1/x at 0): the values differ if the other one has one.
            const defined = async (t: Term) => { try { await this.checkDomains(t); return true; } catch { return false; } };
            const [di, dj] = [await defined(at(ri)), await defined(at(rj))];
            if (!di && !dj) continue; // no value on either side: no image there
            if (!di || !dj) {
              const [has, hasNot] = di ? [at(ri), at(rj)] : [at(rj), at(ri)];
              throw new S4MError(`the pieces overlap on ${show(common)} with different values: at ${show(a)}, one piece gives ${show(fold(has))}, the other ${show(hasNot)}, which is not defined`);
            }
            const same = await this.decideExpanded(op('eq', at(ri), at(rj)));
            if (same.value === 'False') {
              throw new S4MError(`the pieces overlap on ${show(common)} with different values: at ${show(a)}, ${show(at(ri))} ≠ ${show(at(rj))}`);
            }
            if (same.value !== 'True') agree = false;
          }
          if (agree) continue;
        }
        throw new S4MError(`the pieces overlap on ${show(common)}, and the engine cannot make sure that their values agree there`);
      }
    }
    void asVariable;
    const domains: Term[] = [], images: (Term | null)[] = [];
    for (const [i, piece] of pieces.entries()) {
      if (empty(sets[i])) continue;
      const part = await this.analyse(x, piece.rule, sets[i], exact, largest);
      if (!part.domain) return { domain: null, image: null };
      domains.push(part.domain);
      images.push(part.image);
    }
    if (!domains.length) return { domain: op('finite'), image: op('finite') };
    const union = (ts: Term[]) => ts.reduce((a, b) => op('union', a, b));
    const domain = finiteSet(union(domains)) ?? this.normalized(union(domains));
    const image = images.every((i) => i) ? finiteSet(union(images as Term[])) ?? this.normalized(union(images as Term[])) : null;
    return { domain, image };
  }

}
