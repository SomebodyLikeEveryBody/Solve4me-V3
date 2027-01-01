/*
 * Executes S4M statements one by one, top to bottom, like a script.
 * Each statement is atomic: if it fails, the context is left unchanged.
 */
import { algebraicValue, powersOfE, termFromGiac, expandPolynomial, differenceIsZero, evaluate, factorOver } from '../cas/giac';
import { parseStatement, type Statement } from '../syntax/parse';
import { formatRefs, type Proof } from './kb';
import { isLinearInObjects, projectOn } from './linear';
import { isIntegral } from './lattice';
import { normalizeRealSet } from './setcompare';
import { assertFact, Contradiction, decideProp, makeTheorem, type Answer } from './prover';
import { canonical, decimalsAsWritten, fold, isPolynomial, key, num, op, replaceSymbols, show, sym, symbolsOf, type Term } from './terms';
import { decide as decideExactly, finiteSet } from './deciders';
import { enclose } from './intervals';
import { REALS, searchWitnesses } from './witness';
import { conditionsOf, isAuto, isLambda, partsOf } from './functions';
import { approximationOf, solve, SolveError, type Solutions } from './solve';
import { S4MError } from './errors';
import { KIND_LABEL, isRealSet, listOf, readable, containsRounding, hasDecimals, explain, explainContradiction, formatAnswer, isProduct, negationOf, proofMentions, renderProof } from './engine-helpers';
import { TABLE_MARK, VariationsEngine } from './engine-variations';
import { tableText } from './variations-table';

export { S4MError } from './errors';
export { renderProof } from './engine-helpers';

export class Engine extends VariationsEngine {
  /** Loads a theorem base written in S4M syntax (trusted, not admitted). */
  loadTheorems(source: string): void {
    for (const raw of source.split('\n')) {
      const st = parseStatement(raw);
      if (st.kind === 'empty') continue;
      if (st.kind !== 'theorem') throw new Error(`Theorem base: only "Theorem" statements are allowed (${raw})`);
      // In the base, every theorem has a name in words: it is what proofs show.
      if (!st.title) throw new Error(`Theorem base: ${st.name} needs a name, e.g. Theorem ${st.name} "Name in words": …`);
      this.kb.theorems.push(makeTheorem(st.name, st.title, st.vars, st.body, st.forward, false));
    }
  }

  /**
   * Runs one line; returns the text to print. Throws S4MError for user errors.
   * `line`: its line in a script file, used in messages when references are 'line'.
   */
  async run(source: string, line?: number): Promise<string> {
    const st = parseStatement(source);
    if (st.kind === 'empty') return '';
    this.lastTable = null;
    this.lastGraph = null;
    this.count++;
    this.at = this.kb.refStyle === 'line' && line !== undefined ? line : this.count;
    const snapshot = this.kb.clone();
    try {
      return await this.execute(st);
    } catch (e) {
      this.kb.restore(snapshot); // atomicity
      if (e instanceof Contradiction) throw new S4MError(explainContradiction(e));
      if (e instanceof Error) throw new S4MError(e.message);
      throw e;
    }
  }

  protected async execute(given: Statement): Promise<string> {
    const numbers = this.withNumberProducts(given);
    // A limit or a derivative asked alone: its value with its justification.
    if (numbers.kind === 'eval') {
      const shown = await this.showAnalysis(this.primed(numbers.expr) ?? numbers.expr);
      if (shown) return shown;
    }
    // Limits and derivatives inside a statement: replaced by their values, justified below the answer.
    const analysis: Proof[] = [];
    const st = await this.withAnalysis(numbers, analysis);
    const where = (text: string) => (analysis.length ? `${text}\nwhere:\n${analysis.map(renderProof).join('\n')}` : text);
    switch (st.kind) {
      case 'let-in': {
        for (const n of st.names) this.declare(n, 'generic', null, null);
        this.checkDeclared(st.set);
        const set = this.resolveOperators(st.set); // ℝ - {1} is shown and used as ℝ ∖ {1}
        for (const n of st.names) await this.hypothesis(op(st.rel, sym(n), set));
        if (st.cond) {
          this.checkDeclared(st.cond);
          await this.hypothesis(st.cond);
        }
        // Echo: the declaration as the engine understood it, in mathematical notation.
        return `Let ${st.names.join(', ')} ${{ in: '∈', subseteq: '⊆', subsetneq: '⊊' }[st.rel]} ${show(set)}${st.cond ? ` such that ${show(st.cond)}` : ''}`;
      }
      case 'let-sort':
        this.declare(st.name, 'generic', st.sort, null);
        return `Let ${st.name} : ${st.sort}`;
      case 'let-def': {
        this.checkDeclared(st.value);
        if (isLambda(st.value)) return this.defineFunction(st.name, st.value);
        if (st.value.t === 'op' && st.value.op === 'restrict') return this.defineFunction(st.name, this.restricted(st.value));
        await this.checkApplications(st.value);
        // ℝ - {1} is ℝ ∖ {1}; ℝ + 1 is refused.
        let value = this.resolveOperators(st.value);
        let shownAs: string | undefined;
        if (containsRounding(st.value) || containsRounding(this.expandDefinitions(st.value))) {
          // approx / round / floor / ceil are computed now: d := approx(π) is the decimal 3.141592654, not π.
          const e = this.expandDefinitions(st.value);
          await this.checkDomains(e);
          const r = await this.resolveRounding(e);
          if (!containsRounding(r)) {
            value = r;
            shownAs = await this.decimalText(e, r); // shown as a decimal, not as 1570796327/500000000
          }
        }
        this.declare(st.name, 'defined', null, value);
        if (shownAs) this.kb.symbols.get(st.name)!.shownAs = shownAs;
        return `Let ${st.name} := ${shownAs ?? show(value)}`; // the value actually kept (2*3 + 1/2 → 13/2)
      }
      case 'assume':
        this.checkDeclared(st.prop);
        await this.hypothesis(st.prop);
        return `Assume ${show(st.prop)}`;
      case 'theorem':
        this.kb.theorems.push(makeTheorem(st.name, st.title ?? st.name, st.vars, st.body, st.forward, true));
        return `Theorem ${st.name}${st.title ? ` "${st.title}"` : ''} admitted (not proved).`;
      case 'unset':
        return this.unset(st.name);
      case 'query': {
        const a = this.withInfinity(st.prop) ?? (await this.monotonicity(st.prop)) ?? (await this.functionQuestion(st.prop)) ?? (await this.decide(st.prop));
        return formatAnswer(a);
      }
      case 'why': {
        const infinite = this.withInfinity(st.prop) ?? (await this.monotonicity(st.prop)) ?? (await this.functionQuestion(st.prop));
        if (infinite) return where(explain(infinite));
        const a = await this.decide(st.prop);
        // Show the question as the user wrote it: x > 0 rather than the internal 0 < x,
        // 2*a = 84 rather than 84 = 84 once a's definition is expanded.
        const asProved = canonical(await this.resolveRounding(this.expandDefinitions(st.prop)));
        const written = this.resolveOperators(st.prop); // E - {0} is shown E ∖ {0}
        if (a.proof && key(a.proof.prop) === key(asProved)) a.proof = { ...a.proof, prop: written };
        // A "False" is explained by the proof of the negation, which is what is stated: x ≤ 1 for x > 1.
        if (a.value === 'False' && a.proof) a.proof = { ...a.proof, prop: negationOf(written), text: undefined };
        return where(explain(a, a.value === 'Independent' ? this.hypothesesOn(st.prop) : undefined));
      }
      case 'about':
        return await this.about(st.name, st.all);
      case 'eval': {
        this.checkDeclared(st.expr);
        await this.checkApplications(st.expr);
        const e = this.expandDefinitions(st.expr);
        await this.checkDomains(e);
        const value = await this.resolveRounding(e);
        // An object defined by a rounding keeps its decimal form: d → 3.141592654.
        const shown = st.expr.t === 'sym' ? this.kb.symbols.get(st.expr.name)?.shownAs : undefined;
        if (shown) return shown;
        // A rounding at top level is shown with its decimals: round(√2, 3) → 1.414.
        const decimal = await this.decimalText(e, value);
        if (decimal) return decimal;
        // A rounding of a generic value (round(x, 2) with x ∈ ℝ) cannot be computed: shown as is.
        if (containsRounding(value)) return show(value);
        // A function is shown with its sets and its rule, as defined.
        if (isLambda(value)) {
          const own = st.expr.t === 'sym' ? this.kb.symbols.get(st.expr.name)?.value : undefined;
          return show(own && isLambda(own) ? own : value);
        }
        // A set is shown as it stands, each element simplified: {1 + 1, 3} → {2, 3}.
        // A finite set of numbers is computed: [0, 3[ ∩ ℕ → {0, 1, 2}.
        if (this.isSet(value)) return show(finiteSet(value) ?? (await this.simplifyElements(value)));
        // Exact arithmetic on rationals is done here; anything else goes to Giac.
        if (value.t === 'num') return show(value);
        const text = await evaluate(value);
        // A complex number in its algebraic form a + b·ⅈ: 1 + 2ⅈ, -1/2 + ⅈ√3/2.
        if (text.includes('ⅈ') && !symbolsOf(value).size) {
          const algebraic = await algebraicValue(value);
          if (algebraic !== value) return show(decimalsAsWritten(algebraic, hasDecimals(st.expr)));
        }
        // Numbers written with decimals give a decimal result when it is one: 0.1 + 0.2 → 0.3.
        if (hasDecimals(st.expr)) {
          const back = termFromGiac(text);
          if (back && back.t === 'num') return show(decimalsAsWritten(back, true));
        }
        return powersOfE(text);
      }
      case 'solve': {
        this.checkDeclared(st.prop);
        const { set, proof } = await this.solutions(st.prop, st.unknown);
        const [first, ...rest] = renderProof(proof).split('\n');
        // Irrational solutions: their decimal values too, to see the orders of magnitude.
        const approx = await approximationOf(set);
        return [first, ...(approx ? [`    ${approx}`] : []), ...rest].join('\n');
      }
      case 'nsolve': {
        this.checkDeclared(st.prop);
        const digits = st.digits ? this.positiveInteger(st.digits, 'nsolve: number of significant digits', 1) : 10;
        return renderProof((await this.solutions(st.prop, st.unknown, false, digits)).proof);
      }
      case 'factor':
        if (st.field !== 'Q' && st.field !== 'R' && st.field !== 'C') throw new S4MError('factor: field ℚ, ℝ or ℂ expected');
        return factorOver(st.expr, st.field);
      case 'empty':
        return '';
    }
  }

  // ---------------------------------------------------------------- helpers

  /** The statement with its limits and derivatives computed (see resolveAnalysis). */
  private async withAnalysis(st: Statement, steps: Proof[]): Promise<Statement> {
    const has = (t: Term): boolean => (t.t === 'sym' ? this.primed(t) !== null : t.t === 'op' && (['lim', 'limf', 'deriv', 'pderiv', 'fmax', 'fmin', 'variations', 'graph', 'asymptotes'].includes(t.op) || t.args.some(has)));
    const p = async (t: Term) => (has(t) ? this.resolveAnalysis(t, steps) : t);
    switch (st.kind) {
      case 'let-def': return { ...st, value: this.derivedValue(await p(st.value)) };
      case 'let-in': return { ...st, set: await p(st.set), cond: st.cond ? await p(st.cond) : null };
      case 'assume': case 'why': case 'query': case 'solve': case 'nsolve': return { ...st, prop: await p(st.prop) };
      case 'factor': case 'eval': return { ...st, expr: await p(st.expr) };
      default: return st;
    }
  }

  /**
   * A comparison with ±∞ (a limit that is infinite): decided at once, +∞ being
   * above every number and -∞ below. Null when the question has no ∞.
   */
  private withInfinity(prop: Term): Answer | null {
    const sign = (t: Term): number | null => (t.t === 'op' && t.op === 'inf' ? 1 : t.t === 'op' && t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf' ? -1 : null);
    if (prop.t !== 'op' || !['eq', 'neq', 'lt', 'le', 'gt', 'ge'].includes(prop.op)) return null;
    const [a, b] = prop.args;
    const [sa, sb] = [sign(a), sign(b)];
    if (sa === null && sb === null) return null;
    if ((sa === null && symbolsOf(a).size) || (sb === null && symbolsOf(b).size)) return null;
    // Compare: ±∞ against ±∞ or a number.
    const order = sa !== null && sb !== null ? Math.sign(sa - sb) : sa !== null ? sa : -(sb as number);
    const holds = { eq: order === 0, neq: order !== 0, lt: order < 0, le: order <= 0, gt: order > 0, ge: order >= 0 }[prop.op as 'eq'];
    const proved = holds ? prop : negationOf(prop);
    return { value: holds ? 'True' : 'False', proof: { prop: proved, kind: 'decider', label: '+∞ is above every real number, -∞ below', children: [] } };
  }

  /** The statement with x(x + 1) read as x·(x + 1) wherever x is a number. */
  private withNumberProducts(st: Statement): Statement {
    const p = (t: Term) => fold(this.numberProducts(t));
    switch (st.kind) {
      case 'let-def': return { ...st, value: p(st.value) };
      case 'let-in': return { ...st, set: p(st.set), cond: st.cond ? p(st.cond) : null };
      case 'assume': case 'why': case 'query': case 'solve': return { ...st, prop: p(st.prop) };
      case 'nsolve': return { ...st, prop: p(st.prop) };
      case 'factor': case 'eval': return { ...st, expr: p(st.expr) };
      default: return st;
    }
  }

  protected async hypothesis(prop: Term): Promise<void> {
    await this.checkApplications(prop);
    const e = this.expandDefinitions(prop);
    const p = containsRounding(e) ? await this.resolveRounding(e) : e;
    this.kb.hyps.push({ prop: p, at: this.at, written: prop });
    const label = `hypothesis, ${formatRefs(this.kb.refStyle, [this.at])}`;
    // With a := 42, "Assume a > b" is kept as 42 > b: the proof records that a's definition was used.
    const proof: Proof = { prop: p, kind: 'hyp', label, children: this.definitionsUsed(prop), at: this.at };
    assertFact(this.kb, p, proof);
    // Each part of a conjunction: x ∈ ℝ such that x² - 1 ≠ 0 ∧ …
    const parts = (t: Term): Term[] => (t.t === 'op' && t.op === 'and' ? t.args.flatMap(parts) : [t]);
    for (const part of parts(p)) {
      await this.factorHypothesis(part, { ...proof, prop: part });
      await this.solveHypothesis(part, { ...proof, prop: part });
      await this.separateHypothesis(part);
    }
  }

  /**
   * A polynomial relation on several objects: for each object x whose terms are
   * apart from the others' (x² + y² < 1, not x·y < 1), the relation on x alone
   * that follows from it (x² < 1, as y² ≥ 0) is decided; if true, it is added
   * as a fact and solved like a hypothesis on one object (x ∈ ]-1, 1[).
   */
  protected async separateHypothesis(p: Term): Promise<void> {
    if (p.t !== 'op' || !['eq', 'lt', 'le', 'gt', 'ge'].includes(p.op)) return;
    const objects = [...symbolsOf(p)];
    if (objects.length < 2 || objects.some((o) => this.kb.symbols.get(o)?.kind !== 'generic')) return;
    const d = op('sub', p.args[0], p.args[1]);
    if (!isPolynomial(d)) return;
    const expanded = await expandPolynomial(d);
    if (!expanded) return;
    // The monomials, each with its sign: x^2 + y^2 - 1 → x^2, y^2, -1.
    const terms: Term[] = [];
    const walk = (t: Term, negative: boolean): void => {
      if (t.t === 'op' && (t.op === 'add' || t.op === 'sub')) {
        walk(t.args[0], negative);
        walk(t.args[1], t.op === 'sub' ? !negative : negative);
      } else if (t.t === 'op' && t.op === 'neg') walk(t.args[0], !negative);
      else terms.push(negative ? op('neg', t) : t);
    };
    walk(expanded, false);
    const sum = (ts: Term[]): Term => ts.reduce((a, b) => (b.t === 'op' && b.op === 'neg' ? op('sub', a, b.args[0]) : op('add', a, b)));
    for (const x of objects) {
      const own = terms.filter((t) => symbolsOf(t).has(x));
      if (own.some((t) => symbolsOf(t).size > 1)) continue; // x·y: not apart
      const constant = terms.filter((t) => symbolsOf(t).size === 0);
      // x^2 - 1 < 0 is written x^2 < 1.
      const right = constant.length ? fold(op('neg', sum(constant))) : num(0n);
      const left = sum(own);
      const candidates = p.op === 'eq' ? [op('le', left, right), op('ge', left, right)] : [op(p.op, left, right)];
      for (const q of candidates) {
        const a = await this.decideExpanded(q);
        if (a.value !== 'True' || !a.proof) continue;
        try {
          assertFact(this.kb, q, { ...a.proof, prop: q });
        } catch {
          continue;
        }
        await this.solveHypothesis(q, { ...a.proof, prop: q });
      }
    }
  }

  /**
   * A non-linear polynomial equation or inequality on one object, as a
   * hypothesis: its solutions are added as a fact, for reasoning by cases.
   * x² = 1 gives x ∈ {-1, 1}; z² > 4 gives z ∈ ]-∞, -2[ ∪ ]2, +∞[.
   */
  protected async solveHypothesis(p: Term, proof: Proof): Promise<void> {
    if (p.t !== 'op' || !['eq', 'lt', 'le', 'gt', 'ge'].includes(p.op)) return;
    const objects = [...symbolsOf(p)];
    if (objects.length !== 1 || this.kb.symbols.get(objects[0])?.kind !== 'generic') return;
    const d = op('sub', p.args[0], p.args[1]);
    // sin, cos, tan of the object: solved too (sin(x) = 1/2 with x ∈ [0, π] gives x ∈ {π/6, 5π/6}).
    const trig = (t: Term): boolean => t.t === 'op' && (['fn:sin', 'fn:cos', 'fn:tan'].includes(t.op) || t.args.some(trig));
    if (!trig(d) && (!isPolynomial(d) || !(await this.nonLinear(d)))) return;
    let found: Solutions;
    try {
      found = await this.solutions(p, objects[0], true);
    } catch {
      return; // not solved exactly: nothing added
    }
    const fact = op('in', sym(objects[0]), found.set);
    const children = [proof, ...found.proof.children.filter((c) => !c.label.startsWith('Rearranged'))];
    try {
      assertFact(this.kb, fact, { prop: fact, kind: 'decider', label: found.proof.label ?? 'Solutions', children });
    } catch {
      // A contradiction is reported by the consistency check of the statement.
    }
  }

  /** Whether a polynomial has a degree of at least 2 (x² - 1, x·y); a linear one needs no solving. */
  protected async nonLinear(d: Term): Promise<boolean> {
    const has = (t: Term): boolean => t.t === 'op' && (t.op === 'pow' || (t.op === 'mul' && t.args.filter((a) => symbolsOf(a).size > 0).length > 1) || t.args.some(has));
    return has(d);
  }

  /**
   * solve: the unknown is the only object of the proposition, or the one named
   * after "for"; it must be declared. `expanded`: the proposition already has its
   * definitions replaced (solve(…) used as a value).
   */
  protected async solutions(prop: Term, unknown: string | null, expanded = false, digits?: number): Promise<Solutions> {
    if (!expanded) await this.checkApplications(prop);
    // A function defined by a rule is not an unknown: solve f(t) = 7 is about t.
    const objects = [...symbolsOf(prop)].filter((n) => !isLambda(this.kb.symbols.get(n)?.value ?? num(0n)));
    const x = unknown ?? (objects.length === 1 ? objects[0] : null);
    if (!x) {
      throw new S4MError(objects.length
        ? `solve: several objects (${objects.join(', ')}): say which one is the unknown, e.g. solve … for ${objects[0]}`
        : 'solve: the equation has no unknown');
    }
    const info = this.kb.symbols.get(x);
    if (!info) throw new S4MError(`${x} is not declared`);
    const value = info.kind === 'defined' && info.value ? this.expandDefinitions(info.value) : null;
    // Definitions are replaced, except the unknown's own: x := 42 is tested as a value.
    const p = expanded ? prop : this.expandDefinitions(prop);
    const byPieces = await this.solveByPieces(p, prop, x);
    if (byPieces) return expanded ? byPieces : this.withRuleStep(byPieces, prop, p);
    try {
      const found = await solve({ kb: this.kb, decide: (q) => this.decideExpanded(q) }, p, prop, x, value, digits);
      return expanded ? found : this.withRuleStep(found, prop, p);
    } catch (e) {
      if (e instanceof SolveError) throw new S4MError(e.message);
      throw e;
    }
  }

  protected async decide(prop: Term): Promise<Answer> {
    this.checkDeclared(prop);
    const asFunction = (await this.decideFunctionMembership(prop)) ?? (await this.decideFunctionEquality(prop));
    if (asFunction) return asFunction;
    await this.checkApplications(prop);
    const expanded = this.expandDefinitions(prop);
    const answer = this.withDefinitions(await this.decideExpanded(expanded), prop);
    return this.withRules(answer, prop, expanded);
  }

  /**
   * A question about f(t), f defined by a rule, is decided on the rule at t:
   * the proof starts with that step. u(t) > 0 [Definition of u: u(x) = 1/x],
   * above 1/t > 0 and its own proof.
   */
  protected withRules(answer: Answer, prop: Term, expanded: Term): Answer {
    if (!answer.proof) return answer;
    const rules = this.rulesUsed(prop);
    if (rules.length === 0) return answer;
    const label = rules.join('; ');
    const value = answer.value;
    const shown = value === 'False' ? op('not', prop) : prop;
    const inner = value === 'False' ? op('not', expanded) : expanded;
    return { ...answer, proof: { prop: shown, kind: 'decider', label, children: [{ ...answer.proof, prop: inner }] } };
  }

  /** Decides a proposition whose definitions are already replaced: every step, Giac included. */
  protected async decideExpanded(e: Term): Promise<Answer> {
    let p = e;
    // Same rule as for evaluation: no question about 1/x unless x ≠ 0 is proved.
    // It also keeps the algebra step below sound ((x²-1)/(x-1) = x+1 only for x ≠ 1).
    await this.checkDomains(p);
    const outer = this.notes;
    this.notes = [];
    p = await this.resolveRounding(p); // round(π, 2) > 3 is decided on 157/50 > 3
    const notes = this.notes;
    this.notes = outer;
    const answer0 = await this.decideResolved(p);
    // The sets computed on the way (ℤ ∩ πℤ = {0}) are steps of the proof.
    if (notes.length && answer0.proof) {
      // The computation alone settles it (ℤ ∩ πℤ = {0}): that step is the proof.
      const trivial = (answer0.proof.label === 'Identity' || answer0.proof.label === 'Exact computation') && answer0.proof.children.length === 0;
      if (trivial && notes.length === 1) answer0.proof = { ...notes[0], prop: e };
      else answer0.proof = { ...answer0.proof, children: [...notes, ...answer0.proof.children] };
    }
    return answer0;
  }

  /** A question with its computed values resolved. */
  protected async decideResolved(p: Term): Promise<Answer> {
    const byPieces = await this.decideByPieces(p);
    if (byPieces) return byPieces;
    const affine = (await this.decideSetofMembership(p)) ?? (await this.decideBuilderMembership(p)) ?? (await this.decideScaledMembership(p)) ?? (await this.decideNonReal(p));
    if (affine) return affine;
    let answer = decideProp(this.kb, p);
    if (answer.value === 'Unknown') answer = (await this.decideLattices(p)) ?? answer;
    if (answer.value === 'Unknown') answer = (await this.decideByAlgebra(p)) ?? answer;
    if (answer.value === 'Unknown') answer = (await this.decideByFactoring(p)) ?? answer;
    if (answer.value === 'Unknown') answer = (await this.decideByExamples(p)) ?? answer;
    return answer;
  }

  /**
   * The hypotheses on the objects of a question, and on the objects they are
   * linked to (x < y brings in what is known about y): what an Independent
   * answer leaves open.
   */
  private hypothesesOn(prop: Term): { objects: string[]; lines: string[] } {
    const generic = (n: string) => this.kb.symbols.get(n)?.kind === 'generic';
    const objects = [...symbolsOf(this.expandDefinitions(prop))].filter(generic);
    const involved = new Set(objects);
    const chosen = new Set<number>();
    for (let grew = true; grew; ) {
      grew = false;
      this.kb.hyps.forEach((h, i) => {
        if (chosen.has(i) || ![...symbolsOf(h.prop)].some((s) => involved.has(s))) return;
        chosen.add(i);
        for (const s of symbolsOf(h.prop)) if (generic(s)) involved.add(s);
        grew = true;
      });
    }
    const lines = this.kb.hyps.filter((_, i) => chosen.has(i)).map((h) => this.hypothesisLine(h));
    // Every object the hypotheses bring in, in the order of declaration.
    const order = (n: string) => this.kb.symbols.get(n)?.order ?? 0;
    return { objects: [...involved].sort((a, b) => order(a) - order(b)), lines };
  }

  /** x > 0   [hypothesis, statement 3], as the user wrote it. */
  private hypothesisLine(h: { prop: Term; at: number; written?: Term }): string {
    return `${show(readable(h.written ?? h.prop))}   [hypothesis, ${formatRefs(this.kb.refStyle, [h.at])}]`;
  }

  /**
   * about x: its declaration or definition, then every hypothesis that mentions
   * it, in order; with `all`, the facts the engine deduced about it too.
   */
  private async about(name: string, all: boolean): Promise<string> {
    const info = this.kb.symbols.get(name);
    if (!info) throw new S4MError(`${name} is not declared`);
    const at = formatRefs(this.kb.refStyle, [info.at]);
    const lines: string[] = [];
    if (info.sort) lines.push(`${name} : ${info.sort}   [declaration, ${at}]`);
    if (info.kind === 'defined' && info.value) {
      const value = info.shownAs ?? show(info.value);
      lines.push(`${name} := ${value}   [definition, ${at}]`);
      if (isLambda(info.value)) {
        // Src and Tgt when they say more than D and Im.
        const { start, arrival } = partsOf(info.value);
        if (info.domain && !isAuto(start) && key(start) !== key(info.domain)) lines.push(`Src_${name} = ${show(start)}`);
        if (info.domain) lines.push(`D_${name} = ${show(info.domain)}`);
        if (!isAuto(arrival) && (!info.image || key(arrival) !== key(info.image))) lines.push(`Tgt_${name} = ${show(arrival)}`);
        lines.push(`Im_${name} = ${info.image ? show(info.image) : 'not computed'}`);
      }
    }
    const mentions = (h: { prop: Term; written?: Term }) => symbolsOf(h.written ?? h.prop).has(name) || symbolsOf(h.prop).has(name);
    const hyps = this.kb.hyps.filter(mentions);
    for (const h of hyps) {
      const others = [...symbolsOf(h.written ?? h.prop)].filter((s) => s !== name && this.kb.symbols.has(s));
      lines.push(this.hypothesisLine(h) + (others.length ? `   (also about ${listOf(others)})` : ''));
    }
    if (!lines.length) lines.push(`${name}: declared at ${at}, nothing else is known`);
    if (!all) return lines.join('\n');
    const possible = await this.possibleValues(name);
    if (possible) lines.push(possible);
    // A function: its study (parity, derivative, variations, extrema, bounds).
    if (info.kind === 'defined' && info.value && isLambda(info.value)) {
      const study = await this.studyLines(name, !info.image);
      // An image found by the table takes the place of "not computed".
      const image = study.find((l) => l.startsWith(`Im_${name} = `));
      const missing = lines.indexOf(`Im_${name} = not computed`);
      if (image && missing >= 0) lines[missing] = image;
      lines.push(...study.filter((l) => l !== image));
    }
    // The facts deduced: those that mention x and are not hypotheses themselves.
    const stated = new Set(hyps.map((h) => key(canonical(h.prop))));
    const deduced: string[] = [];
    for (const fact of this.kb.facts.values()) {
      if (!symbolsOf(fact.prop).has(name) || fact.proof.kind === 'hyp' || stated.has(key(fact.prop))) continue;
      // A hypothesis written another way (y > 0 as -y < 0) says nothing more.
      if (fact.proof.label.startsWith('Linear arithmetic: the same relation')) continue;
      deduced.push(`${show(readable(fact.prop))}   [${KIND_LABEL[fact.proof.kind](fact.proof)}]`);
    }
    lines.push(deduced.length ? 'Deduced:' : 'Deduced: nothing more');
    deduced.forEach((d, i) => lines.push(`${i === deduced.length - 1 ? '└─' : '├─'} ${d}`));
    // The table of variations of a function: its text here, and the lines around it for the notebook.
    const mark = lines.indexOf(TABLE_MARK);
    if (mark >= 0 && this.lastTable) {
      this.lastTable.before = lines.slice(0, mark);
      this.lastTable.after = lines.slice(mark + 1);
      lines[mark] = tableText(this.lastTable);
    }
    return lines.join('\n');
  }

  /**
   * The values x can take, from what is known: its sets (declared, or found by
   * solving a hypothesis on x alone), and the bounds the linear facts give once
   * the other objects are eliminated. Only the statements that narrow it are
   * cited. When a hypothesis on x could not be used, the set is only an
   * enclosure, and it says so.
   */
  private async possibleValues(name: string): Promise<string | null> {
    const info = this.kb.symbols.get(name);
    if (!info || info.kind !== 'generic' || !this.isNumberObject(name)) return null;
    const x = sym(name);
    const R: Term = { t: 'set', name: 'R' };
    // The parts: a set and the facts it comes from.
    const parts: { set: Term; from: Proof[] }[] = [];
    const numbers = (S: Term) => this.isSet(S) && !symbolsOf(S).size && !(S.t === 'op' && ['Pow', 'FA', 'Fun'].includes(S.op));
    for (const fact of this.kb.facts.values()) {
      const p = fact.prop;
      if (p.t === 'op' && p.op === 'in' && key(p.args[0]) === name && numbers(p.args[1])) parts.push({ set: p.args[1], from: [fact.proof] });
    }
    if (!parts.length) return null;
    const projection = projectOn(this.kb, x);
    const inf = (sign: 1 | -1): Term => (sign > 0 ? op('inf') : op('neg', op('inf')));
    if (projection) {
      const { lower, upper, equal } = projection;
      if (equal) parts.push({ set: op('finite', equal.value), from: equal.from.map((f) => f.proof) });
      if (lower) parts.push({ set: op(lower.strict ? 'ioo' : 'ico', lower.value, inf(1)), from: lower.from.map((f) => f.proof) });
      if (upper) parts.push({ set: op(upper.strict ? 'ioo' : 'ioc', inf(-1), upper.value), from: upper.from.map((f) => f.proof) });
      for (const d of projection.different) parts.push({ set: op('setminus', R, op('finite', d.value)), from: d.from.map((f) => f.proof) });
    }
    const member = (n: Term, S: Term) => decideExactly(op('in', n, S))?.value ?? null;
    const combined = (ps: typeof parts): Term => {
      const inter = (ts: Term[]) => ts.reduce((a, b) => op('inter', a, b));
      // A finite set among the parts: its elements that are in all the others ({π/6, 5π/6} ∩ [0, π]).
      const finitePart = ps.find((q) => q.set.t === 'op' && q.set.op === 'finite');
      if (finitePart) {
        const kept: Term[] = [];
        let decided = true;
        for (const e of (finitePart.set as Extract<Term, { t: 'op' }>).args) {
          const values = ps.filter((q) => q !== finitePart).map((q) => member(e, q.set));
          if (values.some((v) => v === null)) { decided = false; break; }
          if (values.every((v) => v)) kept.push(e);
        }
        if (decided) return op('finite', ...kept);
      }
      const set = inter(ps.map((q) => q.set));
      const normal = normalizeRealSet(set, member as never);
      if (normal) return finiteSet(normal) ?? normal;
      // Sets of integers apart: ℤ ∩ (]19, +∞[ ∩ ]-∞, 21[) is ℤ ∩ ]19, 21[, which is {20}.
      const integral = ps.filter((q) => isIntegral(q.set)).map((q) => q.set);
      const real = ps.filter((q) => !isIntegral(q.set)).map((q) => q.set);
      if (!integral.length || !real.length) return set;
      const r = inter(real);
      const normalReal = normalizeRealSet(r, member as never) ?? r;
      const both = op('inter', inter(integral), normalReal);
      return finiteSet(both) ?? this.integersIn(both, normalReal) ?? both;
    };
    // Leave out what does not narrow the set: ℂ after ℝ, x > 0 after x > 19; ℝ next to a part of ℝ.
    const realParts = parts.filter((q) => isRealSet(q.set) && !(q.set.t === 'set' && q.set.name === 'R'));
    let kept = realParts.length ? parts.filter((q) => !(q.set.t === 'set' && (q.set.name === 'R' || q.set.name === 'C'))) : [...parts];
    const full = key(combined(kept));
    for (const part of parts) {
      const without = kept.filter((q) => q !== part);
      if (without.length && key(combined(without)) === full) kept = without;
    }
    const result = combined(kept);
    // The statements cited: the hypotheses under the parts kept.
    const ats = new Set<number>();
    const leaves = (p: Proof) => { if (p.kind === 'hyp' && p.at !== undefined) ats.add(p.at); p.children.forEach(leaves); };
    kept.forEach((q) => q.from.forEach(leaves));
    // Hypotheses on x not taken into account (x·y > 1, cos(x) > 0): the set is then only an enclosure.
    const used = new Set<number>();
    parts.forEach((q) => q.from.forEach(function walk(p: Proof) { if (p.kind === 'hyp' && p.at !== undefined) used.add(p.at); p.children.forEach(walk); }));
    const ignored = this.kb.hyps.filter((h) => symbolsOf(h.prop).has(name) && !used.has(h.at)
      && !isLinearInObjects(canonical(h.prop)) && !(h.prop.t === 'op' && h.prop.op === 'in' && numbers(h.prop.args[1])));
    // A constant such as π is not an object: x ≤ π is already in x ∈ [0, π].
    const integerOthers = (projection?.others ?? []).filter((t) => symbolsOf(t).size && (t.t !== 'sym' || !this.isRealObject(t.name)));
    const exact = !ignored.length && !integerOthers.length && !projection?.partial;
    const refs = ats.size ? `   [from ${formatRefs(this.kb.refStyle, [...ats].sort((a, b) => a - b))}]` : '';
    if (exact) return `Possible values: ${name} ∈ ${show(result)}${refs}`;
    const left = [...ignored.map((h) => show(readable(h.written ?? h.prop))), ...integerOthers.map((t) => `${show(t)} (an integer or not a plain object)`)];
    const note = left.length ? `, not taken into account: ${left.join(', ')}` : ', a ≠ with another object not taken into account';
    return `Possible values: within ${show(result)}${note}${refs}`;
  }

  /** The integers of a set of integers within bounded real ranges, listed (at most 1000), or null. */
  private integersIn(set: Term, real: Term): Term | null {
    const ranges = this.rangesOf(real);
    if (!ranges || !ranges.length) return null;
    const ends = ranges.flatMap((r) => [r.lo.value, r.hi.value]);
    if (ends.some((e) => !e || e.t !== 'num')) return null;
    const nums = ends as Extract<Term, { t: 'num' }>[];
    const floor = (n: Extract<Term, { t: 'num' }>) => (n.p >= 0n ? n.p / n.q : -((-n.p + n.q - 1n) / n.q));
    const lo = nums.map(floor).reduce((a, b) => (a < b ? a : b));
    const hi = nums.map(floor).reduce((a, b) => (a > b ? a : b)) + 1n;
    if (hi - lo > 1000n) return null;
    const found: Term[] = [];
    for (let k = lo; k <= hi; k++) {
      const v = decideExactly(op('in', num(k), set))?.value;
      if (v === undefined || v === null) return null;
      if (v) found.push(num(k));
    }
    return op('finite', ...found);
  }

  /** Whether an object is declared in ℝ or a real interval (not ℤ, ℕ, ℚ): its elimination is then exact. */
  private isRealObject(name: string): boolean {
    return this.kb.hyps.some((h) => h.prop.t === 'op' && h.prop.op === 'in' && key(h.prop.args[0]) === name
      && ((h.prop.args[1].t === 'set' && h.prop.args[1].name === 'R') || (h.prop.args[1].t === 'op' && ['icc', 'ico', 'ioc', 'ioo'].includes(h.prop.args[1].op))));
  }

  /** Examples are searched for the question asked, not for the checks made while looking for them. */
  private searchingExamples = false;

  /**
   * Independent, from two examples compatible with the hypotheses, when the
   * simple numbers give only one of them: the other comes from the solutions
   * (x = √2 for x² = 2), or exists by the intermediate value theorem
   * (cos(x) = 1/2 for some x ∈ ]1, 2[). One object, one relation.
   */
  protected async decideByExamples(p: Term): Promise<Answer | null> {
    if (this.searchingExamples || !isRelation(p)) return null;
    const generic = [...symbolsOf(p)].filter((n) => this.kb.symbols.get(n)?.kind === 'generic');
    if (generic.length !== 1) return null;
    const found = searchWitnesses(this.kb, p);
    if (!found || (!found.whenTrue && !found.whenFalse)) return null;
    this.searchingExamples = true;
    try {
      const x = generic[0];
      const t = found.whenTrue ? { values: found.whenTrue } : await this.exampleOf(p, x);
      if (!t) return null;
      const f = found.whenFalse ? { values: found.whenFalse } : await this.exampleOf(opposite(p), x);
      if (!f) return null;
      return { value: 'Independent', witnesses: { whenTrue: t.values, whenFalse: f.values, someTrue: t.some, someFalse: f.some } };
    } finally {
      this.searchingExamples = false;
    }
  }

  /** A value of x for which q holds, with the hypotheses: among the solutions of q, or in an interval (intermediate value theorem). */
  private async exampleOf(q: Term, x: string): Promise<{ values: Map<string, Term>; some?: string } | null> {
    const hyps = this.kb.hyps.map((h) => h.prop).filter((h) => symbolsOf(h).has(x));
    const holds = async (v: Term): Promise<boolean> => {
      const at = new Map([[x, v]]);
      for (const c of [...hyps, q]) {
        try {
          if ((await this.decideResolved(fold(replaceSymbols(c, at)))).value !== 'True') return false;
        } catch {
          return false;
        }
      }
      return true;
    };
    // 1. Among the solutions.
    let set: Term | null = null;
    try {
      set = (await this.solutions(q, x, true)).set;
    } catch {
      set = null;
    }
    for (const v of set ? pointsOf(set).slice(0, 6) : []) if (await holds(v)) return { values: new Map([[x, v]]) };
    // 2. By the intermediate value theorem, for an equation l = r: l - r changes sign.
    if (q.t !== 'op' || q.op !== 'eq') return null;
    const declared = hyps.length === 1 && hyps[0].t === 'op' && hyps[0].op === 'in' && key(hyps[0].args[0]) === x ? hyps[0].args[1] : null;
    const realLine = declared && (declared.t === 'set' ? declared.name === 'R' : ['icc', 'ico', 'ioc', 'ioo'].includes(declared.t === 'op' ? declared.op : ''));
    if (!declared || !realLine) return null;
    const zero = q.args[1].t === 'num' && q.args[1].p === 0n;
    const g = zero ? q.args[0] : op('sub', q.args[0], q.args[1]);
    if (!continuousShape(g, x)) return null;
    const at = (v: Term) => replaceSymbols(g, new Map([[x, v]]));
    // The simple numbers, and a grid of step 1/4 on [-4, 4].
    const grid = Array.from({ length: 33 }, (_, k) => num(BigInt(k - 16), 4n));
    const seen = new Set<string>();
    const points = [...REALS, ...grid]
      .filter((v) => !seen.has(key(v)) && !!seen.add(key(v)) && decideExactly(op('in', v, declared))?.value === true)
      .sort((a, b) => (a.t === 'num' && b.t === 'num' ? Number(a.p * b.q - b.p * a.q) : 0));
    const signs = points.map((v) => {
      const i = enclose(fold(at(v)));
      if (!i) return 0;
      if (i.lo.p * i.lo.q > 0n) return 1;
      if (i.hi.p * i.hi.q < 0n) return -1;
      return 0;
    });
    const pairs: [number, number][] = [];
    for (let i = 0; i + 1 < points.length; i++) if (signs[i] * signs[i + 1] < 0) pairs.push([i, i + 1]);
    // The interval nearest to 0 first, a positive one before a negative one.
    const middle = (i: number) => { const a = points[i] as Extract<Term, { t: 'num' }>; return Number(a.p) / Number(a.q); };
    pairs.sort((u, v) => Math.abs(middle(u[0]) + middle(u[1])) - Math.abs(middle(v[0]) + middle(v[1])) || middle(v[0]) - middle(u[0]));
    const rule = asVariable(g, x);
    const conditions = conditionsOf(rule, true);
    if (!conditions) return null;
    for (const [i, j] of pairs.slice(0, 4)) {
      const [a, b] = [points[i], points[j]];
      const segment = op('icc', a, b);
      if (conditions.length) {
        const domain = await this.domainOf(x, segment, conditions, true);
        if (!domain || (await this.decideResolved(op('eq', domain, segment))).value !== 'True') continue;
      }
      // φ(1) = -1 < 0 for a rational value; φ(1) ≈ 0.0403 > 0 otherwise.
      const valueAt = (v: Term, sign: number) => {
        const exact = fold(at(v));
        const shown = exact.t === 'num' ? `= ${show(exact)}` : `≈ ${roughly(exact)}`;
        return `φ(${show(v)}) ${shown} ${sign > 0 ? '>' : '<'} 0`;
      };
      const reason = `with φ(${x}) = ${show(g)}, ${valueAt(a, signs[i])} and ${valueAt(b, signs[j])}, and φ is continuous on ${show(segment)} (intermediate value theorem)`;
      return { values: new Map([[x, op('ioo', a, b)]]), some: reason };
    }
    return null;
  }

  /** The question was decided on a := 42 replaced by 42: the definition is part of the proof. */
  protected withDefinitions(decided: Answer, prop: Term): Answer {
    let answer = decided;
    const defs = this.definitionsUsed(prop);
    if (answer.proof && defs.length) {
      const known = new Set(answer.proof.children.map((c) => key(c.prop)));
      const extra = defs.filter((d) => !known.has(key(d.prop)));
      answer = { ...answer, proof: { ...answer.proof, children: [...answer.proof.children, ...extra] } };
    }
    return answer;
  }

  /**
   * The definitions a term relies on, as proof steps: with a := 42 and
   * b := a + 1, the term b - 1 uses "b = a + 1" and "a = 42".
   */
  protected definitionsUsed(t: Term): Proof[] {
    const proofs: Proof[] = [];
    const seen = new Set<string>();
    const visit = (u: Term): void => {
      for (const name of symbolsOf(u)) {
        const s = this.kb.symbols.get(name);
        if (seen.has(name) || s?.kind !== 'defined' || !s.value) continue;
        if (isLambda(s.value)) continue; // a function's rule is cited where it is used: f(t) = …
        seen.add(name);
        const prop = op('eq', sym(name), s.value);
        // d := approx(π, 4) is shown as defined: d = 3.142, not d = 1571/500.
        const text = s.shownAs ? `${name} = ${s.shownAs}` : undefined;
        proofs.push({ prop, kind: 'hyp', label: `definition, ${formatRefs(this.kb.refStyle, [s.at])}`, children: [], at: s.at, text });
        visit(s.value);
      }
    };
    visit(t);
    return proofs;
  }

  /**
   * An equality the engine could not settle: if Giac simplifies the
   * difference of both sides to 0, it is an identity, hence True (or False
   * for ≠). A difference Giac does not reduce to 0 proves nothing.
   */
  protected async decideByAlgebra(p: Term): Promise<Answer | null> {
    const c = canonical(p);
    const negated = c.t === 'op' && c.op === 'not';
    const eq = negated ? (c as Extract<Term, { t: 'op' }>).args[0] : c;
    if (eq.t !== 'op' || eq.op !== 'eq') return null;
    const [l, r] = eq.args;
    if (!(await differenceIsZero(l, r))) return null;
    const proof = { prop: eq, kind: 'decider' as const, label: 'Computer algebra (Giac): the difference simplifies to 0', children: [] };
    return { value: negated ? 'False' : 'True', proof };
  }

  /**
   * The factored form of a polynomial with objects, checked (the difference
   * simplifies to 0); null if it is not a product once factored.
   * Over ℚ for any number of objects; over ℝ (by the roots) for one object only.
   */
  protected async factored(d: Term): Promise<Term | null> {
    const objects = symbolsOf(d).size;
    if (!objects || !isPolynomial(d) || isProduct(d)) return null;
    for (const field of objects === 1 ? (['Q', 'R'] as const) : (['Q'] as const)) {
      try {
        const st = parseStatement(await factorOver(d, field));
        if (st.kind === 'eval' && isProduct(st.expr)) return (await differenceIsZero(d, st.expr)) ? st.expr : null;
      } catch {
        return null;
      }
    }
    return null;
  }

  /**
   * A hypothesis P ≠ 0 or P = 0, P a polynomial: its factored form is added as
   * a fact, so that the zero product rule gives the factors (x² - 1 ≠ 0 gives
   * x - 1 ≠ 0 and x + 1 ≠ 0). Giac is called here, once, between statements.
   */
  protected async factorHypothesis(p: Term, proof: Proof): Promise<void> {
    const c = canonical(p);
    const negated = c.t === 'op' && c.op === 'not';
    const rel = negated ? (c as Extract<Term, { t: 'op' }>).args[0] : c;
    if (rel.t !== 'op' || rel.op !== 'eq') return;
    const [l, r] = rel.args;
    const isZero = (t: Term) => t.t === 'num' && t.p === 0n;
    const d = isZero(r) ? l : isZero(l) ? r : op('sub', l, r);
    const factored = await this.factored(d);
    if (!factored) return;
    const eq = op('eq', factored, num(0n));
    const fact = negated ? op('not', eq) : eq;
    assertFact(this.kb, fact, { prop: fact, kind: 'decider', label: `Factorization (Giac): ${show(d)} = ${show(factored)}`, children: [proof] });
  }

  /**
   * A polynomial relation decided on its factored form: x² - 1 ≠ 0 becomes
   * (x - 1)·(x + 1) ≠ 0, which the sign rules settle from x ≠ 1 and x ≠ -1.
   * Giac factors (over ℚ, then over ℝ), and the factorization is checked
   * (the difference simplifies to 0) before it is used. Here, between two
   * statements, Giac can be called; the proof search itself never calls it.
   */
  protected async decideByFactoring(p: Term): Promise<Answer | null> {
    const c = canonical(p);
    if (c.t !== 'op') return null;
    const negated = c.op === 'not';
    const rel = negated ? c.args[0] : c;
    if (rel.t !== 'op' || !['eq', 'lt', 'le'].includes(rel.op)) return null;
    const [l, r] = rel.args;
    const zero = num(0n);
    const isZero = (t: Term) => t.t === 'num' && t.p === 0n;
    // The expression to factor, and on which side of 0 it stands: l < r is 0 < r - l, or l < 0.
    const leftOfZero = rel.op !== 'eq' && isZero(r);
    const d = isZero(r) ? l : isZero(l) ? r : rel.op === 'eq' ? op('sub', l, r) : op('sub', r, l);
    const factored = await this.factored(d);
    if (!factored) return null;
    const goalRel = rel.op === 'eq' ? op('eq', factored, zero) : leftOfZero ? op(rel.op, factored, zero) : op(rel.op, zero, factored);
    const goal = negated ? op('not', goalRel) : goalRel;
    const a = decideProp(this.kb, goal);
    if (a.value !== 'True' && a.value !== 'False') return null;
    if (!a.proof) return null;
    // For "False", what is proved is the negation of the factored relation.
    const child: Proof = { ...a.proof, prop: a.value === 'False' ? negationOf(goal) : goal };
    const proof: Proof = { prop: p, kind: 'decider', label: `Factorization (Giac): ${show(d)} = ${show(factored)}`, children: [child] };
    return { value: a.value, proof };
  }

  protected unset(name: string): string {
    if (!this.kb.symbols.has(name)) throw new S4MError(`${name} is not declared`);
    // Cascade: every object whose declaration or hypotheses mention a removed one.
    const removed = new Set([name]);
    for (let changed = true; changed; ) {
      changed = false;
      for (const h of this.kb.hyps) {
        const syms = [...symbolsOf(h.prop)];
        if (syms.some((s) => removed.has(s))) {
          for (const s of syms) if (!removed.has(s) && this.kb.symbols.get(s)?.kind === 'generic' && this.declaredAfter(s, name)) {
            removed.add(s);
            changed = true;
          }
        }
      }
    }
    const mentions = (t: Term) => [...symbolsOf(t)].some((s) => removed.has(s));
    for (const n of removed) this.kb.symbols.delete(n);
    this.kb.hyps = this.kb.hyps.filter((h) => !mentions(h.prop));
    for (const [k, f] of this.kb.facts) if (mentions(f.prop) || proofMentions(f.proof, mentions)) this.kb.facts.delete(k);
    return `Removed: ${[...removed].join(', ')}`;
  }

  protected declaredAfter(s: string, root: string): boolean {
    return (this.kb.symbols.get(s)?.order ?? 0) >= (this.kb.symbols.get(root)?.order ?? 0);
  }
}

/** A comparison of two numbers: =, ≠, <, ≤, >, ≥. */
function isRelation(p: Term): boolean {
  if (p.t !== 'op') return false;
  if (p.op === 'not') return p.args[0].t === 'op' && p.args[0].op === 'eq';
  return ['eq', 'neq', 'lt', 'le', 'gt', 'ge'].includes(p.op);
}

/** The opposite relation: x ≠ 2 for x = 2, x ≥ 1 for x < 1. */
function opposite(p: Term): Term {
  if (p.t === 'op' && p.op === 'neq') return op('eq', p.args[0], p.args[1]);
  if (p.t === 'op' && p.op === 'eq') return op('neq', p.args[0], p.args[1]);
  return negationOf(p);
}

/** Values to try from a solution set: its elements, or a point of each interval. */
function pointsOf(set: Term): Term[] {
  if (set.t !== 'op') return [];
  // The non-negative values first: x = √2 rather than x = -√2.
  if (set.op === 'finite') {
    const negative = (t: Term) => (show(t).startsWith('-') ? 1 : 0);
    return [...set.args].sort((u, v) => negative(u) - negative(v));
  }
  if (set.op === 'union') return set.args.flatMap(pointsOf);
  if (['icc', 'ico', 'ioc', 'ioo'].includes(set.op)) {
    const [a, b] = set.args;
    const infinite = (t: Term) => t.t === 'op' && (t.op === 'inf' || (t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf'));
    if (infinite(a) && infinite(b)) return [num(0n)];
    if (infinite(a)) return [fold(op('sub', b, num(1n)))];
    if (infinite(b)) return [fold(op('add', a, num(1n)))];
    return [fold(op('div', op('add', a, b), num(2n)))];
  }
  return [];
}

/**
 * Whether g is built from functions continuous where they are defined: + - · /,
 * powers, √, exp, ln, sin, cos, tan, |·|. Not roundings, pieces or applications.
 */
function continuousShape(g: Term, x: string): boolean {
  if (g.t === 'num') return true;
  if (g.t === 'sym') return g.name === x;
  if (g.t !== 'op') return false;
  const allowed = ['add', 'sub', 'mul', 'div', 'neg', 'pow', 'fn:sqrt', 'fn:exp', 'fn:ln', 'fn:sin', 'fn:cos', 'fn:tan', 'fn:abs', 'fn:arcsin', 'fn:arccos', 'fn:arctan', 'pi', 'euler'];
  return allowed.includes(g.op) && g.args.every((a) => continuousShape(a, x));
}

/** A closed real number with 3 significant digits, for reading only: 0.0403. */
function roughly(t: Term): string {
  const i = enclose(t);
  if (!i) return show(t);
  const v = Number(i.lo.p * 10n ** 12n / i.lo.q) / 1e12;
  return Number(v.toPrecision(3)).toString();
}

/** The object x as the variable of a rule (x ↦ g(x)), for the conditions of definition. */
function asVariable(t: Term, x: string): Term {
  if (t.t === 'sym' && t.name === x) return { t: 'var', name: x };
  return t.t === 'op' ? { ...t, args: t.args.map((a) => asVariable(a, x)) } : t;
}
