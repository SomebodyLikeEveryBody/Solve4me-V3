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
import { conditionsOf, isAuto, isLambda, partsOf, type Lambda } from './functions';
import { approximationOf, solve, SolveError, type Solutions } from './solve';
import { S4MError } from './errors';
import { factorize, primality } from './arith';
import { propertiesOf, propertyOp } from '../syntax/catalogue';
import { betaReduce, KIND_LABEL, isRealSet, listOf, readable, containsRounding, hasDecimals, explain, explainContradiction, formatAnswer, isProduct, negationOf, proofMentions, renderProof } from './engine-helpers';
import { TABLE_MARK, VariationsEngine } from './engine-variations';
import { note } from './engine-analysis';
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
    this.lastSigns = null;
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

  protected async execute(given0: Statement): Promise<string> {
    // "2 y 3" alone, y a number: a product to evaluate, not a relation between 2 and 3.
    const bare = given0.kind === 'query' && given0.prop.t === 'op' && given0.prop.op === 'holds' ? given0.prop.args[0] : null;
    const middle = bare && bare.t === 'op' && bare.op === 'apply' ? bare.args[0] : bare && bare.t === 'op' && bare.args[0].t === 'op' ? bare.args[0].args[1] : null;
    const given: Statement = bare && middle && !this.isRelationTerm(middle) ? { kind: 'eval', expr: bare } : given0;
    const numbers = this.withNumberProducts(given);
    // A limit or a derivative asked alone: its value with its justification.
    if (numbers.kind === 'eval') {
      const e0 = this.primed(numbers.expr) ?? numbers.expr;
      // variations f ∘ g, graph f ∘ g, tangent(f ∘ g, 1)…: the composition computed first, justified below.
      const composed: Proof[] = [];
      const hasCompose = (t: Term): boolean => t.t === 'op' && (t.op === 'compose' || t.args.some(hasCompose));
      // graph(f ∘ g, …) computes its compositions itself, to name them in the legend.
      const e = e0.t === 'op' && e0.op !== 'compose' && e0.op !== 'graph' && hasCompose(e0) ? await this.withCompositions(e0, composed) : e0;
      const shown = await this.showAnalysis(e);
      if (shown) return composed.length ? `${shown}\nwhere:\n${composed.map(renderProof).join('\n')}` : shown;
    }
    // Limits and derivatives inside a statement: replaced by their values, justified below the answer.
    const analysis: Proof[] = [];
    const st = await this.withAnalysis(numbers, analysis);
    const where = (text: string) => (analysis.length ? `${text}\nwhere:\n${analysis.map(renderProof).join('\n')}` : text);
    switch (st.kind) {
      case 'let-in': {
        this.checkDeclared(st.set);
        const set = this.resolveOperators(st.set); // ℝ - {1} is shown and used as ℝ ∖ {1}
        const functions = set.t === 'op' && (set.op === 'Fun' || set.op === 'FA');
        for (const n of st.names) this.checkName(n, functions || !!this.factorsOf(set));
        // Let p ∈ ℝ²: p is (p_1, p_2), p_1 ∈ ℝ, p_2 ∈ ℝ.
        if (st.rel === 'in' && this.factorsOf(set)) {
          for (const n of st.names) await this.declareTuple(n, set);
          if (st.cond) {
            this.checkDeclared(st.cond);
            await this.hypothesis(st.cond);
          }
          const parts = this.tupleOf(sym(st.names[0]))!.args.map(show).join(', ');
          return `Let ${st.names.join(', ')} ∈ ${show(set)}${st.cond ? ` such that ${show(st.cond)}` : ''}\n    ${st.names.length === 1 ? `${st.names[0]} = (${parts})` : `each the tuple of its components: ${st.names[0]} = (${parts}), …`}`;
        }
        for (const n of st.names) this.declare(n, 'generic', null, null);
        for (const n of st.names) await this.hypothesis(op(st.rel, sym(n), set));
        if (st.cond) {
          this.checkDeclared(st.cond);
          await this.hypothesis(st.cond);
        }
        // Echo: the declaration as the engine understood it, in mathematical notation.
        return `Let ${st.names.join(', ')} ${{ in: '∈', subseteq: '⊆', subsetneq: '⊊' }[st.rel]} ${show(set)}${st.cond ? ` such that ${show(st.cond)}` : ''}`;
      }
      case 'let-tuple':
        this.checkDeclared(st.value);
        return where(await this.destructure(st.names, st.value));
      case 'let-sort':
        this.checkName(st.name, false);
        this.declare(st.name, 'generic', st.sort, null);
        return `Let ${st.name} : ${st.sort}`;
      case 'let-def': {
        this.checkDeclared(st.value);
        this.checkName(st.name, isLambda(st.value) || (st.value.t === 'op' && (st.value.op === 'restrict' || st.value.op === 'tuple')));
        if (isLambda(st.value)) return where(await this.defineFunction(st.name, st.value));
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
        // 3 ∣ n is kept as n ∈ 3ℤ, and shown as written.
        const divides = (u: Term): boolean => u.t === 'op' && (u.op === 'divides' || u.args.some(divides));
        this.declare(st.name, 'defined', null, value);
        if (shownAs) this.kb.symbols.get(st.name)!.shownAs = shownAs;
        if (!shownAs && divides(st.value)) return `Let ${st.name} := ${show(st.value)}`;
        return `Let ${st.name} := ${shownAs ?? show(value)}`; // the value actually kept (2*3 + 1/2 → 13/2)
      }
      case 'assume': {
        this.checkDeclared(st.prop);
        // Assume x R 2: (x, 2) in the graph of R; a pair of numbers is already decided by the graph.
        const prop = await this.withRelations(st.prop);
        if (key(prop) !== key(st.prop) && !symbolsOf(prop).size) {
          throw new S4MError(`Assume ${show(st.prop)}: the graph of the relation already decides it (${(await this.decide(prop)).value}); a hypothesis is on objects, not on a relation`);
        }
        // (x, 2) ∈ {(1, 2), (3, 4)}: x = 1 (the pairs that can match, component by component).
        const pairsIn = (q: Term): Term => {
          if (q.t === 'op' && q.op === 'in' && q.args[0].t === 'op' && q.args[0].op === 'tuple' && q.args[1].t === 'op' && q.args[1].op === 'finite') {
            const t = q.args[0];
            const cases: Term[] = [];
            for (const e of q.args[1].args) {
              const c = this.tupleOf(e);
              if (!c || c.args.length !== t.args.length) continue;
              const eqs = t.args.map((u, i) => fold(op('eq', u, c.args[i])));
              if (eqs.some((e2) => !symbolsOf(e2).size && e2.t === 'op' && e2.args.length === 2 && key(fold(e2.args[0])) !== key(fold(e2.args[1])))) continue;
              const open = eqs.filter((e2) => symbolsOf(e2).size);
              cases.push(open.length ? open.reduce((l, r) => op('and', l, r)) : op('eq', num(0n), num(0n)));
            }
            return cases.length ? cases.reduce((l, r) => op('or', l, r)) : q;
          }
          return q.t === 'op' && ['and', 'or', 'not'].includes(q.op) ? { ...q, args: q.args.map(pairsIn) } : q;
        };
        await this.hypothesis(pairsIn(prop));
        return `Assume ${show(st.prop)}`;
      }
      case 'theorem':
        this.kb.theorems.push(makeTheorem(st.name, st.title ?? st.name, st.vars, st.body, st.forward, true));
        return `Theorem ${st.name}${st.title ? ` "${st.title}"` : ''} admitted (not proved).`;
      case 'unset':
        return this.unset(st.name);
      case 'query': {
        const prop = await this.withRelations(st.prop);
        const a = (await this.relationProperty(prop)) ?? (await this.primeQuestion(prop)) ?? (await this.cardinalQuestion(prop)) ?? this.withInfinity(prop) ?? (await this.monotonicity(prop)) ?? (await this.functionQuestion(prop)) ?? (await this.decide(prop));
        return formatAnswer(a);
      }
      case 'why': {
        if (st.prop.t === 'op' && st.prop.op === 'ifactor') return where(explain(await this.factorProof(st.prop.args[0])));
        const q = { ...st, prop: await this.withRelations(st.prop) };
        const infinite = (await this.relationProperty(q.prop)) ?? (await this.primeQuestion(q.prop)) ?? (await this.cardinalQuestion(q.prop)) ?? this.withInfinity(q.prop) ?? (await this.monotonicity(q.prop)) ?? (await this.functionQuestion(q.prop));
        if (infinite) return where(explain(infinite));
        const a = await this.decide(q.prop);
        // a ∣ b is decided as b ∈ aℤ: the definition as the first step, the question as written above it.
        const hasDivides = (u: Term): boolean => u.t === 'op' && (u.op === 'divides' || u.args.some(hasDivides));
        if (hasDivides(q.prop) && a.proof && (a.value === 'True' || a.value === 'False')) {
          const top = a.value === 'True' ? q.prop : negationOf(q.prop);
          a.proof = { prop: top, kind: 'decider', label: 'Definition of divisibility: a ∣ b ⇔ b ∈ aℤ', children: [a.proof] };
          return where(explain(a));
        }
        // Show the question as the user wrote it: x > 0 rather than the internal 0 < x,
        // 2*a = 84 rather than 84 = 84 once a's definition is expanded.
        const asProved = canonical(await this.resolveRounding(this.expandDefinitions(q.prop)));
        const written = this.resolveOperators(q.prop); // E - {0} is shown E ∖ {0}
        if (a.proof && key(a.proof.prop) === key(asProved)) a.proof = { ...a.proof, prop: written };
        // A "False" is explained by the proof of the negation, which is what is stated: x ≤ 1 for x > 1.
        if (a.value === 'False' && a.proof) a.proof = { ...a.proof, prop: negationOf(written), text: undefined };
        return where(explain(a, a.value === 'Independent' ? this.hypothesesOn(q.prop) : undefined));
      }
      case 'about':
        if (st.expr) return await this.aboutTerm(st.expr, st.all);
        return await this.about(st.name, st.all);
      case 'eval': {
        // factor(n) alone: n in prime factors (in an expression, it is n).
        if (st.expr.t === 'op' && st.expr.op === 'ifactor') {
          const { value, probable } = await this.factorValue(st.expr.args[0]);
          const shown = this.factorText(value.p, value.q);
          return probable.length ? `${shown}\n    ${listOf(probable.map(String))} ${probable.length > 1 ? 'are only probable primes' : 'is only a probable prime'} (Miller–Rabin test, not a proof above 3.3·10²⁴)` : shown;
        }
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
          if (own && isLambda(own)) return show(own);
          // ƒ(x ↦ ln(x)), ƒ(f within ℝ → ℝ): its sets deduced, as Let would give them.
          const { x, body, start, arrival } = partsOf(value);
          if (isAuto(start) || isAuto(arrival)) {
            const largest = (u: Term) => (isAuto(u) ? (u as Extract<Term, { t: 'op' }>).args[0] : u);
            const r = await this.analyseRule(x, this.expandDefinitions(body), this.expandDefinitions(largest(start)), isAuto(arrival) ? null : this.expandDefinitions(arrival), this.expandDefinitions(largest(arrival))).catch(() => null);
            const S = isAuto(start) ? r?.domain : this.resolveOperators(start);
            const T = isAuto(arrival) ? r?.image ?? this.resolveOperators(largest(arrival)) : this.resolveOperators(arrival);
            if (S && T) return show(op('lambda', { t: 'var', name: x }, body, S, T));
          }
          return show(value);
        }
        // A relation: its sets and its graph.
        if (value.t === 'op' && value.op === 'rel') return show(value);
        // A tuple: each component simplified, (1 + 1, √4) → (2, 2).
        if (value.t === 'op' && value.op === 'tuple') return show(await this.simplifiedTuple(value));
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
    const has = (t: Term): boolean => (t.t === 'sym' ? this.primed(t) !== null : t.t === 'op' && (['lim', 'limf', 'deriv', 'pderiv', 'fmax', 'fmin', 'variations', 'graph', 'asymptotes', 'signs', 'tangent', 'compose', 'relmake', 'relcompl', 'relgraph', 'reldl', 'reldr', 'relclass'].includes(t.op) || (t.op === 'pow' && this.isRelationTerm(t.args[0])) || t.args.some(has)));
    const p = async (t: Term) => (has(t) ? this.resolveAnalysis(t, steps) : t);
    switch (st.kind) {
      case 'let-def': return { ...st, value: this.derivedValue(await p(st.value)) };
      case 'let-tuple': return { ...st, value: await p(st.value) };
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
    const p = (t: Term) => fold(this.numberProducts(this.indexed(t)));
    switch (st.kind) {
      case 'let-def': case 'let-tuple': return { ...st, value: p(st.value) };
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


  // ---------------------------------------------------------------- completion (notebook)

  /**
   * For the completion of the notebook, without running anything: the objects
   * declared, each with a short description, and the kind of the expression
   * written before "is" (null if it does not parse or is not known).
   */
  async describe(expr?: string): Promise<{ objects: { name: string; detail: string; kind: 'function' | 'set' | 'relation' | 'number' | null }[]; kind: 'function' | 'set' | 'relation' | 'number' | null }> {
    const cut = (t: string) => (t.length > 48 ? `${t.slice(0, 47)}…` : t);
    const objects: { name: string; detail: string; kind: 'function' | 'set' | 'relation' | 'number' | null }[] = [];
    const kindOf = (t: Term): 'function' | 'set' | 'relation' | 'number' | null => {
      if (this.isRelationTerm(t)) return 'relation';
      if (this.asFunction(t)) return 'function';
      if (this.isSet(t)) return 'set';
      return [...symbolsOf(t)].every((n) => this.kb.symbols.has(n)) ? 'number' : null;
    };
    const symbols = [...this.kb.symbols.values()].filter((s) => !s.component).sort((a, b) => a.order - b.order);
    for (const s of symbols) {
      const named: Term = { t: 'sym', name: s.name };
      let detail = '';
      try {
        if (this.isRelationTerm(named)) detail = 'relation';
        else if (this.asFunction(named)) {
          const fn = this.asFunction(named)!;
          detail = `function${fn.t === 'op' && fn.op === 'lambda' ? `: ${show(fn)}` : ''}`;
        } else if (s.value) detail = `:= ${s.shownAs ?? show(s.value)}`;
        else {
          const member = [...this.kb.facts.values()].find((f) => f.prop.t === 'op' && f.prop.op === 'in' && f.prop.args[0].t === 'sym' && f.prop.args[0].name === s.name);
          detail = member ? `∈ ${show((member.prop as Extract<Term, { t: 'op' }>).args[1])}` : s.sort ? `: ${s.sort}` : 'declared';
        }
      } catch {
        detail = 'declared';
      }
      let k: 'function' | 'set' | 'relation' | 'number' | null = null;
      try {
        k = kindOf(named);
      } catch {
        k = null;
      }
      objects.push({ name: s.name, detail: cut(detail), kind: k });
    }
    let kind: 'function' | 'set' | 'relation' | 'number' | null = null;
    if (expr?.trim()) {
      try {
        const st = parseStatement(expr);
        const t = st.kind === 'eval' ? st.expr : null;
        if (t) kind = kindOf(t);
      } catch {
        kind = null;
      }
    }
    return { objects, kind };
  }

  // ---------------------------------------------------------------- arithmetic

  /** The number n of factor(n): known, an integer or a rational, not 0. */
  private async factorValue(t: Term): Promise<{ value: Extract<Term, { t: 'num' }>; probable: bigint[] }> {
    this.checkDeclared(t);
    const v = fold(await this.resolveRounding(this.expandDefinitions(t)));
    if (v.t !== 'num') throw new S4MError(`factor(${show(t)}): ${symbolsOf(v).size ? `${show(t)} is not a known number` : `${show(v)} is not a rational`} (an integer or a rational is expected)`);
    if (v.p === 0n) throw new S4MError('0 has no decomposition into prime factors');
    const probable = [...factorize(v.p).probable, ...(v.q === 1n ? [] : factorize(v.q).probable)];
    return { value: v, probable };
  }

  /** why factor(n): the product gives n back, and each factor is prime. */
  private async factorProof(t: Term): Promise<Answer> {
    const { value, probable } = await this.factorValue(t);
    const shown = this.factorText(value.p, value.q);
    const top = value.p < 0n ? -value.p : value.p;
    const all = [...factorize(top).factors, ...(value.q === 1n ? [] : factorize(value.q).factors.map(([p, k]) => [p, -k] as [bigint, number]))]
      .sort((a, b) => (a[0] < b[0] ? -1 : 1));
    const n = show(value);
    if (all.length === 0) return { value: 'True', proof: { prop: op('eq', value, value), kind: 'decider', label: `${n} has no prime factor: the empty product`, children: [], text: `${n} = ${n}` } };
    const powers = (list: [bigint, number][]) => list.map(([p, k]) => `${p ** BigInt(Math.abs(k))}`);
    const [up, down] = [powers(all.filter(([, k]) => k > 0)), powers(all.filter(([, k]) => k < 0))];
    const group = (xs: string[]) => (xs.length === 0 ? '1' : xs.length === 1 ? xs[0] : down.length ? `(${xs.join('·')})` : xs.join('·'));
    const sign = value.p < 0n ? '-' : '';
    const product = all.length === 1 && Math.abs(all[0][1]) === 1 ? null : `${shown} = ${sign}${group(up)}${down.length ? `/${group(down)}` : ''} = ${n}`;
    const children: Proof[] = [];
    if (product) children.push({ prop: op('eq', value, value), kind: 'decider', label: 'exact computation', children: [], text: product });
    for (const [p] of all) {
      const how = primality(p);
      children.push({ prop: op('is:prime', num(p)), kind: 'decider', label: how.how, children: [], text: how.prime === true ? `${p} is prime` : `${p} is a probable prime` });
    }
    const answer: Answer = { value: probable.length ? 'Unknown' : 'True', proof: { prop: op('eq', value, value), kind: 'decider', label: 'decomposition into prime factors', children, text: `${n} = ${shown}` } };
    return answer;
  }

  /** n is prime: an integer ≥ 2 with no divisor but 1 and itself. Null for a letter or another question. */
  private async primeQuestion(prop: Term): Promise<Answer | null> {
    if (prop.t !== 'op' || prop.op !== 'is:prime') return null;
    const arg = prop.args[0];
    if (this.isSet(arg) || this.asFunction(arg) || this.isRelationTerm(arg)) return null;
    this.checkDeclared(arg);
    const v = fold(await this.resolveRounding(this.expandDefinitions(arg)));
    return this.primeAnswer(prop, v);
  }

  /** The answer to "v is prime" for a number v; null for anything else. */
  private primeAnswer(prop: Term, v: Term): Answer | null {
    if (v.t !== 'num') return null;
    const n = show(v);
    const no = (label: string, text = `${n} is not prime`): Answer => ({ value: 'False', proof: { prop: op('not', prop), kind: 'decider', label, children: [], text } });
    if (v.q !== 1n) return no('a prime number is an integer', `${n} is not prime: it is not an integer`);
    if (v.p < 2n) return no('a prime number is an integer ≥ 2 (1 is not prime, nor 0, nor the negative integers)');
    const how = primality(v.p);
    const stated = show(prop);
    if (how.prime === true) return { value: 'True', proof: { prop, kind: 'decider', label: how.how, children: [], text: stated } };
    if (how.prime === 'probable') return { value: 'Unknown', proof: { prop, kind: 'decider', label: how.how, children: [], text: stated } };
    if (how.divisor > 1n) return no(how.how, `${n} = ${how.divisor}·${v.p / how.divisor}`);
    return no(how.how, `${n} is not prime (no factor found)`);
  }

  // ---------------------------------------------------------------- tuples

  /** A tuple with its numbers simplified, its sets listed when finite, its tuples in turn. */
  protected async simplifiedTuple(t: Extract<Term, { t: 'op' }>): Promise<Term> {
    const parts: Term[] = [];
    for (const c of t.args) {
      if (c.t === 'op' && c.op === 'tuple') parts.push(await this.simplifiedTuple(c));
      else if (this.isSet(c)) parts.push(finiteSet(c) ?? (await this.simplifyElements(c)));
      else if (isLambda(c) || c.t === 'num' || symbolsOf(c).size) parts.push(fold(c));
      else parts.push(((await this.simplifyElements(op('finite', c))) as Extract<Term, { t: 'op' }>).args[0]);
    }
    return op('tuple', ...parts);
  }

  /** The tuple an object stands for: (a, b) itself, or a name defined as a tuple. */
  protected tupleOf(t: Term): Extract<Term, { t: 'op' }> | null {
    if (t.t === 'op' && t.op === 'tuple') return t;
    const v = t.t === 'sym' ? this.kb.symbols.get(t.name)?.value : undefined;
    return v && v.t === 'op' && v.op === 'tuple' ? v : null;
  }

  /** A name that stands for a function: a rule, a restriction, a tuple, or f ∈ 𝓕(A → B). */
  protected isFunctionName(name: string): boolean {
    const v = this.kb.symbols.get(name)?.value;
    if (v && (isLambda(v) || (v.t === 'op' && (v.op === 'restrict' || v.op === 'tuple')))) return true;
    return this.kb.hyps.some((h) => h.prop.t === 'op' && h.prop.op === 'in' && h.prop.args[0].t === 'sym' && h.prop.args[0].name === name
      && h.prop.args[1].t === 'op' && (h.prop.args[1].op === 'Fun' || h.prop.args[1].op === 'FA'));
  }

  /** p_1, u_n: p(1), u(n), p being a function or a tuple and p_1 not an object of its own. */
  protected indexed(t: Term): Term {
    if (t.t === 'sym') {
      if (this.kb.symbols.has(t.name)) return t;
      const i = t.name.indexOf('_');
      if (i <= 0 || i === t.name.length - 1) return t;
      const [base, ...indices] = t.name.split('_');
      if (!this.kb.symbols.has(base) || !this.isFunctionName(base) || indices.some((x) => !x)) return t;
      // m_1_2 is (m_1)_2: one index after the other.
      let u: Term = sym(base);
      let tuple = this.tupleOf(u);
      for (const index of indices) {
        const k: Term = /^[0-9]+$/.test(index) ? num(BigInt(index)) : sym(index);
        if (tuple && k.t === 'num' && (k.p < 1n || k.p > BigInt(tuple.args.length))) throw new S4MError(`${t.name}: ${show(k)} ∉ Src_${show(u)} = ⟦1, ${tuple.args.length}⟧`);
        const next = tuple && k.t === 'num' ? tuple.args[Number(k.p) - 1] : null;
        u = op('apply', u, k);
        tuple = next ? this.tupleOf(next) : null;
      }
      return u;
    }
    if (t.t !== 'op') return t;
    return { ...t, args: t.args.map((a) => this.indexed(a)) };
  }

  /**
   * The names of a declaration: x_1 is x(1) when x is a function, and a
   * function x would turn the objects x_… into its values: both refused, so
   * that x_1 always means one thing, whatever the order of the declarations.
   */
  protected checkName(name: string, isFunction: boolean): void {
    const i = name.indexOf('_');
    if (i > 0 && i < name.length - 1) {
      const base = name.slice(0, i);
      if (this.kb.symbols.has(base) && this.isFunctionName(base)) {
        throw new S4MError(`${name} is ${base}(${name.slice(i + 1)}), ${base} being a function: name it otherwise (${base}${name.slice(i + 1)}, for instance)`);
      }
    }
    if (isFunction) {
      const clash = [...this.kb.symbols.keys()].find((n) => n.startsWith(`${name}_`) && n.length > name.length + 1 && !this.kb.symbols.get(n)?.component);
      if (clash) throw new S4MError(`${name}: ${clash} is declared, and ${clash} would read ${name}(${clash.slice(name.length + 1)}) once ${name} is a function: name the function otherwise`);
    }
  }

  /** The sets of a product: A × B × C gives [A, B, C], Eⁿ gives [E, …, E]; null for another set. */
  protected factorsOf(S: Term): Term[] | null {
    if (S.t === 'op' && S.op === 'tprod') return S.args;
    if (S.t === 'op' && S.op === 'tpow' && S.args[1].t === 'num') return Array.from({ length: Number(S.args[1].p) }, () => S.args[0]);
    return null;
  }

  /** Let p ∈ ℝ²: p is the tuple (p_1, p_2) of two objects p_1 ∈ ℝ, p_2 ∈ ℝ (a tuple of tuples for (ℝ × ℝ) × ℝ). */
  protected async declareTuple(name: string, S: Term): Promise<void> {
    const sets = this.factorsOf(S)!;
    if (sets.length > 20) throw new S4MError(`Let ${name} ∈ ${show(S)}: at most 20 components for now`);
    const parts: Term[] = [];
    for (let k = 0; k < sets.length; k++) {
      const c = `${name}_${k + 1}`;
      if (this.factorsOf(sets[k])) await this.declareTuple(c, sets[k]);
      else {
        this.declare(c, 'generic', null, null);
        await this.hypothesis(op('in', sym(c), sets[k]));
      }
      this.kb.symbols.get(c)!.component = true;
      parts.push(sym(c));
    }
    this.declare(name, 'defined', null, op('tuple', ...parts));
  }

  /** Let (a, b) := p: a := p_1, b := p_2. */
  protected async destructure(names: string[], value: Term): Promise<string> {
    const p = this.tupleOf(this.expandDefinitions(value));
    if (!p) throw new S4MError(`Let (${names.join(', ')}) := ${show(value)}: ${show(value)} is not a tuple`);
    if (p.args.length !== names.length) throw new S4MError(`Let (${names.join(', ')}) := ${show(value)}: ${names.length} names for a ${p.args.length}-tuple`);
    const lines: string[] = [];
    for (let k = 0; k < names.length; k++) {
      this.checkName(names[k], !!this.tupleOf(p.args[k]) || isLambda(p.args[k]));
      this.declare(names[k], 'defined', null, p.args[k]);
      lines.push(`${names[k]} := ${show(p.args[k])}`);
    }
    return `Let ${lines.join(', ')}`;
  }

  /**
   * Equality and membership of tuples: component by component, the lengths
   * first; a tuple is neither a number nor a set. Null when no tuple is involved.
   */
  protected async decideTuples(p: Term): Promise<Answer | null> {
    if (p.t !== 'op') return null;
    if (p.op === 'not' || p.op === 'neq' || p.op === 'notin') {
      const inner = p.op === 'not' ? p.args[0] : op(p.op === 'neq' ? 'eq' : 'in', p.args[0], p.args[1]);
      const a = await this.decideTuples(inner);
      if (!a) return null;
      const value = a.value === 'True' ? 'False' : a.value === 'False' ? 'True' : a.value;
      return { value, proof: a.proof ? { ...a.proof, prop: a.value === 'True' ? inner : p } : undefined };
    }
    const rule = (label: string, holds: boolean, children: Proof[]): Answer =>
      ({ value: holds ? 'True' : 'False', proof: { prop: holds ? p : negationOf(p), kind: 'decider', label, children } });
    const all = async (props: Term[], label: string): Promise<Answer> => {
      const children: Proof[] = [];
      let open: Answer | null = null;
      for (const q of props) {
        const a = (await this.decideTuples(q)) ?? (await this.decideResolved(q));
        if (a.value === 'False') return { value: 'False', proof: { prop: negationOf(p), kind: 'decider', label, children: a.proof ? [a.proof] : [] } };
        if (a.value !== 'True') { open = open && open.value === 'Unknown' ? open : a; continue; }
        if (a.proof) children.push(a.proof);
      }
      if (open) return { value: open.value, proof: open.proof };
      return { value: 'True', proof: { prop: p, kind: 'decider', label, children } };
    };
    // Conjunctions and disjunctions of propositions on tuples: each part decided.
    if ((p.op === 'and' || p.op === 'or') && JSON.stringify(p, (_, v) => (typeof v === 'bigint' ? String(v) : v)).includes('"tuple"')) {
      const parts: Answer[] = [];
      for (const q of p.args) parts.push((await this.decideTuples(q)) ?? (await this.decideResolved(q)));
      const children = parts.flatMap((a) => (a.proof ? [a.proof] : []));
      if (p.op === 'and') {
        const no = parts.find((a) => a.value === 'False');
        if (no) return { value: 'False', proof: { prop: negationOf(p), kind: 'decider', label: 'One of the two is false', children: no.proof ? [no.proof] : [] } };
        if (parts.every((a) => a.value === 'True')) return { value: 'True', proof: { prop: p, kind: 'decider', label: 'Both hold', children } };
      } else {
        const yes = parts.find((a) => a.value === 'True');
        if (yes) return { value: 'True', proof: { prop: p, kind: 'decider', label: 'One of the two holds', children: yes.proof ? [yes.proof] : [] } };
        if (parts.every((a) => a.value === 'False')) return { value: 'False', proof: { prop: negationOf(p), kind: 'decider', label: 'Neither holds', children } };
      }
      return { value: parts.some((a) => a.value === 'Unknown') ? 'Unknown' : 'Independent' };
    }
    // Two listed sets with tuples among their elements: each element of one in the other.
    if (p.op === 'eq' && p.args.every((u) => u.t === 'op' && u.op === 'finite') && p.args.some((u) => (u as Extract<Term, { t: 'op' }>).args.some((v) => this.tupleOf(v)))) {
      const [A, B] = p.args as Extract<Term, { t: 'op' }>[];
      const memberships: Term[] = [...A.args.map((u) => op('in', u, B)), ...B.args.map((u) => op('in', u, A))];
      return all(memberships, 'Equality of sets: each element of one is in the other');
    }
    // A product in a product: factor by factor.
    if (p.op === 'subseteq' && this.factorsOf(p.args[0]) && this.factorsOf(p.args[1]) && this.factorsOf(p.args[0])!.length === this.factorsOf(p.args[1])!.length) {
      const [A, B] = [this.factorsOf(p.args[0])!, this.factorsOf(p.args[1])!];
      const a = await all(A.map((u, k) => op('subseteq', u, B[k])), 'Inclusion of products: factor by factor');
      return a.value === 'True' ? a : null;
    }
    // Two sets of tuples: the same factors (the same sets of the same length when none is empty).
    if (p.op === 'eq' && this.factorsOf(p.args[0]) && this.factorsOf(p.args[1])) {
      const [A, B] = [this.factorsOf(p.args[0])!, this.factorsOf(p.args[1])!];
      const filled = (u: Term): boolean => u.t === 'set' || (u.t === 'op' && ((u.op === 'finite' && u.args.length > 0) || (['icc', 'ioo', 'ico', 'ioc'].includes(u.op)) || (!!this.factorsOf(u) && this.factorsOf(u)!.every(filled))));
      if (A.length !== B.length) return [...A, ...B].every(filled) ? rule(`Tuples of ${A.length} and of ${B.length} components`, false, []) : null;
      return all(A.map((u, k) => op('eq', u, B[k])), 'Equality of products: the same sets, factor by factor');
    }
    if (p.op === 'eq') {
      const [a, b] = p.args.map((u) => this.tupleOf(u));
      if (!a && !b) return null;
      const other = a ? p.args[1] : p.args[0];
      if (!a || !b) {
        if (this.isSet(other)) return rule('A tuple is not a set', false, []);
        if (isLambda(other)) return this.tupleAndFunction((a ?? b)!, other as Lambda, p);
        if (other.t === 'num' || (other.t === 'op' && !symbolsOf(other).size)) return rule('A tuple is not a number', false, []);
        return null;
      }
      if (a.args.length !== b.args.length) return rule(`Tuples of different lengths (${a.args.length} and ${b.args.length}) are different`, false, []);
      return all(a.args.map((u, k) => op('eq', u, b.args[k])), 'Equality of tuples: the same components, in the same order');
    }
    // A tuple and 𝓕(A → E): the tuple goes from ⟦1, n⟧ to the set of its components, exactly.
    if (p.op === 'in' && p.args[1].t === 'op' && (p.args[1].op === 'Fun' || p.args[1].op === 'FA') && this.tupleOf(p.args[0])) {
      const t = this.tupleOf(p.args[0])!;
      const [A, E] = p.args[1].args;
      return all([op('eq', A, op('inter', op('icc', num(1n), num(BigInt(t.args.length))), { t: 'set', name: 'Z' })), op('eq', E, op('finite', ...t.args))],
        `A tuple goes from ⟦1, ${t.args.length}⟧ to the set of its components: ${show(p.args[1])} holds functions with these sets`);
    }
    // A tuple in a listed set: equal to one of its elements.
    if (p.op === 'in' && this.tupleOf(p.args[0]) && p.args[1].t === 'op' && p.args[1].op === 'finite') {
      const E = p.args[1];
      let open: Answer | null = null;
      const refuted: Proof[] = [];
      for (const e of E.args) {
        const a = (await this.decideTuples(op('eq', p.args[0], e))) ?? (await this.decideResolved(op('eq', p.args[0], e)));
        if (a.value === 'True') return { value: 'True', proof: { prop: p, kind: 'decider', label: 'Definition of a listed set: one of its elements', children: a.proof ? [a.proof] : [] } };
        if (a.value !== 'False') open = open ?? a;
        else if (a.proof) refuted.push(a.proof);
      }
      if (open) return { value: open.value === 'Independent' ? 'Independent' : 'Unknown' };
      return { value: 'False', proof: { prop: negationOf(p), kind: 'decider', label: 'Definition of a listed set: none of its elements', children: refuted } };
    }
    if (p.op === 'in') {
      const sets = this.factorsOf(p.args[1]);
      if (!sets) return null;
      const t = this.tupleOf(p.args[0]);
      if (!t) {
        const e = p.args[0];
        if (this.isSet(e)) return rule(`${show(p.args[1])} is a set of tuples`, false, []);
        if (e.t === 'num' || (e.t === 'op' && !symbolsOf(e).size)) return rule(`${show(p.args[1])} is a set of tuples, and ${show(e)} is a number`, false, []);
        return null;
      }
      if (t.args.length !== sets.length) return rule(`The elements of ${show(p.args[1])} are ${sets.length}-tuples, and ${show(t)} has ${t.args.length} components`, false, []);
      return all(t.args.map((u, k) => op('in', u, sets[k])), `Definition of ${show(p.args[1])}: each component in its set`);
    }
    return null;
  }

  /**
   * A tuple and a function: equal when the function goes from ⟦1, n⟧ to the
   * set of the components, with the same values; a function with another
   * arrival set (ƒ({1, 2, 3} → ℝ, k ↦ k²)) is not the tuple, even with the same values.
   */
  protected async tupleAndFunction(t: Extract<Term, { t: 'op' }>, f: Lambda, p: Term): Promise<Answer> {
    const { start, arrival } = partsOf(f);
    const n = t.args.length;
    const no = (label: string, children: Proof[] = []): Answer => ({ value: 'False', proof: { prop: negationOf(p), kind: 'decider', label, children } });
    const S = this.resolveOperators(isAuto(start) ? (start as Extract<Term, { t: 'op' }>).args[0] : start);
    const same = await this.decideResolved(op('eq', S, op('inter', op('icc', num(1n), num(BigInt(n))), { t: 'set', name: 'Z' })));
    if (same.value === 'False') return no(`A ${n}-tuple goes from ⟦1, ${n}⟧, and the function from ${show(S)}`);
    if (same.value !== 'True') return { value: 'Unknown' };
    const values: Proof[] = [];
    for (let k = 1; k <= n; k++) {
      const e = op('eq', betaReduce(op('apply', f, num(BigInt(k))), (u) => this.isSet(u)), t.args[k - 1]);
      const a = await this.decideExpanded(e);
      if (a.value === 'False') return no(`The values at ${k} differ`, a.proof ? [a.proof] : []);
      if (a.value !== 'True') return { value: a.value, proof: a.proof };
      if (a.proof) values.push(a.proof);
    }
    const T = this.resolveOperators(isAuto(arrival) ? (arrival as Extract<Term, { t: 'op' }>).args[0] : arrival);
    const image = await this.decideResolved(op('eq', T, op('finite', ...t.args)));
    if (image.value === 'False') return no(`The same values, not the same arrival set: ${show(T)} for the function, the set of its components for the tuple`, values);
    if (image.value !== 'True') return { value: 'Unknown' };
    return { value: 'True', proof: { prop: p, kind: 'decider', label: 'A function from ⟦1, n⟧ onto the set of its values is the tuple of its values', children: values } };
  }

  /** card(A), len(p): the number of elements of a finite set, the length of a tuple. */
  protected cardinal(t: Extract<Term, { t: 'op' }>, arg: Term): Term {
    if (t.op === 'len') {
      const p = this.tupleOf(arg);
      if (!p) throw new S4MError(`len(${show(arg)}): ${show(arg)} is not a tuple (for a function, card(Src_f) is the number of elements of its start set)`);
      return num(BigInt(p.args.length));
    }
    if (!this.isSet(arg)) throw new S4MError(`card(${show(arg)}): ${show(arg)} is not a set`);
    // 𝒫(A), A × B, Eⁿ, 𝓕(A → B) of finite sets: 2^card(A), products, card(B)^card(A).
    const count = (u: Term): bigint => (this.cardinal(op('card', u) as Extract<Term, { t: 'op' }>, u) as { p: bigint }).p;
    if (arg.t === 'op' && arg.op === 'Pow') return num(2n ** count(arg.args[0]));
    if (arg.t === 'op' && arg.op === 'tprod') return num(arg.args.reduce((n, u) => n * count(u), 1n));
    if (arg.t === 'op' && arg.op === 'tpow' && arg.args[1].t === 'num') return num(count(arg.args[0]) ** arg.args[1].p);
    if (arg.t === 'op' && (arg.op === 'Fun' || arg.op === 'FA')) {
      // 𝓕(A → B) holds the functions defined on parts of A as well: each element has an image in B, or none.
      return num((count(arg.args[1]) + (arg.op === 'Fun' ? 1n : 0n)) ** count(arg.args[0]));
    }
    const listed = arg.t === 'op' && arg.op === 'finite' ? arg : finiteSet(arg) ?? finiteSet(this.normalized(arg));
    if (listed && listed.t === 'op' && listed.op === 'finite') {
      const seen = new Set(listed.args.map((u) => key(fold(u))));
      if (seen.size !== listed.args.length && listed.args.some((u) => symbolsOf(u).size)) {
        throw new S4MError(`card(${show(arg)}): whether some of its elements are equal is not known`);
      }
      return num(BigInt(seen.size));
    }
    const n = this.normalized(arg);
    const infinite = (u: Term): boolean => u.t === 'set' || (u.t === 'op' && (
      (['icc', 'ioo', 'ico', 'ioc'].includes(u.op) && key(u.args[0]) !== key(u.args[1]))
      || ['periodic', 'affset'].includes(u.op)
      || (u.op === 'union' && u.args.some(infinite)) || (u.op === 'setminus' && infinite(u.args[0]) && !!finiteSet(u.args[1]))
      // ⟦0, +∞⟦, ℤ ∩ ]-∞, 3]: an unbounded interval of integers.
      || (u.op === 'inter' && u.args.some((v) => v.t === 'set' && (v.name === 'Z' || v.name === 'N')) && u.args.some((v) => v.t === 'op' && ['icc', 'ioo', 'ico', 'ioc'].includes(v.op) && v.args.some((e) => e.t === 'op' && (e.op === 'inf' || e.op === 'neg'))))));
    if (infinite(n)) throw new S4MError(`${show(op('card', arg))} is not a number: ${show(arg)} is infinite (compare it with ℵ₀, ℵ₁, 𝔠: ${show(op('card', arg))} = ℵ₀ ?)`);
    throw new S4MError(`card(${show(arg)}) could not be computed`);
  }


  // ---------------------------------------------------------------- infinite cardinals

  /**
   * The cardinal of a set: a number for a finite set, otherwise a level k of
   * the sequence ℶ₀ = card(ℕ), ℶ₁ = card(𝒫(ℕ)) = card(ℝ), ℶ₂ = card(𝒫(ℝ))…,
   * each the cardinal of the parts of the one before (no continuum hypothesis
   * is needed: these equalities are theorems). Null when the set is not one of
   * those recognized; each step gives its reason.
   */
  protected async cardinalOf(A: Term): Promise<{ finite?: bigint; level?: number; why: Proof[] } | null> {
    let infinite = false;
    try {
      const E = this.expandDefinitions(A);
      const n = this.cardinal(op('card', E) as Extract<Term, { t: 'op' }>, E) as { p: bigint };
      return { finite: n.p, why: [note(`card(${show(A)}) = ${n.p}`, 'Counted: the number of its elements')] };
    } catch (e) {
      if (!(e instanceof S4MError)) throw e;
      infinite = e.message.includes('is infinite');
    }
    const S = this.normalized(this.expandDefinitions(A));
    const said = (level: number) => (level === 0 ? `card(${show(A)}) = ℵ₀: ${show(A)} is countable, and infinite` : level === 1 ? `card(${show(A)}) = 𝔠, the power of the continuum` : `card(${show(A)}) = ${this.cardinalName(level)}`);
    const at = (level: number, label: string, children: Proof[] = []) => ({ level, why: [note(said(level), label, children)] });
    const sub = async (u: Term) => this.cardinalOf(u);
    if (S.t === 'set') {
      if (['N', 'Z', 'Q'].includes(S.name)) return at(0, S.name === 'Q' ? 'ℚ is countable: the fractions p/q are listed by increasing |p| + q' : `${show(S)} is countable`);
      return at(1, S.name === 'R' ? 'ℝ has the power of the continuum: x ↦ its binary expansion, with Cantor–Schröder–Bernstein, puts it in bijection with 𝒫(ℕ)' : 'ℂ is in bijection with ℝ², which has the cardinal of ℝ');
    }
    if (S.t !== 'op') return null;
    if (['icc', 'ioo', 'ico', 'ioc', 'periodic'].includes(S.op) && infinite) return at(1, 'An interval with two different ends is in bijection with ℝ (an affine map, then x ↦ tan(x) from ]-π/2, π/2[)');
    if (S.op === 'affset') return at(0, `${show(S)} is a countable set: an affine image of a part of ℤ`);
    if ((S.op === 'inter' || S.op === 'builder' || S.op === 'setof') && infinite) {
      // An infinite part of a countable set (ℤ ∩ I, {x ∈ ℤ | P}, {g(n) | n ∈ ℕ}) is countable.
      const parts = S.op === 'inter' ? S.args : S.op === 'builder' ? [S.args[1]] : [S.args[2]];
      for (const u of parts) {
        const c = await sub(u);
        if (c && c.level === 0) return at(0, S.op === 'setof' ? 'The image of a countable set, infinite, is countable' : 'An infinite part of a countable set is countable', c.why);
        if (c && c.level !== undefined && S.op !== 'inter') {
          return null; // a part of a larger set: not decided
        }
      }
      return null;
    }
    if (S.op === 'union' || S.op === 'setminus' || S.op === 'tprod' || S.op === 'tpow' || S.op === 'Pow' || S.op === 'Fun' || S.op === 'FA') {
      const parts = S.op === 'tpow' ? [S.args[0]] : S.args;
      const cs: NonNullable<Awaited<ReturnType<typeof sub>>>[] = [];
      for (const u of parts) {
        const c = await sub(u);
        if (!c) return null;
        cs.push(c);
      }
      const why = cs.flatMap((c) => c.why);
      const lv = (c: (typeof cs)[number]) => (c.level ?? -1);
      if (S.op === 'union') {
        const k = Math.max(...cs.map(lv));
        return k < 0 ? null : at(k, 'A union of two sets has the greater of their cardinals (one of them infinite)', why);
      }
      if (S.op === 'setminus') {
        const [a, b] = cs;
        if (a.level === undefined || lv(b) >= a.level) return null;
        return at(a.level, 'Taking out of an infinite set a set of a smaller cardinal keeps its cardinal', why);
      }
      if (S.op === 'tprod' || S.op === 'tpow') {
        if (cs.some((c) => c.finite === 0n)) return null;
        const k = Math.max(...cs.map(lv));
        return k < 0 ? null : at(k, 'A finite product of non-empty sets, one of them infinite, has the greatest of their cardinals', why);
      }
      if (S.op === 'Pow') return cs[0].level === undefined ? null : at(cs[0].level + 1, `Cantor: 𝒫(A) is in bijection with {0, 1}^A, and card(𝒫(A)) > card(A)`, why);
      const [a, b] = cs;
      // 𝓕_A(A → B): card(B)^card(A); 𝓕(A → B), B with one more value (no image): (card(B) + 1)^card(A).
      const bFinite = b.finite !== undefined ? b.finite + (S.op === 'Fun' ? 1n : 0n) : undefined;
      if (a.finite !== undefined) {
        if (a.finite === 0n || b.level === undefined) return null;
        return at(b.level, 'card(B)^n = card(B) for an infinite B and a natural number n ≥ 1', why);
      }
      if (bFinite !== undefined) {
        if (bFinite < 2n) return null;
        return at(a.level! + 1, 'b^card(A) = card(𝒫(A)) for an infinite A and a natural number b ≥ 2', why);
      }
      return at(Math.max(b.level!, a.level! + 1), 'card(B)^card(A) = max(card(B), card(𝒫(A)))', why);
    }
    return null;
  }

  /** ℶ₀ = card(ℕ), ℶ₁ = card(ℝ), ℶ₂ = card(𝒫(ℝ)), by the sets that have them. */
  protected cardinalName(level: number): string {
    if (level === 0) return 'ℵ₀';
    if (level === 1) return '𝔠';
    return `card(${'𝒫('.repeat(level - 1)}ℝ${')'.repeat(level - 1)})`;
  }

  /**
   * Questions on cardinals: card(A) = card(B), ≤, <…, card(A) = 5, A is finite,
   * A is infinite, A is countable (finite or in bijection with ℕ). A comparison
   * of two finite cardinals is left to the numbers. Null when none is asked.
   */
  protected async cardinalQuestion(prop: Term): Promise<Answer | null> {
    if (prop.t !== 'op') return null;
    const yes = (holds: boolean | null, label: string, children: Proof[]): Answer =>
      holds === null ? { value: 'Unknown', proof: { prop, kind: 'decider', label, children } }
        : { value: holds ? 'True' : 'False', proof: { prop: holds ? prop : negationOf(prop), kind: 'decider', label, children } };
    if (['is:finite', 'is:infinite', 'is:countable'].includes(prop.op)) {
      const A = prop.args[0];
      if (!this.isSet(this.expandDefinitions(A))) return null;
      const c = await this.cardinalOf(A);
      if (!c) return { value: 'Unknown', proof: { prop, kind: 'decider', label: `the cardinal of ${show(A)} is not known`, children: [] } };
      const finite = c.finite !== undefined;
      if (prop.op === 'is:finite') return yes(finite, finite ? 'It has a number of elements' : 'It is infinite', c.why);
      if (prop.op === 'is:infinite') return yes(!finite, finite ? 'It has a number of elements' : 'It is infinite', c.why);
      return yes(finite || c.level === 0, finite ? 'A finite set is countable' : c.level === 0 ? 'In bijection with ℕ' : 'Cantor: ℵ₀ < 𝔠 = card(𝒫(ℕ)), so no bijection with a part of ℕ', c.why);
    }
    const REL = ['eq', 'neq', 'lt', 'le', 'gt', 'ge'];
    if (!REL.includes(prop.op) || prop.args.length !== 2) return null;
    const isCard = (t: Term) => t.t === 'op' && (t.op === 'card' || t.op === 'aleph1');
    if (!prop.args.some(isCard)) return null;
    // ℵ₁, the least uncountable cardinal: ℵ₀ < ℵ₁ ≤ 𝔠 is all that can be proved.
    const aleph1 = prop.args.map((t) => t.t === 'op' && t.op === 'aleph1');
    if (aleph1.some(Boolean)) return this.alephOneQuestion(prop, aleph1[0] ? 0 : 1);
    const sides: ({ finite?: bigint; level?: number; why: Proof[] } | null)[] = [];
    for (const t of prop.args) {
      if (isCard(t)) sides.push(await this.cardinalOf((t as Extract<Term, { t: 'op' }>).args[0]));
      else {
        const v = this.expandDefinitions(t);
        if (v.t === 'num' && v.q === 1n && v.p >= 0n) sides.push({ finite: v.p, why: [] });
        else if (v.t === 'num') sides.push({ finite: -1n, why: [] }); // not a cardinal: compared as a number below
        else if (v.t === 'op' && v.op === 'inf' || (v.t === 'op' && v.op === 'neg')) throw new S4MError(`${show(prop)}: a cardinal is compared with cardinals or natural numbers, not with ∞ (two infinite sets may have different cardinals)`);
        else return null;
      }
    }
    const [a, b] = sides;
    // Both finite: numbers.
    if (a?.finite !== undefined && b?.finite !== undefined) return null;
    const rel = prop.op;
    if (a && b) {
      const rank = (c: typeof a) => (c!.finite !== undefined ? [-1, c!.finite] as const : [c!.level!, 0n] as const);
      const [ra, rb] = [rank(a), rank(b)];
      const order = ra[0] !== rb[0] ? Math.sign(ra[0] - rb[0]) : ra[1] < rb[1] ? -1 : ra[1] > rb[1] ? 1 : 0;
      const holds = { eq: order === 0, neq: order !== 0, lt: order < 0, le: order <= 0, gt: order > 0, ge: order >= 0 }[rel as 'eq'];
      const label = a.finite !== undefined || b.finite !== undefined ? 'A finite set has fewer elements than an infinite one'
        : order === 0 ? 'The same cardinal' : 'Cantor: ℵ₀ < 𝔠 = card(𝒫(ℕ)) = card(ℝ) < card(𝒫(ℝ)) < …, each set having fewer elements than its parts';
      return yes(holds, label, [...a.why, ...b.why]);
    }
    // Not recognized: an inclusion or a function of the user between the two sets.
    if (isCard(prop.args[0]) && isCard(prop.args[1])) {
      const [A, B] = prop.args.map((t) => (t as Extract<Term, { t: 'op' }>).args[0]);
      const within = async (X: Term, Y: Term) => (await this.decide(op('subseteq', X, Y))).value === 'True';
      if ((rel === 'le' && (await within(A, B))) || (rel === 'ge' && (await within(B, A)))) {
        return yes(true, 'A part of a set has at most as many elements as the set', []);
      }
      const f = await this.bijectionBetween(A, B);
      if (f && (rel === 'eq' || rel === 'le' || rel === 'ge')) return yes(true, `${f} is a bijection from ${show(A)} onto ${show(B)}`, []);
      if (f && rel === 'neq') return yes(false, `${f} is a bijection from ${show(A)} onto ${show(B)}`, []);
    }
    return { value: 'Unknown', proof: { prop, kind: 'decider', label: 'the cardinals are not known (the sets recognized: finite sets, parts of ℤ or ℚ, intervals, ℝ, ℂ, their products, parts and functions)', children: [] } };
  }

  /**
   * A comparison with ℵ₁: ℵ₁ > every finite number and ℵ₀, ℵ₁ ≤ 𝔠 < card(𝒫(ℝ)) < …;
   * ℵ₁ = 𝔠 is the continuum hypothesis, independent of the axioms of set theory
   * (ZFC): Gödel (1940) showed it cannot be disproved, Cohen (1963) that it cannot be proved.
   */
  protected async alephOneQuestion(prop: Extract<Term, { t: 'op' }>, side: 0 | 1): Promise<Answer> {
    const other = prop.args[1 - side];
    // The relation read with ℵ₁ on the left.
    const flip: Record<string, string> = { lt: 'gt', le: 'ge', gt: 'lt', ge: 'le', eq: 'eq', neq: 'neq' };
    const rel = side === 0 ? prop.op : flip[prop.op];
    const yes = (holds: boolean, label: string, children: Proof[] = []): Answer => ({ value: holds ? 'True' : 'False', proof: { prop: holds ? prop : negationOf(prop), kind: 'decider', label, children } });
    if (other.t === 'op' && other.op === 'aleph1') return yes(['eq', 'le', 'ge'].includes(rel), 'The same cardinal');
    let c: { finite?: bigint; level?: number; why: Proof[] } | null;
    if (other.t === 'op' && other.op === 'card') c = await this.cardinalOf(other.args[0]);
    else {
      const v = this.expandDefinitions(other);
      if (v.t !== 'num') return { value: 'Unknown', proof: { prop, kind: 'decider', label: `${show(other)} is not a cardinal`, children: [] } };
      c = { finite: 0n, why: [] };
    }
    if (!c) return { value: 'Unknown', proof: { prop, kind: 'decider', label: 'the cardinal of the set is not known', children: [] } };
    // Below ℵ₁: the finite cardinals and ℵ₀; above: card(𝒫(ℝ)) and beyond.
    if (c.finite !== undefined || c.level === 0) {
      return yes({ eq: false, neq: true, lt: false, le: false, gt: true, ge: true }[rel as 'eq'], 'ℵ₁ is the least uncountable cardinal: greater than ℵ₀ and than every natural number', c.why);
    }
    if (c.level! >= 2) return yes({ eq: false, neq: true, lt: true, le: true, gt: false, ge: false }[rel as 'eq'], 'ℵ₁ ≤ 𝔠 < card(𝒫(ℝ)) < …', c.why);
    // 𝔠: ℵ₁ ≤ 𝔠 is proved (𝔠 is uncountable); ℵ₁ = 𝔠 is the continuum hypothesis.
    if (rel === 'le') return yes(true, 'ℵ₁ ≤ 𝔠: 𝔠 is uncountable (Cantor), and ℵ₁ is the least uncountable cardinal', c.why);
    if (rel === 'gt') return yes(false, 'ℵ₁ ≤ 𝔠: 𝔠 is uncountable (Cantor), and ℵ₁ is the least uncountable cardinal', c.why);
    return {
      value: 'Independent',
      proof: { prop, kind: 'decider', label: 'Independent of the axioms of set theory (ZFC), not only of the hypotheses: ℵ₁ = 𝔠 is the continuum hypothesis, which cannot be disproved (Gödel, 1940) nor proved (Cohen, 1963)', children: c.why },
    };
  }

  /** A function of the user, bijective from A onto B (or from B onto A): its name, or null. */
  protected async bijectionBetween(A: Term, B: Term): Promise<string | null> {
    for (const [name, info] of this.kb.symbols) {
      if (!info.value || !isLambda(info.value)) continue;
      const { start, arrival } = partsOf(info.value);
      const same = async (X: Term, Y: Term) => (await this.decide(op('eq', X, Y)).catch(() => ({ value: 'Unknown' }))).value === 'True';
      const there = (await same(start, A)) && (await same(arrival, B));
      const back = !there && (await same(start, B)) && (await same(arrival, A));
      if (!there && !back) continue;
      const a = await this.functionQuestion(op('is:bijective', sym(name))).catch(() => null);
      if (a?.value === 'True') return name;
    }
    return null;
  }


  // ---------------------------------------------------------------- relations

  /** Rel(A → B, G) as a value: op('rel', A, B, G), G ⊆ A × B. */
  protected relOf(t: Term): Extract<Term, { t: 'op' }> | null {
    if (t.t === 'op' && t.op === 'rel') return t;
    const v = t.t === 'sym' ? this.kb.symbols.get(t.name)?.value : undefined;
    return v && v.t === 'op' && v.op === 'rel' ? v : null;
  }

  /** A term that stands for a relation (a name, Rel(…), R⁻¹, ¬R, S ∘ R), without computing it. */
  protected isRelationTerm(t: Term): boolean {
    if (this.relOf(t)) return true;
    if (t.t !== 'op') return false;
    if (t.op === 'relmake' || t.op === 'relcompl') return true;
    if (t.op === 'pow') return this.isRelationTerm(t.args[0]);
    if (t.op === 'compose') return this.isRelationTerm(t.args[0]) && this.isRelationTerm(t.args[1]);
    return false;
  }

  /** The pairs of a finite graph, or null. */
  protected pairsOf(G: Term): Term[][] | null {
    const listed = G.t === 'op' && G.op === 'finite' ? G : finiteSet(this.normalized(G));
    if (!listed || listed.t !== 'op' || listed.op !== 'finite') return null;
    const pairs: Term[][] = [];
    for (const u of listed.args) {
      const p = this.tupleOf(u);
      if (!p || p.args.length !== 2) return null;
      pairs.push(p.args);
    }
    return pairs;
  }

  /** The elements of a finite set (at most 200), or null. */
  protected elementsOf(S: Term): Term[] | null {
    const listed = S.t === 'op' && S.op === 'finite' ? S : finiteSet(this.normalized(S));
    return listed && listed.t === 'op' && listed.op === 'finite' && listed.args.length <= 200 ? listed.args : null;
  }

  /**
   * The relations in a term, computed: Rel(A → B, G) (G ⊆ A × B checked),
   * Rel(E, G), Rel(f), Rel(A′ → B′, R) (the relation induced on A′ × B′, or
   * extended), R⁻¹, ¬R, S ∘ R; GR(R), DL_R, DR_R, [x]_R.
   */
  protected async relation(t: Term, steps: Proof[]): Promise<Extract<Term, { t: 'op' }>> {
    const own = this.relOf(t);
    if (own) return own;
    const shown = show(t);
    if (t.t !== 'op') throw new S4MError(`${shown} is not a relation`);
    const set = (u: Term) => this.resolveOperators(this.expandDefinitions(u));
    if (t.op === 'relmake') {
      // Rel(f): the functional relation, from Src_f to Tgt_f, of graph the graph of f.
      if (t.args.length === 1) {
        const f = this.asFunction(t.args[0]);
        if (!f) throw new S4MError(`${shown}: ${show(t.args[0])} is not a function`);
        const { x, start, arrival } = partsOf(f);
        const S = this.resolveOperators(isAuto(start) ? (start as Extract<Term, { t: 'op' }>).args[0] : start);
        const T = this.resolveOperators(isAuto(arrival) ? (arrival as Extract<Term, { t: 'op' }>).args[0] : arrival);
        const D = (t.args[0].t === 'sym' ? this.kb.symbols.get(t.args[0].name)?.domain : null) ?? S;
        const listed = this.elementsOf(D);
        const G = listed
          ? op('finite', ...listed.map((a) => op('tuple', a, fold(betaReduce(op('apply', f, a), (u) => this.isSet(u))))))
          : op('builder', op('tuple', { t: 'var', name: x }, { t: 'var', name: 'y_' }), op('tprod', D, T), op('eq', { t: 'var', name: 'y_' }, betaReduce(op('apply', f, { t: 'var', name: x }), (u) => this.isSet(u))));
        return <Extract<Term, { t: 'op' }>>op('rel', S, T, G);
      }
      const [A0, B0, G0] = t.args;
      const [A, B] = [set(A0), set(B0)];
      if (!this.isSet(A) || !this.isSet(B)) throw new S4MError(`${shown}: the sets of a relation are sets`);
      // Rel(A′ → B′, R): the relation R on A′ × B′ (induced, or extended): its graph GR(R) ∩ (A′ × B′).
      if (this.isRelationTerm(G0)) {
        const R = await this.relation(G0, steps);
        const pairs = this.pairsOf(R.args[2]);
        let G: Term;
        if (pairs) {
          const kept: Term[] = [];
          for (const [a, b] of pairs) {
            const inside = await this.decide(op('and', op('in', a, A), op('in', b, B)));
            if (inside.value === 'True') kept.push(op('tuple', a, b));
            else if (inside.value !== 'False') throw new S4MError(`${shown}: whether ${show(op('tuple', a, b))} ∈ ${show(A)} × ${show(B)} is not known`);
          }
          G = op('finite', ...kept);
        } else G = op('inter', R.args[2], op('tprod', A, B));
        return <Extract<Term, { t: 'op' }>>op('rel', A, B, G);
      }
      const G = set(G0);
      if (!this.isSet(G)) throw new S4MError(`${shown}: ${show(G0)} is not a set of pairs`);
      // G ⊆ A × B: required.
      const pairs = this.pairsOf(G);
      if (pairs) {
        for (const [a, b] of pairs) {
          const inside = await this.decide(op('and', op('in', a, A), op('in', b, B)));
          if (inside.value === 'False') throw new S4MError(`${shown}: ${show(op('tuple', a, b))} ∉ ${show(A)} × ${show(B)}: the graph of a relation is a part of A × B`);
          if (inside.value !== 'True') throw new S4MError(`${shown}: whether ${show(op('tuple', a, b))} ∈ ${show(A)} × ${show(B)} is not known`);
        }
      } else if (G.t === 'op' && G.op === 'builder' && G.args[0].t === 'op' && G.args[0].op === 'tuple') {
        const within = await this.decide(op('subseteq', G.args[1], op('tprod', A, B)));
        if (within.value !== 'True') throw new S4MError(`${shown}: ${show(G.args[1])} ⊆ ${show(A)} × ${show(B)} ${within.value === 'False' ? 'is false' : 'is not known'}: the graph of a relation is a part of A × B`);
      } else if (!(G.t === 'op' && G.op === 'finite' && !G.args.length)) {
        throw new S4MError(`${shown}: the graph is given by its pairs, {(1, 2), …}, or by a condition, {(x, y) ∈ A × B | …}`);
      }
      return <Extract<Term, { t: 'op' }>>op('rel', A, B, G);
    }
    if (t.op === 'pow') {
      const e = this.expandDefinitions(t.args[1]);
      if (!(e.t === 'num' && e.p === -1n && e.q === 1n)) throw new S4MError(`${shown}: a relation has an inverse, R⁻¹, and no other power`);
      const R = await this.relation(t.args[0], steps);
      const [A, B, G] = R.args;
      const pairs = this.pairsOf(G);
      if (pairs) return <Extract<Term, { t: 'op' }>>op('rel', B, A, op('finite', ...pairs.map(([a, b]) => op('tuple', b, a))));
      const swapped = G.t === 'op' && G.op === 'builder' && G.args[0].t === 'op' && G.args[0].op === 'tuple' && G.args[0].args.length === 2
        ? op('builder', op('tuple', G.args[0].args[1], G.args[0].args[0]), op('tprod', B, A), G.args[2]) : null;
      if (!swapped) throw new S4MError(`${shown}: the inverse of this graph could not be written`);
      return <Extract<Term, { t: 'op' }>>op('rel', B, A, swapped);
    }
    if (t.op === 'relcompl') {
      const R = await this.relation(t.args[0], steps);
      const [A, B, G] = R.args;
      const [as, bs, pairs] = [this.elementsOf(A), this.elementsOf(B), this.pairsOf(G)];
      if (as && bs && pairs) {
        const inG = new Set(pairs.map(([a, b]) => key(fold(op('tuple', a, b)))));
        const out: Term[] = [];
        for (const a of as) for (const b of bs) if (!inG.has(key(fold(op('tuple', a, b))))) out.push(op('tuple', a, b));
        return <Extract<Term, { t: 'op' }>>op('rel', A, B, op('finite', ...out));
      }
      if (G.t === 'op' && G.op === 'builder') return <Extract<Term, { t: 'op' }>>op('rel', A, B, op('builder', G.args[0], op('tprod', A, B), op('not', G.args[2])));
      return <Extract<Term, { t: 'op' }>>op('rel', A, B, op('setminus', op('tprod', A, B), G));
    }
    if (t.op === 'compose') {
      // S ∘ R: R first; x (S ∘ R) z ⇔ ∃ y, x R y ∧ y S z.
      const [S, R] = [await this.relation(t.args[0], steps), await this.relation(t.args[1], steps)];
      const same = await this.decide(op('eq', R.args[1], S.args[0]));
      if (same.value !== 'True') throw new S4MError(`${shown}: the right set of ${show(t.args[1])}, ${show(R.args[1])}, is not the left set of ${show(t.args[0])}, ${show(S.args[0])}`);
      const [p, q] = [this.pairsOf(R.args[2]), this.pairsOf(S.args[2])];
      if (!p || !q) throw new S4MError(`${shown}: the composition is computed for finite graphs only, for now`);
      const out: Term[] = [];
      const seen = new Set<string>();
      for (const [a, b] of p) for (const [b2, c] of q) {
        if ((await this.decide(op('eq', b, b2))).value !== 'True') continue;
        const k = key(fold(op('tuple', a, c)));
        if (!seen.has(k)) { seen.add(k); out.push(op('tuple', a, c)); }
      }
      return <Extract<Term, { t: 'op' }>>op('rel', R.args[0], S.args[1], op('finite', ...out));
    }
    throw new S4MError(`${shown} is not a relation`);
  }

  /** GR(R), DL_R, DR_R, [x]_R: sets from a relation. */
  protected async relationSet(t: Extract<Term, { t: 'op' }>, steps: Proof[]): Promise<Term> {
    const R = await this.relation(t.args[0], steps);
    const [A, B, G] = R.args;
    if (t.op === 'relgraph') return G;
    const pairs = this.pairsOf(G);
    if (t.op === 'relclass') {
      const x = this.expandDefinitions(t.args[1]);
      const inA = await this.decide(op('in', x, A));
      if (inA.value !== 'True') throw new S4MError(`[${show(t.args[1])}]_${show(t.args[0])}: ${show(t.args[1])} ∉ ${show(A)}, the left set of ${show(t.args[0])}${inA.value === 'False' ? '' : ' (not proved)'}`);
      if (pairs) {
        const out: Term[] = [];
        for (const [a, b] of pairs) if ((await this.decide(op('eq', a, x))).value === 'True') out.push(b);
        return op('finite', ...out);
      }
      if (G.t === 'op' && G.op === 'builder' && G.args[0].t === 'op' && G.args[0].op === 'tuple') {
        const [u, v] = G.args[0].args as { name: string }[];
        const at = (w: Term): Term => (w.t === 'var' && w.name === u.name ? x : w.t === 'op' ? { ...w, args: w.args.map(at) } : w);
        return op('builder', { t: 'var', name: v.name }, B, at(G.args[2]));
      }
      throw new S4MError(`${show(t)}: not computed for this graph`);
    }
    // DL_R = {a ∈ A | ∃ b ∈ B, a R b}, DR_R = {b ∈ B | ∃ a ∈ A, a R b}.
    if (!pairs) throw new S4MError(`${show(t)}: computed for finite graphs only, for now`);
    const k = t.op === 'reldl' ? 0 : 1;
    const out: Term[] = [];
    const seen = new Set<string>();
    for (const p of pairs) if (!seen.has(key(fold(p[k])))) { seen.add(key(fold(p[k]))); out.push(p[k]); }
    return op('finite', ...out);
  }

  /** The relation terms of a statement, computed (after the analysis: see withAnalysis). */
  protected override async resolveAnalysis(t: Term, steps: Proof[]): Promise<Term> {
    if (t.t === 'op' && (t.op === 'relmake' || t.op === 'relcompl' || (t.op === 'pow' && this.isRelationTerm(t.args[0])) || (t.op === 'compose' && this.isRelationTerm(t)))) return this.relation(t, steps);
    if (t.t === 'op' && (t.op === 'relgraph' || t.op === 'reldl' || t.op === 'reldr' || t.op === 'relclass')) return this.relationSet(t, steps);
    return super.resolveAnalysis(t, steps);
  }

  /**
   * x R y, R(x, y): the pair in the graph, once x ∈ A and y ∈ B are proved (an
   * error otherwise: a relation says nothing outside its sets). R = S: the same
   * sets and the same graph. Done before the proposition is decided.
   */
  protected async withRelations(p: Term): Promise<Term> {
    if (p.t !== 'op') return p;
    if (p.op === 'holds') {
      const e = p.args[0];
      let R: Term | null = null, x: Term | null = null, y: Term | null = null;
      // x R y, read as a product x·R·y by the grammar.
      if (e.t === 'op' && (e.op === 'jmul' || e.op === 'mul') && e.args.length === 2 && e.args[0].t === 'op' && (e.args[0].op === 'jmul' || e.args[0].op === 'mul') && this.isRelationTerm(e.args[0].args[1])) {
        [x, R, y] = [e.args[0].args[0], e.args[0].args[1], e.args[1]];
      } else if (e.t === 'op' && e.op === 'apply' && e.args.length === 3 && this.isRelationTerm(e.args[0])) {
        [R, x, y] = e.args;
      }
      if (!R) throw new S4MError(`${show(e)} is not a proposition`);
      const rel = await this.relation(R, []);
      const [A, B, G] = rel.args;
      for (const [u, S, side] of [[x!, A, 'left'], [y!, B, 'right']] as const) {
        const a = await this.decide(op('in', u, S));
        if (a.value === 'False') throw new S4MError(`${show(x!)} ${show(R)} ${show(y!)}: ${show(u)} ∉ ${show(S)}, the ${side} set of ${show(R)}`);
        if (a.value !== 'True') throw new S4MError(`${show(x!)} ${show(R)} ${show(y!)}: ${show(u)} ∈ ${show(S)} (the ${side} set of ${show(R)}) is not known`);
      }
      return op('in', op('tuple', x!, y!), G);
    }
    if (p.op === 'eq' && this.isRelationTerm(p.args[0]) && this.isRelationTerm(p.args[1])) {
      const [R, S] = [await this.relation(p.args[0], []), await this.relation(p.args[1], [])];
      return op('and', op('eq', R.args[0], S.args[0]), op('and', op('eq', R.args[1], S.args[1]), op('eq', R.args[2], S.args[2])));
    }
    if (['and', 'or', 'not', 'implies', 'iff'].includes(p.op)) {
      const args: Term[] = [];
      for (const a of p.args) args.push(await this.withRelations(a));
      return { ...p, args };
    }
    return p;
  }

  /**
   * R is reflexive, symmetric, transitive…: every pair (or triple) of its
   * finite set tried, with a counterexample; for a graph given by a condition,
   * the universal statement proved for generic elements of the set.
   */
  protected async relationProperty(prop: Term): Promise<Answer | null> {
    if (prop.t !== 'op' || !prop.op.startsWith('is:') || prop.args.length !== 1 || !this.isRelationTerm(prop.args[0])) return null;
    const kind = prop.op.slice(3);
    // The properties of relations, from the catalogue: their operation (is:lefttotal) and how they are written.
    const relations = propertiesOf('relation');
    const said: Record<string, string> = {};
    for (const p of relations) {
      said[propertyOp(p).slice(3)] = p.name;
      for (const a of p.aliases ?? []) said[a] = a;
    }
    const KINDS = Object.keys(said);
    if (!KINDS.includes(kind)) {
      // A property a relation does not have a name for: an error, with the nearest name (a typo, most of the time).
      const distance = (u: string, v: string) => {
        const d = Array.from({ length: u.length + 1 }, (_, i) => [i, ...Array(v.length).fill(0)]);
        for (let j = 1; j <= v.length; j++) d[0][j] = j;
        for (let i = 1; i <= u.length; i++) for (let j = 1; j <= v.length; j++) d[i][j] = Math.min(d[i - 1][j] + 1, d[i][j - 1] + 1, d[i - 1][j - 1] + (u[i - 1] === v[j - 1] ? 0 : 1));
        return d[u.length][v.length];
      };
      const aliases = new Set(relations.flatMap((p) => p.aliases ?? []));
      const nearest = KINDS.filter((k) => !aliases.has(k)).map((k) => [k, distance(kind, k)] as const).sort((x, y) => x[1] - y[1])[0];
      const hint = nearest[1] <= 3 ? `did you mean "${said[nearest[0]] ?? nearest[0]}"? ` : '';
      throw new S4MError(`"${kind}" is not a property of relations: ${hint}(${relations.map((p) => p.name).join(', ')})`);
    }
    const R = await this.relation(prop.args[0], []);
    // In the reasons, a relation written out in full is called ℛ: "1 ℛ 4, not 4 ℛ 1".
    const name = prop.args[0].t === 'sym' ? show(prop.args[0]) : 'ℛ';
    const [A, B, G] = R.args;
    const internal = ['lefttotal', 'righttotal'].includes(kind) ? true : (await this.decide(op('eq', A, B))).value === 'True';
    if (!internal) {
      const word = show(prop).slice(show(prop.args[0]).length + 4);
      // A relation written out in full is not repeated: "this relation".
      const who = prop.args[0].t === 'sym' ? name : 'this relation';
      throw new S4MError(`"${word}" has no meaning for ${who}, which goes from ${show(A)} to ${show(B)}: it is a property of a relation on a set (the same set on both sides), so the question is neither true nor false`);
    }
    const yes = (holds: boolean, label: string, children: Proof[] = []): Answer => ({ value: holds ? 'True' : 'False', proof: { prop: holds ? prop : negationOf(prop), kind: 'decider', label, children } });
    // Combinations: equivalence, orders.
    const parts: Record<string, string[]> = { equivalence: ['reflexive', 'symmetric', 'transitive'], order: ['reflexive', 'antisymmetric', 'transitive'], strictorder: ['asymmetric', 'transitive'], totalorder: ['reflexive', 'antisymmetric', 'transitive', 'total'] };
    if (parts[kind]) {
      const children: Proof[] = [];
      for (const k of parts[kind]) {
        const a = await this.relationProperty(op('is:' + k, prop.args[0]));
        if (!a || a.value !== 'True') return a && a.value === 'False' ? yes(false, `${name} is not ${k}`, a.proof ? [a.proof] : []) : { value: 'Unknown', proof: a?.proof };
        if (a.proof) children.push(a.proof);
      }
      return yes(true, `${parts[kind].join(', ')}`, children);
    }
    const k = kind === 'antireflexive' ? 'irreflexive' : kind;
    const as = this.elementsOf(A), bs = this.elementsOf(B);
    // Finite sets: every element tried.
    if (as && bs) {
      const memo = new Map<string, boolean | null>();
      const rel = async (a: Term, b: Term): Promise<boolean | null> => {
        const id = key(fold(op('tuple', a, b)));
        if (!memo.has(id)) {
          const v = (await this.decide(op('in', op('tuple', a, b), G))).value;
          memo.set(id, v === 'True' ? true : v === 'False' ? false : null);
        }
        return memo.get(id)!;
      };
      const pair = (a: Term, b: Term) => `${show(a)} ${name} ${show(b)}`;
      const not = (a: Term, b: Term) => `not ${pair(a, b)}`;
      const same = async (a: Term, b: Term) => (await this.decide(op('eq', a, b))).value === 'True';
      const unknown: Answer = { value: 'Unknown', proof: { prop, kind: 'decider', label: 'whether some pairs are related is not known', children: [] } };
      if (k === 'reflexive' || k === 'irreflexive') {
        for (const a of as) {
          const r = await rel(a, a);
          if (r === null) return unknown;
          if (r !== (k === 'reflexive')) return yes(false, k === 'reflexive' ? not(a, a) : pair(a, a));
        }
        return yes(true, k === 'reflexive' ? `x ${name} x for every x ∈ ${show(A)}` : `never x ${name} x`);
      }
      if (k === 'lefttotal' || k === 'righttotal' || k === 'total') {
        if (k === 'total') {
          for (const a of as) for (const b of as) {
            const [r, s] = [await rel(a, b), await rel(b, a)];
            if (r === null || s === null) return unknown;
            if (!r && !s) return yes(false, `neither ${pair(a, b)} nor ${pair(b, a)}`);
          }
          return yes(true, `x ${name} y or y ${name} x for every x, y ∈ ${show(A)}`);
        }
        const [outer, inner] = k === 'lefttotal' ? [as, bs] : [bs, as];
        for (const a of outer) {
          let found = false;
          for (const b of inner) {
            const r = k === 'lefttotal' ? await rel(a, b) : await rel(b, a);
            if (r === null) return unknown;
            if (r) { found = true; break; }
          }
          if (!found) return yes(false, k === 'lefttotal' ? `${show(a)} is related to no element of ${show(B)}` : `no element of ${show(A)} is related to ${show(a)}`);
        }
        return yes(true, k === 'lefttotal' ? `every element of ${show(A)} is related to one of ${show(B)} at least` : `every element of ${show(B)} has an element of ${show(A)} related to it`);
      }
      if (k === 'symmetric' || k === 'antisymmetric' || k === 'asymmetric') {
        for (const a of as) for (const b of as) {
          const [r, s] = [await rel(a, b), await rel(b, a)];
          if (r === null || s === null) return unknown;
          if (k === 'symmetric' && r && !s) return yes(false, `${pair(a, b)}, ${not(b, a)}`);
          if (k === 'asymmetric' && r && s) return yes(false, (await same(a, b)) ? pair(a, a) : `${pair(a, b)} and ${pair(b, a)}`);
          if (k === 'antisymmetric' && r && s && !(await same(a, b))) return yes(false, `${pair(a, b)} and ${pair(b, a)}, with ${show(a)} ≠ ${show(b)}`);
        }
        return yes(true, k === 'symmetric' ? `x ${name} y ⇒ y ${name} x for every x, y ∈ ${show(A)}` : k === 'asymmetric' ? `x ${name} y ⇒ not y ${name} x` : `x ${name} y and y ${name} x ⇒ x = y`);
      }
      if (k === 'transitive' || k === 'antitransitive') {
        for (const a of as) for (const b of as) {
          const r = await rel(a, b);
          if (r === null) return unknown;
          if (!r) continue;
          for (const c of as) {
            const [s, t2] = [await rel(b, c), await rel(a, c)];
            if (s === null || t2 === null) return unknown;
            if (s && k === 'transitive' && !t2) return yes(false, `${pair(a, b)}, ${pair(b, c)}, ${not(a, c)}`);
            if (s && k === 'antitransitive' && t2) return yes(false, `${pair(a, b)}, ${pair(b, c)}, and ${pair(a, c)}`);
          }
        }
        return yes(true, k === 'transitive' ? `x ${name} y and y ${name} z ⇒ x ${name} z` : `x ${name} y and y ${name} z ⇒ not x ${name} z`);
      }
      return null;
    }
    // A finite graph on an infinite set: the pairs of the graph are all there is to look at.
    const pairs = this.pairsOf(G);
    if (pairs) {
      const inG = async (a: Term, b: Term) => { for (const [c, d] of pairs) if ((await this.decide(op('and', op('eq', c, a), op('eq', d, b)))).value === 'True') return true; return false; };
      const same = async (a: Term, b: Term) => (await this.decide(op('eq', a, b))).value === 'True';
      const pair = (a: Term, b: Term) => `${show(a)} ${name} ${show(b)}`;
      // reflexive, total, left-total, right-total: an infinite set is not covered by finitely many pairs.
      const infiniteSide = k === 'righttotal' ? B : A;
      if (['reflexive', 'total', 'lefttotal', 'righttotal'].includes(k)) {
        const c = await this.cardinalOf(infiniteSide);
        if (c && c.finite === undefined) {
          const said = k === 'reflexive' ? `x ${name} x for finitely many x at most` : k === 'total' ? `finitely many pairs cannot relate every two elements` : k === 'lefttotal' ? `finitely many elements of ${show(A)} at most are related to one` : `finitely many elements of ${show(B)} at most have one related to them`;
          return yes(false, `The graph is finite and ${show(infiniteSide)} is infinite: ${said}`, c.why);
        }
        return { value: 'Unknown', proof: { prop, kind: 'decider', label: `whether ${show(infiniteSide)} is finite is not known`, children: [] } };
      }
      for (const [a, b] of pairs) {
        if (k === 'irreflexive' && (await same(a, b))) return yes(false, pair(a, a));
        if (k === 'symmetric' && !(await inG(b, a))) return yes(false, `${pair(a, b)}, not ${pair(b, a)}`);
        if (k === 'asymmetric' && (await inG(b, a))) return yes(false, (await same(a, b)) ? pair(a, a) : `${pair(a, b)} and ${pair(b, a)}`);
        if (k === 'antisymmetric' && (await inG(b, a)) && !(await same(a, b))) return yes(false, `${pair(a, b)} and ${pair(b, a)}, with ${show(a)} ≠ ${show(b)}`);
        if (k === 'transitive' || k === 'antitransitive') {
          for (const [b2, c] of pairs) {
            if (!(await same(b, b2))) continue;
            const ac = await inG(a, c);
            if (k === 'transitive' && !ac) return yes(false, `${pair(a, b)}, ${pair(b, c)}, not ${pair(a, c)}`);
            if (k === 'antitransitive' && ac) return yes(false, `${pair(a, b)}, ${pair(b, c)}, and ${pair(a, c)}`);
          }
        }
      }
      const held: Record<string, string> = { irreflexive: `never x ${name} x`, symmetric: `x ${name} y ⇒ y ${name} x`, asymmetric: `x ${name} y ⇒ not y ${name} x`, antisymmetric: `x ${name} y and y ${name} x ⇒ x = y`, transitive: `x ${name} y and y ${name} z ⇒ x ${name} z`, antitransitive: `x ${name} y and y ${name} z ⇒ not x ${name} z` };
      if (held[k]) return yes(true, `${held[k]}: checked on the pairs of the graph, the only related ones`);
    }
    // A graph given by a condition: the statement for generic elements t, u, w of A.
    if (!(G.t === 'op' && G.op === 'builder' && G.args[0].t === 'op' && G.args[0].op === 'tuple')) return { value: 'Unknown', proof: { prop, kind: 'decider', label: 'decided for finite sets, or a graph given by a condition', children: [] } };
    const [vx, vy] = (G.args[0] as Extract<Term, { t: 'op' }>).args as { name: string }[];
    const P = (a: Term, b: Term): Term => {
      const at = (w: Term): Term => (w.t === 'var' && w.name === vx.name ? a : w.t === 'var' && w.name === vy.name ? b : w.t === 'op' ? { ...w, args: w.args.map(at) } : w);
      return at(G.args[2]);
    };
    const saved = this.kb.clone();
    try {
      const fresh = (base: string) => { let n = base; while (this.kb.symbols.has(n)) n += '_'; this.declare(n, 'generic', null, null); return sym(n); };
      const [t1, t2, t3] = [fresh('t'), fresh('u'), fresh('w')];
      for (const v of [t1, t2, t3]) await this.hypothesis(op('in', v, A));
      let given: Term[] = [], goal: Term;
      switch (k) {
        case 'reflexive': goal = P(t1, t1); break;
        case 'irreflexive': goal = op('not', P(t1, t1)); break;
        case 'symmetric': given = [P(t1, t2)]; goal = P(t2, t1); break;
        case 'antisymmetric': given = [P(t1, t2), P(t2, t1)]; goal = op('eq', t1, t2); break;
        case 'asymmetric': given = [P(t1, t2)]; goal = op('not', P(t2, t1)); break;
        case 'transitive': given = [P(t1, t2), P(t2, t3)]; goal = P(t1, t3); break;
        case 'antitransitive': given = [P(t1, t2), P(t2, t3)]; goal = op('not', P(t1, t3)); break;
        case 'total': goal = op('or', P(t1, t2), P(t2, t1)); break;
        default: return { value: 'Unknown', proof: { prop, kind: 'decider', label: 'decided for finite sets only, for now', children: [] } };
      }
      for (const g of given) await this.hypothesis(g);
      let a = await this.decide(goal);
      // Total: t R u, or else (assumed false) u R t.
      if (k === 'total' && a.value !== 'True') {
        const first = await this.decide(P(t1, t2));
        if (first.value === 'True') a = first;
        else {
          await this.hypothesis(op('not', P(t1, t2)));
          const second = await this.decide(P(t2, t1));
          if (second.value === 'True') a = { value: 'True', proof: { prop: goal, kind: 'decider', label: `if not ${show(P(t1, t2))}, then ${show(P(t2, t1))}`, children: second.proof ? [second.proof] : [] } };
        }
      }
      const statement = `${given.length ? `${given.map(show).join(' and ')} ⇒ ` : ''}${show(goal)}, for every ${[t1, t2, t3].slice(0, k === 'transitive' || k === 'antitransitive' ? 3 : k === 'reflexive' || k === 'irreflexive' ? 1 : 2).map(show).join(', ')} ∈ ${show(A)}`;
      if (a.value === 'True') return yes(true, statement, a.proof ? [a.proof] : []);
      if (a.value === 'False' || a.value === 'Independent') return yes(false, `not: ${statement}`, a.proof ? [a.proof] : []);
      return { value: 'Unknown', proof: { prop, kind: 'decider', label: `${statement}: not decided`, children: a.proof ? [a.proof] : [] } };
    } finally {
      this.kb.restore(saved);
    }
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
    // n is prime, ¬(n is prime), n a number (inside a set in comprehension, say).
    const inner = p.t === 'op' && p.op === 'not' ? p.args[0] : p;
    if (inner.t === 'op' && inner.op === 'is:prime' && inner.args[0].t === 'num') {
      const a = this.primeAnswer(inner, inner.args[0]);
      if (a && inner !== p) return { ...a, value: a.value === 'True' ? 'False' : a.value === 'False' ? 'True' : a.value };
      if (a) return a;
    }
    // P ∧ Q, P ∨ Q with a primality or a divisibility in them: each part decided.
    const hasDivides = (u: Term): boolean => u.t === 'op' && (u.op === 'divides' || u.args.some(hasDivides));
    const hasPrime = (u: Term): boolean => u.t === 'op' && (u.op === 'is:prime' || u.args.some(hasPrime));
    const lattice = (u: Term): boolean => u.t === 'op' && ((u.op === 'in' && u.args[1].t === 'op' && u.args[1].op === 'affset') || u.args.some(lattice));
    if (p.t === 'op' && (p.op === 'and' || p.op === 'or') && (hasPrime(p) || hasDivides(p) || lattice(p))) {
      const parts = await Promise.all(p.args.map((u) => this.decideResolved(u)));
      const all = p.op === 'and' ? 'True' : 'False';
      const decisive = parts.find((a) => a.value !== all && (a.value === 'True' || a.value === 'False'));
      if (decisive) return { value: decisive.value, proof: decisive.proof && { prop: decisive.value === 'False' ? negationOf(p) : p, kind: 'decider', label: p.op === 'and' ? 'one part fails' : 'one part holds', children: [decisive.proof] } };
      if (parts.every((a) => a.value === all)) return { value: all, proof: { prop: all === 'True' ? p : negationOf(p), kind: 'decider', label: p.op === 'and' ? 'each part holds' : 'no part holds', children: parts.map((a) => a.proof!).filter(Boolean) } };
    }
    // a ∣ b met after the definitions were expanded (in the condition of a set, say): b ∈ aℤ.
    if (hasDivides(p)) {
      const rewritten = this.resolveOperators(p);
      if (key(rewritten) !== key(p)) return this.decideResolved(rewritten);
    }
    // b ∈ {a, b, c}: b is one of the elements listed.
    if (p.t === 'op' && p.op === 'in' && p.args[1].t === 'op' && p.args[1].op === 'finite' && p.args[1].args.some((e) => key(e) === key(p.args[0]))) {
      return { value: 'True', proof: { prop: p, kind: 'decider', label: 'Definition of a listed set: one of its elements', children: [] } };
    }
    const tuples = await this.decideTuples(p);
    if (tuples) return tuples;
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
  /**
   * about ƒ(x ↦ x^3), about f ∘ g, about (1, 2, 3): the function is named for
   * the time of the study (g, h, φ…, a name not taken), then forgotten.
   */
  private async aboutTerm(expr: Term, all: boolean): Promise<string> {
    this.checkDeclared(expr);
    const steps: Proof[] = [];
    const value = this.derivedValue(await this.resolveAnalysis(await this.withCompositions(fold(this.numberProducts(this.indexed(expr))), steps), steps));
    const isTuple = value.t === 'op' && value.op === 'tuple';
    if (!isLambda(value) && !isTuple) throw new S4MError(`about ${show(expr)}: about takes a name, or a function (ƒ(x ↦ …), f ∘ g, a tuple)`);
    const name = ['g', 'h', 'φ', 'ψ', 'g1', 'g2', 'g3'].find((n) => !this.kb.symbols.has(n) && !symbolsOf(expr).has(n)) ?? 'φ_';
    const saved = this.kb.clone();
    try {
      if (isLambda(value)) await this.defineFunction(name, value);
      else this.declare(name, 'defined', null, value);
      const text = await this.about(name, all);
      // The first line says what the name stands for, rather than a definition the user did not write.
      const lines = text.split('\n');
      lines[0] = lines[0].replace(new RegExp(`^${name} := (.*)   \\[definition, [^\\]]*\\]$`), `${name} = $1${key(expr) === key(value) || expr.t === 'op' && expr.op === 'lambda' ? '' : `, ${show(expr)}`}`);
      if (this.lastTable) this.lastTable.before = this.lastTable.before?.map((l, i) => (i === 0 ? lines[0] : l));
      return [...lines, ...(steps.length ? ['where:', ...steps.map(renderProof)] : [])].join('\n');
    } finally {
      this.kb.restore(saved);
    }
  }

  private async about(name: string, all: boolean): Promise<string> {
    const info = this.kb.symbols.get(name);
    if (!info) throw new S4MError(`${name} is not declared`);
    const at = formatRefs(this.kb.refStyle, [info.at]);
    const lines: string[] = [];
    if (info.sort) lines.push(`${name} : ${info.sort}   [declaration, ${at}]`);
    if (info.kind === 'defined' && info.value) {
      const value = info.shownAs ?? show(info.value);
      lines.push(`${name} := ${value}   [definition, ${at}]`);
      // A relation: its sets, its graph, its domains.
      if (info.value.t === 'op' && info.value.op === 'rel') {
        const [A, B, G] = info.value.args;
        lines.push(`Left set: ${show(A)}`, `Right set: ${show(B)}`, `GR(${name}) = ${show(G)}`);
        for (const o of ['reldl', 'reldr']) {
          const d = await this.relationSet(op(o, sym(name)) as Extract<Term, { t: 'op' }>, []).catch(() => null);
          if (d) lines.push(`${show(op(o, sym(name)))} = ${show(d)}`);
        }
      }
      // A tuple: a function from ⟦1, n⟧ onto the set of its components.
      if (info.value.t === 'op' && info.value.op === 'tuple') {
        const n = info.value.args.length;
        lines.push(`Src_${name} = ⟦1, ${n}⟧`, `Tgt_${name} = Im_${name} = ${show(op('finite', ...info.value.args))}`, `len(${name}) = ${n}`);
      }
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
    // A relation: its properties.
    if (info.kind === 'defined' && info.value && info.value.t === 'op' && info.value.op === 'rel') {
      const held: string[] = [], not: string[] = [], open: string[] = [];
      const internal = (await this.decide(op('eq', info.value.args[0], info.value.args[1]))).value === 'True';
      const kinds = internal
        ? ['reflexive', 'irreflexive', 'symmetric', 'antisymmetric', 'asymmetric', 'transitive', 'total', 'equivalence', 'order', 'strictorder', 'totalorder']
        : ['lefttotal', 'righttotal'];
      for (const k of kinds) {
        const a = await this.relationProperty(op('is:' + k, sym(name))).catch(() => null);
        const word = show(op('is:' + k, sym(name))).slice(name.length + 4);
        (a?.value === 'True' ? held : a?.value === 'False' ? not : open).push(word);
      }
      if (held.length) lines.push(`${name} is ${held.join(', ')}`);
      if (not.length) lines.push(`${name} is not ${not.join(', ')}`);
      if (open.length) lines.push(`Not decided: ${open.join(', ')}`);
    }
    // A tuple, or a function on a finite set: its graph is its points (k, f(k)).
    if (info.kind === 'defined' && info.value && !this.lastTable && !this.lastGraph && (isLambda(info.value) || (info.value.t === 'op' && info.value.op === 'tuple'))) {
      try {
        const g = await this.discreteCurve(sym(name), op('keep'));
        if (g) {
          this.lastGraph = g;
          lines.push(`Graph: ${g.points.length} point${g.points.length > 1 ? 's' : ''}, drawn in the notebook`);
        }
      } catch (e) {
        if (e instanceof S4MError) lines.push(`Graph: not drawn (${e.message.replace(/^graph\([^)]*\): /, '')})`);
        else throw e;
      }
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
