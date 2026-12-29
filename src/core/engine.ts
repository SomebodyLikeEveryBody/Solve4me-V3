/*
 * Executes S4M statements one by one, top to bottom, like a script.
 * Each statement is atomic: if it fails, the context is left unchanged.
 */
import { approximateExact, approximateNumber, expandPolynomial, complexSquareRoots, differenceIsZero, evaluate, factorOver, roundNumber, type Rounding } from '../cas/giac';
import { parseStatement, type Statement } from '../syntax/parse';
import { formatRefs, KB, type Proof, type RefStyle } from './kb';
import { assertFact, Contradiction, decideProp, makeTheorem, type Answer } from './prover';
import { canonical, fold, formatDecimal, isGround, isPolynomial, key, num, op, replaceSymbols, show, sym, symbolsOf, type Term } from './terms';
import { finiteSet } from './deciders';
import { approximateSet, approximationOf, solve, SolveError, type Solutions } from './solve';

export class S4MError extends Error {}

export class Engine {
  readonly kb = new KB();
  /** Statements executed so far (empty lines and comments excluded). */
  private count = 0;
  /** How the current statement is referred to: its number, or its script line. */
  private at = 0;

  /** Refer to statements by script line ('line') instead of execution number. */
  set references(style: RefStyle) {
    this.kb.refStyle = style;
  }

  /** Number of statements executed so far: the next one will be number count + 1. */
  get executed(): number {
    return this.count;
  }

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

  private async execute(st: Statement): Promise<string> {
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
        // ℝ - {1} is ℝ ∖ {1}; ℝ + 1 is refused.
        let value = this.resolveOperators(st.value);
        let shownAs: string | undefined;
        if (containsRounding(st.value)) {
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
        const a = await this.decide(st.prop);
        return formatAnswer(a);
      }
      case 'why': {
        const a = await this.decide(st.prop);
        // Show the question as the user wrote it: x > 0 rather than the internal 0 < x,
        // 2*a = 84 rather than 84 = 84 once a's definition is expanded.
        const asProved = canonical(await this.resolveRounding(this.expandDefinitions(st.prop)));
        const written = this.resolveOperators(st.prop); // E - {0} is shown E ∖ {0}
        if (a.proof && key(a.proof.prop) === key(asProved)) a.proof = { ...a.proof, prop: written };
        // A "False" is explained by the proof of the negation, which is what is stated: x ≤ 1 for x > 1.
        if (a.value === 'False' && a.proof) a.proof = { ...a.proof, prop: negationOf(written), text: undefined };
        return explain(a);
      }
      case 'eval': {
        this.checkDeclared(st.expr);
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
        // A set is shown as it stands, each element simplified: {1 + 1, 3} → {2, 3}.
        // A finite set of numbers is computed: [0, 3[ ∩ ℕ → {0, 1, 2}.
        if (this.isSet(value)) return show(finiteSet(value) ?? (await this.simplifyElements(value)));
        // Exact arithmetic on rationals is done here; anything else goes to Giac.
        return value.t === 'num' ? show(value) : evaluate(value);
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

  private declare(name: string, kind: 'generic' | 'defined', sort: string | null, value: Term | null): void {
    const prev = this.kb.symbols.get(name);
    if (prev) throw new S4MError(`${name} is already declared (${formatRefs(this.kb.refStyle, [prev.at])})`);
    this.kb.symbols.set(name, { name, kind, sort, value, order: this.count, at: this.at });
  }

  private checkDeclared(t: Term): void {
    for (const n of symbolsOf(t)) {
      if (!this.kb.symbols.has(n)) throw new S4MError(`${n} is not declared`);
    }
  }

  private expandDefinitions(t: Term): Term {
    const values = new Map<string, Term>();
    for (const s of this.kb.symbols.values()) if (s.kind === 'defined' && s.value) values.set(s.name, s.value);
    // A definition may use earlier ones (c := a + b): replace until none is left.
    // Terminates: a definition only refers to objects declared before it.
    let e = t;
    for (let prev = ''; values.size && key(e) !== prev; ) {
      prev = key(e);
      e = replaceSymbols(e, values);
    }
    return this.resolveOperators(e);
  }

  /**
   * Operators whose meaning depends on their operands: a - b between two sets
   * is the set difference a ∖ b. A set on one side only is a non-sense.
   */
  private resolveOperators(t: Term): Term {
    if (t.t !== 'op') return t;
    const args = t.args.map((a) => this.resolveOperators(a));
    if (t.op === 'sub') {
      const [l, r] = args.map((a) => this.isSet(a));
      if (l && r) return op('setminus', args[0], args[1]);
      if (l || r) throw new S4MError(`Non-sense: ${show(t)} subtracts a number and a set`);
    }
    if (['add', 'mul', 'div', 'pow', 'neg'].includes(t.op) && args.some((a) => this.isSet(a))) {
      throw new S4MError(`Non-sense: ${show(t)} is an arithmetic operation on a set (∪, ∩ and ∖ are the operations on sets)`);
    }
    if (['union', 'inter', 'setminus'].includes(t.op) && !args.every((a) => this.isSet(a))) {
      throw new S4MError(`Non-sense: ${show(t)} needs two sets`);
    }
    return { t: 'op', op: t.op, args };
  }

  /** The elements of the finite sets in a set expression, simplified (by Giac when they are not plain numbers). */
  private async simplifyElements(t: Term): Promise<Term> {
    if (t.t !== 'op') return t;
    if (t.op === 'finite') {
      const items: Term[] = [];
      for (const e of t.args) {
        const v = e.t === 'num' ? e : fold(e); // a number keeps its decimal writing (approx)
        // An approximated complex number (1.414 - 3.142ⅈ) is kept as written too.
        if (v.t === 'num' || (isAlgebraicForm(v) && hasDecimals(v)) || symbolsOf(v).size || this.isSet(v)) items.push(v);
        else {
          const st = parseStatement(await evaluate(v));
          items.push(st.kind === 'eval' ? st.expr : v);
        }
      }
      return op('finite', ...items);
    }
    return { t: 'op', op: t.op, args: await Promise.all(t.args.map((a) => this.simplifyElements(a))) };
  }

  /** Whether a term denotes a set: a set construct, or an object declared as one. */
  private isSet(t: Term): boolean {
    if (t.t === 'set') return true;
    if (t.t === 'op') return ['icc', 'ioo', 'ico', 'ioc', 'finite', 'Pow', 'FA', 'Fun', 'setminus', 'union', 'inter', 'solve', 'nsolve'].includes(t.op);
    if (t.t !== 'sym') return false;
    const info = this.kb.symbols.get(t.name);
    if (info?.sort === 'Set') return true;
    if (info?.kind === 'defined' && info.value) return this.isSet(info.value);
    // Declared as a part of something: E ∈ 𝒫(S).
    return this.kb.hyps.some((h) => h.prop.t === 'op' && h.prop.op === 'in' && h.prop.args[0].t === 'sym'
      && h.prop.args[0].name === t.name && h.prop.args[1].t === 'op' && h.prop.args[1].op === 'Pow')
      // Let E ⊆ ℝ: E is a set.
      || this.kb.hyps.some((h) => h.prop.t === 'op' && (h.prop.op === 'subseteq' || h.prop.op === 'subsetneq')
        && h.prop.args[0].t === 'sym' && h.prop.args[0].name === t.name);
  }

  /**
   * Primitive functions are maps with a domain: evaluating outside it is an
   * error, and so is not being able to prove that the argument is inside.
   */
  private async checkDomains(t: Term): Promise<void> {
    if (t.t !== 'op') return;
    // solve(P), nsolve(P): P is an equation in its unknown, which solve itself deals with.
    if (t.op === 'solve' || t.op === 'nsolve') return;
    for (const a of t.args) await this.checkDomains(a);
    const [a, b] = t.args;
    if (t.op === 'fn:sqrt') {
      await this.require(op('le', num(0n), a), `√ needs ${show(a)} ≥ 0`, async () =>
        isGround(a) && a.t === 'num' ? ` In ℂ, the numbers whose square is ${show(a)} are ${await complexSquareRoots(a)}.` : '');
    }
    if (t.op === 'fn:ln') await this.require(op('lt', num(0n), a), `ln needs ${show(a)} > 0`);
    // approx of a set (solve(…) included) is checked element by element, when it is computed.
    if (t.op === 'fn:approx' && !this.isSet(a)) {
      this.positiveInteger(b, 'approx: number of significant digits', 1);
      const generic = [...symbolsOf(a)];
      if (generic.length) throw new S4MError(`approx: a closed expression is expected (${generic.join(', ')} has no value)`);
    }
    if (isRounding(t) && t.op !== 'fn:approx') {
      this.places(b, t.op.slice(3)); // the number of decimals must be a natural number
      // For a closed expression, Giac checks that it is real; otherwise it must be proved.
      if (symbolsOf(a).size > 0) await this.require(op('in', a, { t: 'set', name: 'R' }), `${t.op.slice(3)} needs ${show(a)} ∈ ℝ`);
    }
    if (t.op === 'div') await this.require(op('neq', b, num(0n)), `division needs ${show(b)} ≠ 0`);
  }

  /** Replaces every rounding of a closed expression by its exact value (a rational). */
  private async resolveRounding(t: Term): Promise<Term> {
    if (t.t !== 'op') return t;
    const args = await Promise.all(t.args.map((a) => this.resolveRounding(a)));
    const node: Term = fold({ t: 'op', op: t.op, args });
    // approx of a set: each element and bound approximated (another set, of decimals).
    if (node.t === 'op' && node.op === 'fn:approx' && this.isSet(args[0])) {
      try {
        return await approximateSet(args[0], this.positiveInteger(args[1], 'approx: number of significant digits', 1));
      } catch {
        throw new S4MError(`approx: the elements and bounds of ${show(args[0])} must be real numbers with a value`);
      }
    }
    if (node.t === 'op' && node.op === 'fn:approx' && symbolsOf(args[0]).size === 0) {
      // A real number becomes a rational (shown with its decimals at top level); a complex one a + b·ⅈ in decimals.
      const value = await approximateNumber(args[0], this.positiveInteger(args[1], 'approx: number of significant digits', 1));
      return value.t === 'num' ? fold({ t: 'num', p: value.p, q: value.q }) : value;
    }
    // solve(P): the set of solutions, as a value (Let S := solve(x² = 4) gives {-2, 2}).
    if (node.t === 'op' && node.op === 'solve') {
      const unknown = args[1]?.t === 'sym' ? args[1].name : null;
      return (await this.solutions(t.args[0], unknown, true)).set;
    }
    // nsolve(P, n): the certified decimal solutions, as a value.
    if (node.t === 'op' && node.op === 'nsolve') {
      const unknown = args[2]?.t === 'sym' ? args[2].name : null;
      const digits = this.positiveInteger(args[1], 'nsolve: number of significant digits', 1);
      return (await this.solutions(t.args[0], unknown, true, digits)).set;
    }
    if (isRounding(node) && symbolsOf(args[0]).size === 0) {
      const kind = node.op.slice(3) as Rounding;
      const value = await roundNumber(args[0], kind, this.places(args[1], kind));
      return value.t === 'num' ? fold({ t: 'num', p: value.p, q: value.q }) : value; // reduced: 314/100 → 157/50
    }
    return node;
  }

  /**
   * The decimal form of a computed rounding at top level: round(√2, 3) → 1.414,
   * approx(π) → 3.141592654 (trailing zeros dropped). Undefined otherwise.
   */
  private async decimalText(e: Term, value: Term): Promise<string | undefined> {
    if (e.t !== 'op') return undefined;
    // A complex number a + b·ⅈ: its parts already carry their decimals.
    if (value.t !== 'num') return (e.op === 'fn:approx' || isRounding(e)) && isAlgebraicForm(value) ? show(value) : undefined;
    if (e.op === 'fn:approx') {
      const { places } = await approximateExact(e.args[0], this.positiveInteger(e.args[1], 'approx: number of significant digits', 1));
      const text = formatDecimal(value, places);
      return text.includes('.') ? text.replace(/\.?0+$/, '') : text;
    }
    if (isRounding(e)) return formatDecimal(value, this.places(e.args[1], e.op.slice(3)));
    return undefined;
  }

  private places(t: Term, fn: string): number {
    return this.positiveInteger(t, `${fn}: number of decimal places`, 0);
  }

  private positiveInteger(t: Term, what: string, min: number): number {
    const MAX = 1000;
    if (t.t !== 'num' || t.q !== 1n || t.p < BigInt(min) || t.p > BigInt(MAX)) {
      throw new S4MError(`${what} must be an integer between ${min} and ${MAX} (got ${show(t)})`);
    }
    return Number(t.p);
  }

  private async require(prop: Term, need: string, hint?: () => Promise<string>): Promise<void> {
    let a = decideProp(this.kb, prop);
    if (a.value === 'Unknown') a = (await this.decideByFactoring(prop)) ?? a; // 1/(x² - 1) with x ≠ ±1
    if (a.value === 'True') return;
    const extra = a.value === 'False' && hint ? await hint() : '';
    throw new S4MError(a.value === 'False' ? `${need}, which is false.${extra}` : `${need}, which is not proved.`);
  }

  private async hypothesis(prop: Term): Promise<void> {
    const e = this.expandDefinitions(prop);
    const p = containsRounding(e) ? await this.resolveRounding(e) : e;
    this.kb.hyps.push({ prop: p, at: this.at });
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
  private async separateHypothesis(p: Term): Promise<void> {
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
  private async solveHypothesis(p: Term, proof: Proof): Promise<void> {
    if (p.t !== 'op' || !['eq', 'lt', 'le', 'gt', 'ge'].includes(p.op)) return;
    const objects = [...symbolsOf(p)];
    if (objects.length !== 1 || this.kb.symbols.get(objects[0])?.kind !== 'generic') return;
    const d = op('sub', p.args[0], p.args[1]);
    if (!isPolynomial(d) || !(await this.nonLinear(d))) return;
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
  private async nonLinear(d: Term): Promise<boolean> {
    const has = (t: Term): boolean => t.t === 'op' && (t.op === 'pow' || (t.op === 'mul' && t.args.filter((a) => symbolsOf(a).size > 0).length > 1) || t.args.some(has));
    return has(d);
  }

  /**
   * solve: the unknown is the only object of the proposition, or the one named
   * after "for"; it must be declared. `expanded`: the proposition already has its
   * definitions replaced (solve(…) used as a value).
   */
  private async solutions(prop: Term, unknown: string | null, expanded = false, digits?: number): Promise<Solutions> {
    const objects = [...symbolsOf(prop)];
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
    try {
      return await solve({ kb: this.kb, decide: (q) => this.decideExpanded(q) }, p, prop, x, value, digits);
    } catch (e) {
      if (e instanceof SolveError) throw new S4MError(e.message);
      throw e;
    }
  }

  private async decide(prop: Term): Promise<Answer> {
    this.checkDeclared(prop);
    const answer = await this.decideExpanded(this.expandDefinitions(prop));
    return this.withDefinitions(answer, prop);
  }

  /** Decides a proposition whose definitions are already replaced: every step, Giac included. */
  private async decideExpanded(e: Term): Promise<Answer> {
    let p = e;
    // Same rule as for evaluation: no question about 1/x unless x ≠ 0 is proved.
    // It also keeps the algebra step below sound ((x²-1)/(x-1) = x+1 only for x ≠ 1).
    await this.checkDomains(p);
    p = await this.resolveRounding(p); // round(π, 2) > 3 is decided on 157/50 > 3
    let answer = decideProp(this.kb, p);
    if (answer.value === 'Unknown') answer = (await this.decideByAlgebra(p)) ?? answer;
    if (answer.value === 'Unknown') answer = (await this.decideByFactoring(p)) ?? answer;
    return answer;
  }

  /** The question was decided on a := 42 replaced by 42: the definition is part of the proof. */
  private withDefinitions(decided: Answer, prop: Term): Answer {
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
  private definitionsUsed(t: Term): Proof[] {
    const proofs: Proof[] = [];
    const seen = new Set<string>();
    const visit = (u: Term): void => {
      for (const name of symbolsOf(u)) {
        const s = this.kb.symbols.get(name);
        if (seen.has(name) || s?.kind !== 'defined' || !s.value) continue;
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
  private async decideByAlgebra(p: Term): Promise<Answer | null> {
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
   * A polynomial relation decided on its factored form: x² - 1 ≠ 0 becomes
   * (x - 1)·(x + 1) ≠ 0, which the sign rules settle from x ≠ 1 and x ≠ -1.
   * Giac factors (over ℚ, then over ℝ), and the factorization is checked
   * (the difference simplifies to 0) before it is used. Here, between two
   * statements, Giac can be called; the proof search itself never calls it.
   */
  /**
   * The factored form of a polynomial with objects, checked (the difference
   * simplifies to 0); null if it is not a product once factored.
   * Over ℚ for any number of objects; over ℝ (by the roots) for one object only.
   */
  private async factored(d: Term): Promise<Term | null> {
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
  private async factorHypothesis(p: Term, proof: Proof): Promise<void> {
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

  private async decideByFactoring(p: Term): Promise<Answer | null> {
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

  private unset(name: string): string {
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

  private declaredAfter(s: string, root: string): boolean {
    return (this.kb.symbols.get(s)?.order ?? 0) >= (this.kb.symbols.get(root)?.order ?? 0);
  }
}

/** round, floor, ceil and approx: functions computed exactly, by Giac, once their argument is closed. */
function isRounding(t: Term): t is Extract<Term, { t: 'op' }> {
  return t.t === 'op' && (t.op === 'fn:round' || t.op === 'fn:floor' || t.op === 'fn:ceil' || t.op === 'fn:approx');
}

/** Something computed once, at the statement: a rounding, approx, or solve(…). */
function containsRounding(t: Term): boolean {
  if (t.t !== 'op') return false;
  return t.op === 'solve' || t.op === 'nsolve' || t.args.some(containsRounding) || isRounding(t);
}

function proofMentions(p: Proof, mentions: (t: Term) => boolean): boolean {
  return mentions(p.prop) || p.children.some((c) => proofMentions(c, mentions));
}

// ------------------------------------------------------------------ output

function formatAnswer(a: Answer): string {
  if (a.value === 'Independent' && a.witnesses) {
    const fmt = (m: Map<string, Term>) => [...m].map(([k, v]) => `${k} = ${show(v)}`).join(', ');
    return `Independent — true for ${fmt(a.witnesses.whenTrue)}, false for ${fmt(a.witnesses.whenFalse)}`;
  }
  return a.value;
}

function explain(a: Answer): string {
  if (a.proof) return `${a.value}\n${renderProof(a.proof)}`;
  if (a.refutation) {
    const c = a.refutation;
    return `${a.value}, by contradiction: assuming it leads to ${show(readable(c.fact.prop))}, which ${c.reason}.\n${renderProof(c.fact.proof)}`;
  }
  if (a.value === 'Independent') return `${formatAnswer(a)}\nThe hypotheses do not settle it.`;
  return `${a.value}\nNo proof or refutation found with the available theorems.`;
}

function explainContradiction(c: Contradiction): string {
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
const KIND_LABEL: Record<Proof['kind'], (p: Proof) => string> = {
  hyp: (p) => p.label,
  // A base theorem by its statement; a theorem of the user by its name, which they chose.
  thm: (p) => p.rule ?? p.label,
  admitted: (p) => p.rule ?? `${p.label} (admitted)`,
  decider: (p) => p.label,
  absurd: (p) => p.label,
};

/** 0 < p is written p > 0: a number on the left of a comparison reads backwards. */
function readable(t: Term): Term {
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
function isProduct(t: Term): boolean {
  if (t.t !== 'op') return false;
  if (t.op === 'neg') return isProduct(t.args[0]);
  if (t.op === 'pow') return t.args[1].t === 'num' && t.args[1].p > 1n && symbolsOf(t.args[0]).size > 0;
  if (t.op !== 'mul') return false;
  const factors = (u: Term): Term[] => (u.t === 'op' && u.op === 'mul' ? u.args.flatMap(factors) : [u]);
  const nonConstant = factors(t).filter((f) => symbolsOf(f).size > 0);
  return nonConstant.length >= 2 || nonConstant.some(isProduct);
}

/** ¬P, written as a reader would: ¬(x > 1) is x ≤ 1, ¬(a = b) is a ≠ b. */
function negationOf(p: Term): Term {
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
function hasDecimals(t: Term): boolean {
  return t.t === 'num' ? t.decimals !== undefined : t.t === 'op' && t.args.some(hasDecimals);
}

/** Whether a term is a computed a + b·ⅈ: numbers, ⅈ, and + − · between them. */
function isAlgebraicForm(t: Term): boolean {
  const only = (u: Term): boolean => u.t === 'num' || (u.t === 'op' && (u.op === 'imag' || (['add', 'sub', 'mul', 'neg'].includes(u.op) && u.args.every(only))));
  const hasImag = (u: Term): boolean => u.t === 'op' && (u.op === 'imag' || u.args.some(hasImag));
  return only(t) && hasImag(t);
}
