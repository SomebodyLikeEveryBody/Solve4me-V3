/*
 * Executes S4M statements one by one, top to bottom, like a script.
 * Each statement is atomic: if it fails, the context is left unchanged.
 */
import { approximateExact, complexSquareRoots, differenceIsZero, evaluate, factorOver, roundExact, type Rounding } from '../cas/giac';
import { parseStatement, type Statement } from '../syntax/parse';
import { formatRefs, KB, type Proof, type RefStyle } from './kb';
import { assertFact, Contradiction, decideProp, makeTheorem, type Answer } from './prover';
import { canonical, fold, formatDecimal, isGround, key, num, op, replaceSymbols, show, sym, symbolsOf, type Term } from './terms';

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
      this.kb.theorems.push(makeTheorem(st.name, st.vars, st.body, st.forward, false));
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
        for (const n of st.names) await this.hypothesis(op('in', sym(n), set));
        if (st.cond) {
          this.checkDeclared(st.cond);
          await this.hypothesis(st.cond);
        }
        // Echo: the declaration as the engine understood it, in mathematical notation.
        return `Let ${st.names.join(', ')} ∈ ${show(set)}${st.cond ? ` such that ${show(st.cond)}` : ''}`;
      }
      case 'let-sort':
        this.declare(st.name, 'generic', st.sort, null);
        return `Let ${st.name} : ${st.sort}`;
      case 'let-def': {
        this.checkDeclared(st.value);
        let value = st.value;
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
        this.kb.theorems.push(makeTheorem(st.name, st.vars, st.body, st.forward, true));
        return `Theorem ${st.name} admitted (not proved).`;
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
        const asProved = key(canonical(await this.resolveRounding(this.expandDefinitions(st.prop))));
        if (a.proof && key(a.proof.prop) === asProved) a.proof = { ...a.proof, prop: st.prop };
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
        // Exact arithmetic on rationals is done here; anything else goes to Giac.
        return value.t === 'num' ? show(value) : evaluate(value);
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
    if (['union', 'inter', 'setminus'].includes(t.op) && !args.every((a) => this.isSet(a))) {
      throw new S4MError(`Non-sense: ${show(t)} needs two sets`);
    }
    return { t: 'op', op: t.op, args };
  }

  /** Whether a term denotes a set: a set construct, or an object declared as one. */
  private isSet(t: Term): boolean {
    if (t.t === 'set') return true;
    if (t.t === 'op') return ['icc', 'ioo', 'ico', 'ioc', 'finite', 'Pow', 'FA', 'Fun', 'setminus', 'union', 'inter'].includes(t.op);
    if (t.t !== 'sym') return false;
    const info = this.kb.symbols.get(t.name);
    if (info?.sort === 'Set') return true;
    if (info?.kind === 'defined' && info.value) return this.isSet(info.value);
    // Declared as a part of something: E ∈ 𝒫(S).
    return this.kb.hyps.some((h) => h.prop.t === 'op' && h.prop.op === 'in' && h.prop.args[0].t === 'sym'
      && h.prop.args[0].name === t.name && h.prop.args[1].t === 'op' && h.prop.args[1].op === 'Pow');
  }

  /**
   * Primitive functions are maps with a domain: evaluating outside it is an
   * error, and so is not being able to prove that the argument is inside.
   */
  private async checkDomains(t: Term): Promise<void> {
    if (t.t !== 'op') return;
    for (const a of t.args) await this.checkDomains(a);
    const [a, b] = t.args;
    if (t.op === 'fn:sqrt') {
      await this.require(op('le', num(0n), a), `√ needs ${show(a)} ≥ 0`, async () =>
        isGround(a) && a.t === 'num' ? ` In ℂ, the numbers whose square is ${show(a)} are ${await complexSquareRoots(a)}.` : '');
    }
    if (t.op === 'fn:ln') await this.require(op('lt', num(0n), a), `ln needs ${show(a)} > 0`);
    if (t.op === 'fn:approx') {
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
    if (node.t === 'op' && node.op === 'fn:approx' && symbolsOf(args[0]).size === 0) {
      return fold((await approximateExact(args[0], this.positiveInteger(args[1], 'approx: number of significant digits', 1))).value);
    }
    if (isRounding(node) && symbolsOf(args[0]).size === 0) {
      const kind = node.op.slice(3) as Rounding;
      return fold(await roundExact(args[0], kind, this.places(args[1], kind))); // reduced: 314/100 → 157/50
    }
    return node;
  }

  /**
   * The decimal form of a computed rounding at top level: round(√2, 3) → 1.414,
   * approx(π) → 3.141592654 (trailing zeros dropped). Undefined otherwise.
   */
  private async decimalText(e: Term, value: Term): Promise<string | undefined> {
    if (value.t !== 'num' || e.t !== 'op') return undefined;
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
    const a = decideProp(this.kb, prop);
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
    assertFact(this.kb, p, { prop: p, kind: 'hyp', label, children: this.definitionsUsed(prop), at: this.at });
  }

  private async decide(prop: Term): Promise<Answer> {
    this.checkDeclared(prop);
    let p = this.expandDefinitions(prop);
    // Same rule as for evaluation: no question about 1/x unless x ≠ 0 is proved.
    // It also keeps the algebra step below sound ((x²-1)/(x-1) = x+1 only for x ≠ 1).
    await this.checkDomains(p);
    p = await this.resolveRounding(p); // round(π, 2) > 3 is decided on 157/50 > 3
    let answer = decideProp(this.kb, p);
    if (answer.value === 'Unknown') answer = (await this.decideByAlgebra(p)) ?? answer;
    // The question was decided on a := 42 replaced by 42: the definition is part of the proof.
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
        proofs.push({ prop, kind: 'hyp', label: `definition, ${formatRefs(this.kb.refStyle, [s.at])}`, children: [], at: s.at });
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
    const proof = { prop: eq, kind: 'decider' as const, label: 'computer algebra (Giac): the difference simplifies to 0', children: [] };
    return { value: negated ? 'False' : 'True', proof };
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

function containsRounding(t: Term): boolean {
  if (t.t !== 'op') return false;
  return t.args.some(containsRounding) || isRounding(t);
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
    return `${a.value}, by contradiction: assuming it yields ${show(c.fact.prop)}, ${c.reason}.\n${renderProof(c.fact.proof)}`;
  }
  if (a.value === 'Independent') return `${formatAnswer(a)}\nThe hypotheses do not settle it.`;
  return `${a.value}\nNo proof or refutation found with the available theorems.`;
}

function explainContradiction(c: Contradiction): string {
  return `Contradiction: ${show(c.fact.prop)}, ${c.reason}. Nothing was added to the context.\n${renderProof(c.fact.proof)}`;
}

const KIND_LABEL: Record<Proof['kind'], (p: Proof) => string> = {
  hyp: (p) => p.label,
  thm: (p) => `theorem ${p.label}`,
  admitted: (p) => `theorem ${p.label} — ADMITTED`,
  decider: (p) => p.label,
  absurd: (p) => p.label,
};

export function renderProof(p: Proof, prefix = '', last = true, root = true): string {
  const head = root ? '' : `${prefix}${last ? '└─ ' : '├─ '}`;
  const line = `${head}${show(p.prop)}   [${KIND_LABEL[p.kind](p)}]`;
  const childPrefix = root ? '' : prefix + (last ? '   ' : '│  ');
  return [line, ...p.children.map((c, i) => renderProof(c, childPrefix, i === p.children.length - 1, false))].join('\n');
}
