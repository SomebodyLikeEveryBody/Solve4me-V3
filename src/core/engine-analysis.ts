/*
 * Analysis: limits and derivatives.
 *
 *   lim(g, x → a), lim(g, x → a⁺), lim(g, x → a⁻), lim(g, x → ±∞), lim(f, a)
 *   ∂f (derivative(f), f'): the derivative of a function, an application
 *       Src_∂f → Im_∂f, Src_∂f being where f is differentiable;
 *   ∂(g), ∂_x(g) (derivative(g, x)): the derivative of an expression;
 *   ∂^n: of order n.
 *
 * A limit without a side is the common limit from both sides, each side
 * available in the domain. The number derived at c is the limit of the rate
 * (f(c + h) - f(c))/h as h → 0, from the only side there is at an end of the
 * domain. The rule of ∂f comes from the rules of derivation (Giac); where these
 * rules do not apply (√ or |·| at 0, the junction of two pieces), the rate
 * itself is examined.
 */
import { derivativeOf, differenceIsZero, evaluate } from '../cas/giac';
import { parseStatement } from '../syntax/parse';
import { S4MError } from './errors';
import { FunctionsEngine } from './engine-functions';
import { renderProof } from './engine-helpers';
import { conditionsOf, isLambda, partsOf, type Lambda } from './functions';
import { compareByBounds } from './intervals';
import type { Proof } from './kb';
import { isIntegral } from './lattice';
import { LimitError, oneSided, pointText, replaceX, valueText, type Point, type Value } from './limits';
import { intervalsOf } from './periodic';
import { fold, key, op, show, symbolsOf, type Term } from './terms';

const ZERO: Term = { t: 'num', p: 0n, q: 1n };
const R: Term = { t: 'set', name: 'R' };
export const note = (text: string, label: string, children: Proof[] = []): Proof => ({ prop: ZERO, text, kind: 'decider', label, children });

/** The rule's variable as an object (for Giac), and back. */
export const toSym = (t: Term, x: string): Term => (t.t === 'var' && t.name === x ? { t: 'sym', name: x } : t.t === 'op' ? { ...t, args: t.args.map((a) => toSym(a, x)) } : t);
export const toVar = (t: Term, x: string): Term => (t.t === 'sym' && t.name === x ? { t: 'var', name: x } : t.t === 'op' ? { ...t, args: t.args.map((a) => toVar(a, x)) } : t);

export const isInf = (t: Term): 0 | 1 | -1 => (t.t === 'op' && t.op === 'inf' ? 1 : t.t === 'op' && t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf' ? -1 : 0);

/** What a derivative records beyond its rule: its image when it was computed. */
interface Derived { image: Term | null }

export abstract class AnalysisEngine extends FunctionsEngine {
  /** The functions produced by ∂, with their image (for Im_∂f). */
  private derived = new WeakMap<Term, Derived>();

  // ---------------------------------------------------------------- limits and ∂ inside a term

  /**
   * The term with its limits replaced by their values and its derivatives by
   * functions or expressions, innermost first; the justifications appended to
   * `steps`. A limit that is ±∞ stays op('inf') (for a question), one that does
   * not exist is an error.
   */
  protected async resolveAnalysis(t: Term, steps: Proof[]): Promise<Term> {
    // f', f'': ∂f, ∂^2f, when f is declared and f' is not a name of its own.
    const primed = this.primed(t);
    if (primed) return this.resolveAnalysis(primed, steps);
    if (t.t !== 'op') return t;
    // The bound variable of lim(g, x → a) and ∂_x(g) may be undeclared: g is not resolved before.
    if (t.op === 'lim') {
      const [g, x, point, side] = t.args;
      const inner = await this.resolveAnalysis(g, steps);
      const r = await this.limitOfExpression(inner, (x as { name: string }).name, point, side, t);
      steps.push(r.proof);
      return this.limitTerm(r.value, t);
    }
    if (t.op === 'pderiv') {
      const [g, x, n] = t.args;
      const inner = await this.resolveAnalysis(g, steps);
      const r = await this.deriveExpression(inner, (x as { name: string }).name, Number((n as { p: bigint }).p));
      steps.push(...r.steps);
      return r.value;
    }
    const args: Term[] = [];
    for (const a of t.args) args.push(await this.resolveAnalysis(a, steps));
    const u: Extract<Term, { t: 'op' }> = { ...t, args };
    switch (u.op) {
      case 'limf': {
        const [f, point, side] = args;
        const r = await this.limitOfFunction(f, point, side, u);
        steps.push(r.proof);
        return this.limitTerm(r.value, u);
      }
      case 'deriv': {
        const [f, n] = args;
        const order = Number((n as { p: bigint }).p);
        const fn = this.asFunction(f);
        if (fn) {
          // Already computed: the function ∂f is kept under its name.
          const name = show(t);
          const known = this.kb.symbols.get(name);
          if (known?.value && isLambda(known.value)) return { t: 'sym', name };
          let current = fn;
          // The name shown: f, or ∂f for ∂∂f (the argument as written).
          const written = t.args[0];
          for (let k = 0; k < order; k++) {
            const r = await this.deriveFunction(current, written, k + 1);
            steps.push(r.proof);
            current = r.f;
          }
          // ∂f is then an object of its own, as a function defined by a rule: f' and ∂f, D_∂f, ∂f = g.
          this.kb.symbols.set(name, { name, kind: 'defined', sort: null, value: current, order: this.count, at: this.at, domain: partsOf(current).start, image: this.derived.get(current)?.image ?? null });
          return { t: 'sym', name };
        }
        // An expression: its only object is the variable.
        const objects = [...symbolsOf(this.expandDefinitions(f))].filter((s) => this.kb.symbols.get(s)?.kind === 'generic' || !this.kb.symbols.has(s));
        if (!objects.length) {
          steps.push(note(`${show(u)} = 0`, `${show(f)} is a constant`));
          return ZERO;
        }
        if (objects.length !== 1) {
          throw new S4MError(objects.length
            ? `${show(u)}: ${show(f)} has several objects (${objects.join(', ')}); write ∂_x(…) (derivative(…, x)) for the derivative with respect to x`
            : `${show(u)}: ${show(f)} has no variable; for the derivative of a function, give the function (∂f)`);
        }
        const r = await this.deriveExpression(f, objects[0], order);
        steps.push(...r.steps);
        return r.value;
      }
      case 'dom': case 'srcof': case 'imof': case 'tgtof': {
        const f = args[0];
        const d = isLambda(f) ? this.derived.get(f) : undefined;
        if (!d) return u;
        const { start, arrival } = partsOf(f as Lambda);
        if (u.op === 'dom' || u.op === 'srcof') return start;
        if (u.op === 'tgtof') return arrival;
        if (!d.image) throw new S4MError(`${show(t)} could not be computed`);
        return d.image;
      }
    }
    return u;
  }

  /** The function a derivative's name stands for (∂f), to define another object by it (Let g := ∂f). */
  protected derivedValue(t: Term): Term {
    if (t.t !== 'sym' || !t.name.startsWith('∂')) return t;
    const v = this.kb.symbols.get(t.name)?.value;
    return v && isLambda(v) ? v : t;
  }

  /** f' as ∂f (f'' as ∂^2f) when f is a declared name and f' is not; null otherwise. */
  protected primed(t: Term): Term | null {
    if (t.t !== 'sym' || !t.name.endsWith("'") || this.kb.symbols.has(t.name)) return null;
    const base = t.name.replace(/'+$/, '');
    if (!this.kb.symbols.has(base)) return null;
    return op('deriv', { t: 'sym', name: base }, { t: 'num', p: BigInt(t.name.length - base.length), q: 1n });
  }

  /** The function a term stands for (a name defined by a rule, ƒ(…), a restriction), or null. */
  protected asFunction(f: Term): Lambda | null {
    if (isLambda(f)) return f;
    if (f.t === 'sym') {
      const info = this.kb.symbols.get(f.name);
      if (info?.value && isLambda(info.value)) return info.value;
      return null;
    }
    if (f.t === 'op' && f.op === 'restrict') return this.restricted(f);
    return null;
  }

  private limitTerm(v: Value, t: Term): Term {
    if (v.kind === 'finite') return v.v;
    if (v.kind === 'inf') return v.sign > 0 ? op('inf') : op('neg', op('inf'));
    throw new S4MError(`${show(t)}: no limit (${v.kind === 'none' ? v.why : 'it oscillates'})`);
  }

  // ---------------------------------------------------------------- limits

  /** lim(g, x → a): g's domain in ℝ, its sides at a, then the limit itself. */
  protected async limitOfExpression(g: Term, x: string, point: Term, side: Term, shown: Term): Promise<{ value: Value; proof: Proof }> {
    const others = [...symbolsOf(g)].filter((s) => s !== x && this.kb.symbols.get(s)?.kind !== 'defined');
    if (others.length) throw new S4MError(`${show(shown)}: the expression has other objects than ${x} (${others.join(', ')}); not supported yet`);
    const e = this.expandDefinitions(g);
    const conditions = conditionsOf(toVar(e, x), true);
    const domain = conditions ? await this.domainOf(x, R, conditions, true) : null;
    return this.limitOn(e, x, domain, point, side, shown, () => e);
  }

  /** lim(f, a): the limit of f (its rule, or the piece that applies on each side) relative to D_f. */
  protected async limitOfFunction(f: Term, point: Term, side: Term, shown: Term): Promise<{ value: Value; proof: Proof }> {
    const fn = this.asFunction(f);
    if (!fn) throw new S4MError(`${show(shown)}: ${show(f)} is not a function defined by a rule`);
    const { x, body, start } = partsOf(fn);
    const info = f.t === 'sym' ? this.kb.symbols.get(f.name) : undefined;
    const domain = info?.domain ?? (await this.analyseRule(x, body, start, null, R)).domain;
    const ruleNear = await this.pieceNear(fn, x, point);
    return this.limitOn(toSym(body, x), x, domain, point, side, shown, ruleNear);
  }

  /** The rule that applies on each side of a point (a function by pieces), as an expression in x. */
  protected async pieceNear(fn: Lambda, x: string, point: Term): Promise<(side: -1 | 1) => Term> {
    const { body } = partsOf(fn);
    if (body.t !== 'op' || body.op !== 'pieces') return () => toSym(body, x);
    const pieces = this.pieceConditions(body.args);
    const sets = await this.pieceSets(pieces.map((p) => p.condition), x);
    return (s) => {
      for (let i = 0; i < pieces.length; i++) {
        if (sets[i] && sideIn(sets[i]!, point, s)) return toSym(pieces[i].rule, x);
      }
      throw new S4MError(`${show(fn)}: the piece that applies ${s > 0 ? 'on the right' : 'on the left'} of ${show(point)} could not be found`);
    };
  }

  /**
   * The set of the x that satisfy each condition (of pieces), solved with x as a
   * fresh object of ℝ; null for a condition that could not be solved.
   */
  protected async pieceSets(conditions: Term[], x: string): Promise<(Term | null)[]> {
    const saved = this.kb.clone();
    let fresh = `${x}_`;
    while (this.kb.symbols.has(fresh)) fresh += '_';
    const asObject = (t: Term): Term => (t.t === 'var' && t.name === x ? { t: 'sym', name: fresh } : t.t === 'op' ? { ...t, args: t.args.map(asObject) } : t);
    const out: (Term | null)[] = [];
    try {
      this.declare(fresh, 'generic', null, null);
      await this.hypothesis(op('in', { t: 'sym', name: fresh }, R));
      for (const c of conditions) {
        if (c.t === 'op' && c.op === 'otherwise') { out.push(R); continue; }
        out.push(await this.conditionSet(asObject(c), fresh).catch(() => null));
      }
    } finally {
      this.kb.restore(saved);
    }
    return out;
  }

  /** g as x → point, in the domain D: the sides needed, each computed, then compared. */
  protected async limitOn(g: Term, x: string, domain: Term | null, point: Term, sideTerm: Term, shown: Term, ruleOn: (side: -1 | 1) => Term): Promise<{ value: Value; proof: Proof }> {
    const inf = isInf(point);
    const side = Number((sideTerm as { p: bigint }).p) as -1 | 0 | 1;
    const ctx = { simplify: (t: Term) => this.simplifiedNumber(t) };
    const title = (v: Value) => `${show(shown)} = ${valueText(v)}`;
    if (inf) {
      if (domain && !infinitySide(domain, inf)) throw new S4MError(`${show(shown)}: ${inf > 0 ? '+∞' : '-∞'} is not a limit point of the domain ${show(domain)}`);
      const r = await oneSided(ruleOn(inf > 0 ? 1 : -1), x, { at: null, inf, side: 0 }, ctx);
      if (!r.value) throw new S4MError(`${show(shown)}: the limit could not be computed`);
      return { value: r.value, proof: note(title(r.value), 'Limit', r.steps) };
    }
    const a = await this.simplifiedNumber(point);
    const left = domain ? sideIn(domain, a, -1) : true;
    const right = domain ? sideIn(domain, a, 1) : true;
    const one = async (s: -1 | 1) => {
      const r = await oneSided(ruleOn(s), x, { at: a, inf: 0, side: s }, ctx);
      if (!r.value) throw new S4MError(`${show(shown)}: the limit ${s > 0 ? 'from the right' : 'from the left'} could not be computed`);
      return r;
    };
    if (side !== 0) {
      if (!(side > 0 ? right : left)) throw new S4MError(`${show(shown)}: ${show(g)} is not defined ${side > 0 ? 'on the right' : 'on the left'} of ${show(a)}`);
      const r = await one(side);
      return { value: r.value!, proof: note(title(r.value!), 'Limit', r.steps) };
    }
    if (!left && !right) throw new S4MError(`${show(shown)}: ${show(a)} is not a limit point of the domain${domain ? ` ${show(domain)}` : ''}`);
    if (!left || !right) {
      const s = left ? '⁻' : '⁺';
      throw new S4MError(`${show(shown)}: ${show(g)} is not defined on the ${left ? 'right' : 'left'} of ${show(a)}; write ${x} → ${show(a)}${s} (the limit from the ${left ? 'left' : 'right'})`);
    }
    // Both sides: continuity at once, or each side, then compared.
    const continuous = await this.continuousAt(g, x, a, domain);
    if (continuous) {
      const value: Value = { kind: 'finite', v: continuous, approach: 0 };
      return { value, proof: note(title(value), `Continuity: ${show(g)} is built from functions continuous where they are defined, and is defined around ${show(a)}`) };
    }
    // Both sides at once, when the rules do not need to know the side (sin(x)/x at 0).
    const both = await oneSided(g, x, { at: a, inf: 0, side: 0 }, ctx);
    if (both.value && (both.value.kind === 'finite' || both.value.kind === 'inf')) {
      return { value: both.value, proof: note(title(both.value), 'Limit, from both sides', both.steps) };
    }
    const [l, r] = [await one(-1), await one(1)];
    const same = await this.sameValue(l.value!, r.value!);
    const pt = (s: -1 | 1): Point => ({ at: a, inf: 0, side: s });
    const children = [note(`as ${x} → ${pointText(pt(-1))}: ${valueText(l.value!)}`, 'Limit from the left', l.steps), note(`as ${x} → ${pointText(pt(1))}: ${valueText(r.value!)}`, 'Limit from the right', r.steps)];
    if (same) return { value: l.value!, proof: note(title(l.value!), 'The limits from both sides are equal', children) };
    const why = `the two sides differ: ${valueText(l.value!)} at ${show(a)}⁻, ${valueText(r.value!)} at ${show(a)}⁺`;
    return { value: { kind: 'none', why }, proof: note(`${show(shown)}: no limit`, why, children) };
  }

  /** g(a) when g is continuous at a (usual functions, defined on both sides of a and at a); null otherwise. */
  private async continuousAt(g: Term, x: string, a: Term, domain: Term | null): Promise<Term | null> {
    const allowed = ['add', 'sub', 'mul', 'div', 'neg', 'pow', 'fn:sqrt', 'fn:exp', 'fn:ln', 'fn:sin', 'fn:cos', 'fn:tan', 'fn:abs', 'fn:arcsin', 'fn:arccos', 'fn:arctan', 'pi', 'euler', 'imag'];
    const shape = (t: Term): boolean => t.t === 'num' || t.t === 'sym' || (t.t === 'op' && allowed.includes(t.op) && t.args.every(shape) && !(t.op === 'pow' && symbolsOf(t.args[1]).has(x)));
    if (!shape(g) || !domain) return null;
    // a inside D: both sides and a itself; then the conditions of every function hold near a.
    const inside = await this.decideExpanded(op('in', a, domain));
    if (inside.value !== 'True') return null;
    const conditions = conditionsOf(toVar(g, x), true) ?? [];
    // Strict conditions at a (u > 0 for ln, u ≠ 0 for 1/u): they hold near a. √u at u = 0 is only one-sided.
    for (const c of conditions) {
      const strict = c.t === 'op' && (c.op === 'ge' || c.op === 'le') ? op(c.op === 'ge' ? 'gt' : 'lt', c.args[0], c.args[1]) : c;
      const at = fold(replaceX(toSym(strict, x), x, a));
      if ((await this.decideExpanded(at)).value !== 'True') return null;
    }
    return this.simplifiedNumber(fold(replaceX(g, x, a)));
  }

  protected async sameValue(a: Value, b: Value): Promise<boolean> {
    if (a.kind === 'inf' && b.kind === 'inf') return a.sign === b.sign;
    if (a.kind === 'finite' && b.kind === 'finite') return (await this.decideExpanded(op('eq', a.v, b.v))).value === 'True';
    return false;
  }

  /** A closed number simplified by Giac (π/6 for arcsin(1/2)); the term itself if Giac fails. */
  protected async simplifiedNumber(t: Term): Promise<Term> {
    if (t.t === 'num' || symbolsOf(t).size) return t;
    try {
      const st = parseStatement(await evaluate(fold(t)));
      return st.kind === 'eval' ? st.expr : t;
    } catch {
      return t;
    }
  }

  // ---------------------------------------------------------------- derivatives

  /**
   * ∂ of an expression with respect to x (the other objects as constants), n
   * times; the conditions where the rules apply are given with it.
   */
  protected async deriveExpression(g: Term, x: string, n: number): Promise<{ value: Term; steps: Proof[]; conditions: Term[] }> {
    let e = this.expandDefinitions(g);
    const conditions: Term[] = [];
    for (let k = 0; k < n; k++) {
      unsupported(e);
      for (const c of [...(conditionsOf(toVar(e, x), true) ?? []), ...strictConditions(toVar(e, x))]) {
        if (!conditions.some((d) => key(d) === key(c))) conditions.push(c);
      }
      const d = await derivativeOf(e, x);
      if (!d) throw new S4MError(`∂(${show(g)}): Giac could not differentiate it`);
      e = d;
    }
    const shown = conditions.map((c) => show(toSym(c, x)));
    const where = shown.length ? `, for ${shown.join(' and ')}` : '';
    return { value: e, steps: [note(`∂${n > 1 ? `^${n}` : ''}_${x}(${show(g)}) = ${show(e)}${where}`, `Rules of derivation (Giac), with respect to ${x}`)], conditions };
  }

  /**
   * ∂f: the derivative of f where f is differentiable. Inside each piece, the
   * rules of derivation; at the points they leave out (√, |·|, junctions, ends),
   * the limit of the rate, from the sides that exist.
   */
  protected async deriveFunction(f: Lambda, written: Term, order: number): Promise<{ f: Lambda; proof: Proof }> {
    const { x, body, start } = partsOf(f);
    const base = written.t === 'sym' || (written.t === 'op' && written.op === 'deriv') ? show(written) : `(${show(written)})`;
    const nameOf = (k: number) => (k === 0 ? base : k === 1 ? `∂${base}` : `∂^${k}${base}`);
    const name = nameOf(order);
    const of = nameOf(order - 1);
    unsupported(body);
    const steps: Proof[] = [];
    // 1. D_f, and the case of isolated points (ℕ, ℤ, a finite set): differentiable nowhere.
    const D = (await this.analyseRule(x, body, start, null, R)).domain ?? start;
    const discrete = isIntegral(D) || (D.t === 'op' && D.op === 'finite') || !this.rangesOf(D);
    if (discrete && (isIntegral(D) || (D.t === 'op' && D.op === 'finite'))) {
      const empty = op('finite');
      const g = op('lambda', { t: 'var', name: x }, ZERO, empty, empty) as Lambda;
      this.derived.set(g, { image: empty });
      const none = D.t === 'op' && D.op === 'finite' && D.args.length === 0;
      steps.push(note(`${of} is differentiable nowhere: ${name} is defined on ∅`, none ? `D_${of} = ∅: ${of} has no value anywhere` : `The points of ${show(D)} are isolated: the rate (${of}(${x} + h) - ${of}(${x}))/h has no limit as h → 0`));
      return { f: g, proof: note(show(g), `Derivative of ${of}: differentiable nowhere`, steps) };
    }
    // 2. The pieces (one for a single rule): each one's derivative on the inside of its set.
    const pieces = body.t === 'op' && body.op === 'pieces'
      ? this.pieceConditions(body.args).map((p) => ({ rule: p.rule, condition: p.condition, shown: p.shown }))
      : [{ rule: body, condition: op('otherwise'), shown: 'otherwise' }];
    const parts: { rule: Term; derivative: Term; region: Term; inside: Term; condition: Term }[] = [];
    const regions = await this.pieceSets(pieces.map((p) => p.condition), x);
    for (const [i, p] of pieces.entries()) {
      if (!regions[i]) throw new S4MError(`${name}: the condition ${show(toSym(p.condition, x))} could not be solved`);
      const region = key(regions[i]!) === key(R) ? D : this.normalized(op('inter', regions[i]!, D));
      const inside = interiorOf(region);
      const d = await derivativeOf(toSym(p.rule, x), x);
      if (!d) throw new S4MError(`${name}: Giac could not differentiate ${show(toSym(p.rule, x))}`);
      const derivative = toVar(d, x);
      const conditions = [...(conditionsOf(p.rule, true) ?? []), ...strictConditions(p.rule), ...(conditionsOf(derivative, true) ?? [])];
      const E = await this.domainOf(x, inside, conditions, true);
      const on = simplerSet(E ?? inside);
      parts.push({ rule: p.rule, derivative, region, inside: on, condition: p.condition });
      steps.push(note(`${pieces.length > 1 ? (p.shown === 'otherwise' ? 'otherwise: ' : `for ${p.shown}: `) : ''}${name}(${x}) = ${show(toSym(derivative, x))}, on ${show(on)}`, `Rules of derivation (Giac)${strictConditions(p.rule).length ? `; ${strictConditions(p.rule).map((c) => show(toSym(c, x))).join(' and ')} for the rules to apply` : ''}`));
    }
    const E = simplerSet(parts.length === 1 ? parts[0].inside : this.normalized(parts.map((p) => p.inside).reduce((a, b) => op('union', a, b))));
    // 3. The points left out, examined with the rate.
    const left = key(simplerSet(D)) === key(E) ? op('finite') : key(interiorOf(simplerSet(D))) === key(E) ? endsOf(D) ?? this.normalized(op('setminus', D, E)) : this.normalized(op('setminus', D, E));
    const accepted: { c: Term; value: Term }[] = [];
    const doubtful = left.t === 'op' && left.op === 'finite' ? left.args : [];
    if (!(left.t === 'op' && left.op === 'finite')) {
      steps.push(note(`${show(left)}: not examined`, 'The points where the rules of derivation do not apply are not finitely many'));
    }
    for (const c of doubtful) {
      const r = await this.rateAt(f, x, c, D, of);
      steps.push(r.step);
      if (r.value) accepted.push({ c, value: r.value });
    }
    // 4. ∂f: its set, its rule, its image.
    // The inside of D and all its ends: D itself ([0, 2·π], not ]0, 2·π[ ∪ {0, 2·π}).
    const ends = endsOf(simplerSet(D));
    const allEnds = ends && ends.t === 'op' && ends.args.length === accepted.length && key(interiorOf(simplerSet(D))) === key(E);
    const src = !accepted.length ? E : allEnds ? simplerSet(D) : this.normalized(op('union', E, op('finite', ...accepted.map((a) => a.c))));
    const derivativeRule = await this.ruleOfDerivative(parts, accepted, x);
    const analysed = await this.analyseRule(x, derivativeRule, src, null, R).catch(() => ({ domain: null, image: null }));
    // An image written {g(x) | x ∈ S} is not computed: it says no more than the rule.
    const image = analysed.image && !(analysed.image.t === 'op' && analysed.image.op === 'setof') ? analysed.image : null;
    if (!image) steps.push(note(`Tgt_${name} is ℝ`, `the image is not computed: ${x} ↦ ${show(toSym(derivativeRule, x))}`));
    const g = op('lambda', { t: 'var', name: x }, derivativeRule, src, image ?? R) as Lambda;
    this.derived.set(g, { image });
    const nowhere = src.t === 'op' && src.op === 'finite' && src.args.length === 0;
    return { f: g, proof: note(show(g), `Derivative of ${of}: ${nowhere ? 'differentiable nowhere' : `differentiable on ${show(src)}`}`, steps) };
  }

  /**
   * The rule of ∂f: each piece's derivative, and the values found at the
   * examined points. A point where a piece's derivative already gives that value
   * needs nothing more (2·x at the end 0 of [0, 1]); at another one, the value
   * is a piece of its own, and the piece around it is taken on the inside of its set.
   */
  private async ruleOfDerivative(parts: { derivative: Term; condition: Term; region: Term }[], accepted: { c: Term; value: Term }[], x: string): Promise<Term> {
    const uncovered: { c: Term; value: Term }[] = [];
    const strict = new Set<number>();
    for (const a of accepted) {
      // The piece whose set holds c (the first one, as for f itself).
      let owner = -1;
      for (let i = 0; i < parts.length && owner < 0; i++) if (closedEndOf(parts[i].region, a.c) || (await this.decideExpanded(op('in', a.c, parts[i].region))).value === 'True') owner = i;
      const formula = owner >= 0 ? toSym(parts[owner].derivative, x) : null;
      let covered = false;
      if (formula) {
        const at = fold(replaceX(formula, x, a.c));
        const defined = await this.checkDomains(at).then(() => true, () => false);
        // cos(2·π) is 1: the value simplified first.
        covered = defined && ((await this.decideExpanded(op('eq', await this.simplifiedNumber(at), a.value))).value === 'True'
          // 1 + tan(5)^2 and (cos(5)^2 + sin(5)^2)/cos(5)^2: equal by Giac.
          || (await differenceIsZero(at, a.value).catch(() => false)));
      }
      if (!covered) {
        uncovered.push(a);
        if (owner >= 0) strict.add(owner);
      }
    }
    if (parts.length === 1 && !uncovered.length) return parts[0].derivative;
    const pieces: Term[] = uncovered.map((a) => op('piece', a.value, op('eq', { t: 'var', name: x }, a.c)));
    parts.forEach((p, i) => {
      const last = i === parts.length - 1;
      pieces.push(op('piece', p.derivative, last ? op('otherwise') : strict.has(i) ? strictCondition(p.condition) : p.condition));
    });
    return op('pieces', ...pieces);
  }

  /**
   * The number derived at c, or null: the limit of (f(c + h) - f(c))/h as h → 0
   * from each side of c in D (one side at an end of D), the sides equal.
   */
  private async rateAt(f: Lambda, x: string, c: Term, D: Term, name: string): Promise<{ value: Term | null; step: Proof }> {
    const h = freshName(x, f);
    const left = sideIn(D, c, -1);
    const right = sideIn(D, c, 1);
    const near = await this.pieceNear(f, x, c);
    const valueAt = await this.valueOf(f, c);
    const ctx = { simplify: (t: Term) => this.simplifiedNumber(t) };
    // (f(c + h) - f(c))/h, with c + h written h at 0 and f(c) left out when it is 0.
    const H: Term = { t: 'sym', name: h };
    const zero = (t: Term) => t.t === 'num' && t.p === 0n;
    const shifted = zero(c) ? H : op('add', c, H);
    const rate = (s: -1 | 1) => {
      const top = replaceX(near(s), x, shifted);
      return op('div', zero(valueAt) ? top : op('sub', top, valueAt), H);
    };
    const rateShown = `(${name}(${show(shifted)}) - ${name}(${show(c)}))/${h}`;
    const sides: { s: -1 | 1; v: Value | null; steps: Proof[] }[] = [];
    for (const s of [-1, 1] as const) {
      if (!(s < 0 ? left : right)) continue;
      const r = await oneSided(rate(s), h, { at: ZERO, inf: 0, side: s }, ctx).catch((e) => (e instanceof LimitError ? { value: null, steps: [] } : Promise.reject(e)));
      sides.push({ s, v: r.value, steps: r.steps });
    }
    const children = sides.map((d) => note(`${rateShown} → ${d.v ? valueText(d.v) : 'not computed'} as ${h} → 0${d.s > 0 ? '⁺' : '⁻'}`, d.s > 0 ? 'Limit from the right' : 'Limit from the left', d.steps));
    const finite = sides.every((d) => d.v && d.v.kind === 'finite');
    if (!sides.length || !finite) {
      return { value: null, step: note(`not differentiable at ${show(c)}`, 'The rate has no finite limit there', children) };
    }
    if (sides.length === 1) {
      const v = (sides[0].v as { v: Term }).v;
      const end = sides[0].s > 0 ? 'the limit from the right' : 'the limit from the left';
      return { value: v, step: note(`differentiable at ${show(c)}, the number derived is ${show(v)}`, `At the end ${show(c)} of ${show(D)}: ${end} of the rate`, children) };
    }
    const [a, b] = sides.map((d) => (d.v as { v: Term }).v);
    if ((await this.decideExpanded(op('eq', a, b))).value === 'True') {
      return { value: a, step: note(`differentiable at ${show(c)}, the number derived is ${show(a)}`, 'The rate has the same limit from both sides', children) };
    }
    return { value: null, step: note(`not differentiable at ${show(c)}`, `The rate has different limits: ${show(a)} on the left, ${show(b)} on the right`, children) };
  }

  /** f(c), exactly (the piece that applies at c). */
  protected async valueOf(f: Lambda, c: Term): Promise<Term> {
    const { x, body } = partsOf(f);
    if (body.t === 'op' && body.op === 'pieces') {
      for (const p of this.pieceConditions(body.args)) {
        const holds = await this.decideExpanded(fold(replaceX(toSym(p.condition, x), x, c)));
        if (holds.value === 'True') return this.shorterNumber(fold(replaceX(toSym(p.rule, x), x, c)));
      }
      throw new S4MError(`${show(f)}: no piece applies at ${show(c)}`);
    }
    return this.shorterNumber(fold(replaceX(toSym(body, x), x, c)));
  }

  /**
   * A value as Giac simplifies it, or as it stands when that is shorter: 3 for
   * 1 + 2, π/6 for arcsin(1/2), but 7·cos(10) - exp(10) + 300 rather than one
   * fraction over exp(10).
   */
  protected async shorterNumber(t: Term): Promise<Term> {
    const simplified = await this.simplifiedNumber(t);
    return show(simplified).length <= show(t).length ? simplified : t;
  }

  /** An eval of a limit or a derivative, shown with its justification. */
  protected async showAnalysis(expr: Term): Promise<string | null> {
    if (expr.t !== 'op' || !['lim', 'limf', 'deriv', 'pderiv'].includes(expr.op)) return null;
    const steps: Proof[] = [];
    const value = await this.resolveAnalysis(expr, steps);
    if (expr.op === 'lim' || expr.op === 'limf') return renderProof(steps[steps.length - 1]);
    // A function: the steps of its computation, or the function itself when it was computed before.
    const fn = value.t === 'sym' ? this.kb.symbols.get(value.name)?.value : isLambda(value) ? value : undefined;
    if (fn && isLambda(fn)) return steps.length ? steps.map(renderProof).join('\n') : show(fn);
    return `${show(value)}\n${steps.map((s) => `└─ ${s.text}   [${s.label}]`).join('\n')}`;
  }
}

// ------------------------------------------------------------------ helpers

/** Functions ∂ does not handle (roundings): an error. */
function unsupported(t: Term): void {
  const bad = (u: Term): string | null => (u.t !== 'op' ? null : ['fn:floor', 'fn:ceil', 'fn:round', 'fn:approx'].includes(u.op) ? u.op.slice(3) : u.args.map(bad).find((b) => b) ?? null);
  const b = bad(t);
  if (b) throw new S4MError(`∂: ${b} is not differentiated (it is constant by pieces, with jumps)`);
}

/**
 * Where the rules of derivation apply beyond the conditions of definition:
 * √u needs u > 0, |u| needs u ≠ 0, arcsin and arccos need -1 < u < 1, u^p (p
 * not an integer) needs u > 0.
 */
function strictConditions(t: Term): Term[] {
  const out: Term[] = [];
  const walk = (u: Term) => {
    if (u.t !== 'op') return;
    u.args.forEach(walk);
    const a = u.args[0];
    switch (u.op) {
      case 'fn:sqrt': out.push(op('gt', a, ZERO)); break;
      case 'fn:abs': out.push(op('not', op('eq', a, ZERO))); break;
      case 'fn:arcsin': case 'fn:arccos': out.push(op('gt', a, { t: 'num', p: -1n, q: 1n }), op('lt', a, { t: 'num', p: 1n, q: 1n })); break;
      case 'pow': if (u.args[1].t === 'num' && u.args[1].q !== 1n) out.push(op('gt', a, ZERO)); break;
    }
  };
  walk(t);
  return out.filter((c, i) => out.findIndex((d) => key(d) === key(c)) === i);
}

/** A ∖ L ∖ L is A ∖ L: the same set taken out twice (by two conditions) once. */
function simplerSet(S: Term): Term {
  if (S.t !== 'op') return S;
  const args = S.args.map(simplerSet);
  if (S.op === 'setminus') {
    const [A, B] = args;
    if (A.t === 'op' && A.op === 'setminus' && key(A.args[1]) === key(B)) return A;
  }
  return { ...S, args };
}

/** x ≤ 0 becomes x < 0: a piece's condition on the inside of its set. */
function strictCondition(c: Term): Term {
  if (c.t !== 'op') return c;
  if (c.op === 'le') return op('lt', c.args[0], c.args[1]);
  if (c.op === 'ge') return op('gt', c.args[0], c.args[1]);
  if (c.op === 'and' || c.op === 'or') return op(c.op, strictCondition(c.args[0]), strictCondition(c.args[1]));
  return c;
}

/** The inside of a union of intervals: their ends taken out ([0, 1] gives ]0, 1[). */
function interiorOf(S: Term): Term {
  if (S.t !== 'op') return S;
  if (['icc', 'ico', 'ioc', 'ioo'].includes(S.op)) return op('ioo', S.args[0], S.args[1]);
  if (S.op === 'union') return op('union', interiorOf(S.args[0]), interiorOf(S.args[1]));
  if (S.op === 'setminus') return op('setminus', interiorOf(S.args[0]), S.args[1]);
  return S;
}

/** Whether c is written as a closed end of one of the intervals of S (2·π in [0, 2·π]). */
function closedEndOf(S: Term, c: Term): boolean {
  if (S.t === 'op' && S.op === 'setminus' && S.args[1].t === 'op' && S.args[1].op === 'finite') {
    return !S.args[1].args.some((o) => key(o) === key(c)) && closedEndOf(S.args[0], c);
  }
  return (intervalsOf(S) ?? []).some((i) => ((i.op === 'icc' || i.op === 'ico') && key(i.lo) === key(c)) || ((i.op === 'icc' || i.op === 'ioc') && key(i.hi) === key(c)));
}

/** The ends of a union of intervals that belong to it ([0, 2·π] gives {0, 2·π}); null for another set. */
function endsOf(S: Term): Term | null {
  // A ∖ F, F finite: the ends of A that are not in F.
  if (S.t === 'op' && S.op === 'setminus' && S.args[1].t === 'op' && S.args[1].op === 'finite') {
    const ends = endsOf(S.args[0]);
    const out = S.args[1].args;
    return ends && ends.t === 'op' ? op('finite', ...ends.args.filter((e) => !out.some((o) => key(o) === key(e)))) : null;
  }
  const parts = intervalsOf(S);
  if (!parts) return null;
  const ends: Term[] = [];
  for (const i of parts) {
    if ((i.op === 'icc' || i.op === 'ico') && !isInf(i.lo)) ends.push(i.lo);
    if ((i.op === 'icc' || i.op === 'ioc') && !isInf(i.hi)) ends.push(i.hi);
  }
  return op('finite', ...ends.filter((e, k) => ends.findIndex((d) => key(d) === key(e)) === k));
}

/** A name for h that the function does not use. */
function freshName(x: string, f: Term): string {
  const used = new Set([x, ...symbolsOf(f)]);
  for (const n of ['h', 'k', 'h0', 'h1']) if (!used.has(n)) return n;
  return 'h_';
}

/** Whether a set contains ]a, a + δ[ (side 1) or ]a - δ, a[ (side -1) for some δ > 0. */
export function sideIn(S: Term, a: Term, side: -1 | 1): boolean {
  if (S.t === 'set') return S.name === 'R' || S.name === 'C';
  if (S.t !== 'op') return false;
  if (S.op === 'setminus') return sideIn(S.args[0], a, side);
  if (S.op === 'union') return sideIn(S.args[0], a, side) || sideIn(S.args[1], a, side);
  if (S.op === 'inter') return sideIn(S.args[0], a, side) && sideIn(S.args[1], a, side);
  const parts = intervalsOf(S);
  if (!parts) return false;
  return parts.some((i) => {
    // An end written as a (2·π and 2·π) is a itself: bounds cannot tell two equal irrationals apart.
    const lo = isInf(i.lo) ? -1 : key(i.lo) === key(a) ? 0 : compareByBounds(i.lo, a);
    const hi = isInf(i.hi) ? 1 : key(i.hi) === key(a) ? 0 : compareByBounds(i.hi, a);
    if (lo === null || hi === null) return false;
    return side > 0 ? lo <= 0 && hi > 0 : lo < 0 && hi >= 0;
  });
}

/** Whether a set is unbounded towards +∞ (sign 1) or -∞. */
export function infinitySide(S: Term, sign: 1 | -1): boolean {
  if (S.t === 'set') return S.name !== 'N' || sign > 0;
  if (S.t !== 'op') return true;
  if (S.op === 'setminus') return infinitySide(S.args[0], sign);
  if (S.op === 'union') return infinitySide(S.args[0], sign) || infinitySide(S.args[1], sign);
  if (S.op === 'inter') return infinitySide(S.args[0], sign) && infinitySide(S.args[1], sign);
  if (S.op === 'affset') return true;
  const parts = intervalsOf(S);
  if (!parts) return true;
  return parts.some((i) => isInf(sign > 0 ? i.hi : i.lo) === sign);
}
