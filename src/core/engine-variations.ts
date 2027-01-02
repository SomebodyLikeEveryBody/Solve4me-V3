/*
 * Variations of a function: the table of variations, monotonicity, extrema.
 *
 *   variations(f), variations f           on Src_f, never on ℝ by default;
 *   variations(f, on I), variations f on I
 *       I ⊆ Src_f: the restriction f|_I; otherwise f's rule on I (the extension
 *       of f to I when Src_f ⊆ I). Both are named, never passed for f itself;
 *   f is increasing on I, f is strictly decreasing on I: by the table on I;
 *   max(f), min(f), max(f, I), min(f, I): the extrema of the function studied.
 *
 * The table: the points where f is not defined, or not differentiable, the
 * zeros of ∂f (exact by solve, else certified by nsolve), the sign of ∂f
 * between them (a value test: ∂f is continuous there and does not vanish), the
 * values at the points of the table and the one-sided limits where f is not
 * defined. The image of the function studied comes from the table: on each
 * interval of it, f is continuous and monotone, so it takes every value between
 * those at the ends. Its maximum and minimum are those of the image, when it
 * has them; a limit at an open end is never called an extremum.
 */
import { approximateNumber, derivativeOf, differenceIsZero, factoredExpression } from '../cas/giac';
import { approximateSet } from './solve';
import { gcdBig, lcmBig } from './engine-helpers';
import { S4MError } from './errors';
import { AnalysisEngine, isInf, note, sideIn, toSym, toVar } from './engine-analysis';
import { renderProof } from './engine-helpers';
import { applyRule, intervalTerm, isAuto, isLambda, partsOf, type Lambda, type Range } from './functions';
import { latticePointsIn } from './engine-sets';
import { isIntegral } from './lattice';
import { compare as compareByBounds } from './periodic';
import type { Proof } from './kb';
import { replaceX, valueText, type Value } from './limits';
import type { Answer } from './prover';
import { fold, key, num, op, show, symbolsOf, type Term } from './terms';
import { finiteSet } from './deciders';
import { signTableText, tableText, type Cell, type Column, type SignRow, type SignTable, type Span, type VariationTable } from './variations-table';
import { evalAt, floatOf, isTrigonometric, periodicCopies, sampleCurves, yWindow, type GraphData, type GraphPoint } from './plot';

const R: Term = { t: 'set', name: 'R' };
const ZERO: Term = { t: 'num', p: 0n, q: 1n };
const ONE: Term = { t: 'num', p: 1n, q: 1n };
const PLUS_INF: Term = op('inf');
const MINUS_INF: Term = op('neg', op('inf'));

/** The function studied: f, its restriction, or f's rule on another set. */
/** The convexity of a function: its intervals, convex (s > 0), concave (s < 0) or affine (s = 0), and its inflection points. */
interface Convexity {
  d2: Term;
  x: string;
  pieces: { s: number; set: Term }[];
  inflections: { at: Term; value: Term; approx: boolean }[];
  /** A point of each sign, for a counterexample. */
  witness: { t: Term; s: number } | null;
  /** Points inside S where f is defined and ∂²f is not. */
  undefinedInside: Term[];
  proof: Proof;
}

interface Studied {
  fn: Lambda;
  x: string;
  /** Its name in the table and the sentences: f, or g for a restriction or an extension. */
  name: string;
  S: Term;
  heading: string;
  /** g = f|_I, g = ƒ(…): what the name stands for, in the justification. */
  definition: string;
  /** f itself on its start set (no `on`): a periodic f may then be studied on one period. */
  plain: boolean;
  /** The name to write in a hint (f, or ƒ(…) without a name). */
  written: string;
}

/**
 * The table cannot be made as it is: the zeros of ∂f are infinitely many (or
 * not found on an unbounded interval), or the start set is not made of finitely
 * many intervals. A periodic f is then studied on one period.
 */
class UnboundedTable extends S4MError {
  constructor(message: string, readonly zeros: Term | null) { super(message); }
}

/** A point of the table: a number, or ±∞. */
interface Point { at: Term | null; inf: 0 | 1 | -1 }

/** What the table knows at a point. */
interface Col extends Point {
  /** In the start set studied: a closed end of it is one (shown ‖ when f is not defined there). */
  inS: boolean;
  inD: boolean;
  value: Term | null;
  left: Value | null;
  right: Value | null;
  derivative: '' | '0' | '‖';
  /** A zero of ∂f found by nsolve: its value is a decimal approximation. */
  approx: boolean;
  /** approx(variations(f)): the point as a decimal, for the table and the sentences (at stays exact). */
  shownAt?: Term;
  /** A zero of f inside an interval where it is monotone: 0 written on the arrow. */
  zero?: boolean;
  /** f(c) is the limit on that side (true when there is no side or no value). */
  contL: boolean;
  contR: boolean;
}

interface Sp { kind: 'defined' | 'undefined' | 'outside'; sign: 1 | -1 | 0 }

/** The table as computed, before it is written. */
interface Built {
  st: Studied;
  cols: Col[];
  spans: Sp[];
  /** The image of the function studied, null when a limit does not exist. */
  image: Term | null;
  /** The pieces of the image: intervals between the values at the ends (with the interval: span), and values at jumps. */
  ends: { lo: Bound; hi: Bound; span?: number }[];
  proof: Proof;
  /** Sentences under the table, before the extrema (∂f vanishing without changing sign). */
  notes: string[];
  /** f periodic, the table on one period: the points of the extrema are families c + Tℤ. */
  period: Term | null;
  /** approx(variations(f), n): the values written as decimals with n significant digits. */
  decimals?: number;
  /** The domain of the function studied (for limits computed afterwards: asymptotes). */
  D: Term;
  /** The sign of f: f > 0 on …, f < 0 on …, with its zeros. */
  signs: string | null;
  /** The sign of f on each interval of the table (0: f = 0 there), for the questions. */
  fSigns: (number | null)[];
}

/** An asymptote or a parabolic branch, as said and as drawn. */
interface Asymptote {
  text: string;
  proof: Proof;
  /** x = c, drawn vertically, with its equation. */
  vertical?: number;
  verticalLabel?: string;
  /** y = a·x + b on the side of ±∞, drawn from the last point of the table. */
  line?: { a: number; b: number; side: 1 | -1; label: string; below?: boolean };
}

/** An end of a piece of the image: a value reached (at a point) or a limit not reached. */
interface Bound {
  v: Term | null;
  inf: 0 | 1 | -1;
  reached: boolean;
  where: string[];
  /** Reached at this point (a point of the table). */
  at?: Term;
  /** Reached on all this interval (f constant there). */
  cover?: [Col, Col];
  /** At a zero of ∂f found by nsolve: a decimal value. */
  approx?: boolean;
}

/** In the lines of `about f, all`: where the table goes. */
export const TABLE_MARK = '\u0000table';

export abstract class VariationsEngine extends AnalysisEngine {
  /** The last table of variations, for the notebook (drawn as an HTML table). */
  lastTable: VariationTable | null = null;
  /** The last graph asked for with `graph f`, for the notebook. */
  lastGraph: GraphData | null = null;
  /** The last table of signs, for the notebook. */
  lastSigns: SignTable | null = null;

  // ---------------------------------------------------------------- statements

  /** variations, max and min asked alone: the table or the value, with their justification. */
  protected override async showAnalysis(expr: Term): Promise<string | null> {
    // approx(variations(f), n): the same table, its values as decimals (the justification stays exact).
    if (expr.t === 'op' && expr.op === 'fn:approx' && expr.args[0].t === 'op' && expr.args[0].op === 'variations') {
      const v = expr.args[0];
      const n = expr.args[1];
      const digits = n.t === 'num' && n.q === 1n && n.p >= 1n && n.p <= 1000n ? Number(n.p) : NaN;
      if (!Number.isFinite(digits)) throw new S4MError(`${show(expr)}: the number of significant digits must be an integer from 1 to 1000`);
      const exact = await this.build(v.args[0], v.args[1], `variations(${show(v.args[0])})`);
      const b = await this.decimalBuilt(exact, digits);
      const t = this.written(b);
      t.heading += `; values approximated, ${digits} significant digit${digits === 1 ? '' : 's'}`;
      t.extrema = [...(b.signs ? [b.signs] : []), ...b.notes, ...(await this.extremaOf(b))];
      t.graph = await this.graphOf(exact);
      this.lastTable = t;
      return [t.heading, tableText(t), ...t.extrema, 'Justification:', t.justification].join('\n');
    }
    if (expr.t === 'op' && expr.op === 'signs') {
      const t = await this.signTable(expr.args[0], expr.args[1], show(expr));
      this.lastSigns = t;
      return [t.heading, signTableText(t), ...(t.sentence ? [t.sentence] : []), 'Justification:', t.justification].join('\n');
    }
    if (expr.t === 'op' && expr.op === 'asymptotes') {
      const b = await this.build(expr.args[0], expr.args[1], `asymptotes(${show(expr.args[0])})`);
      const list = await this.asymptotesOf(b);
      const head = `Asymptotes of ${b.st.definition}${b.period ? ` (${b.st.name} is ${show(b.period)}-periodic)` : ''}`;
      if (!list.length) return `${head}: none (no infinite limit${b.cols.some((c) => c.inf) ? '' : ', and no end at ±∞'})`;
      return [`${head}:`, ...list.map((a) => renderProof(a.proof))].join('\n');
    }
    if (expr.t === 'op' && expr.op === 'graph' && (expr.args.length > 2 || expr.args[0].t === 'op' && expr.args[0].op === 'compose')) {
      const r = await this.graphsOf([expr.args[0], ...expr.args.slice(2)], expr.args[1]);
      this.lastGraph = r.g;
      return [`${r.g.heading}: drawn in the notebook`, ...r.lines].join('\n');
    }
    if (expr.t === 'op' && expr.op === 'graph') {
      // A tuple, a function on a finite set: its points.
      const points = await this.discreteCurve(expr.args[0], expr.args[1]);
      if (points) {
        this.lastGraph = points;
        return `${points.heading}, drawn in the notebook`;
      }
      const b = await this.build(expr.args[0], expr.args[1], `graph(${show(expr.args[0])})`);
      const g = await this.graphOf(b);
      this.lastGraph = g;
      return `${g.heading}: drawn in the notebook`;
    }
    if (expr.t === 'op' && expr.op === 'variations') {
      const b = await this.build(expr.args[0], expr.args[1], `variations(${show(expr.args[0])})`);
      const t = this.written(b);
      t.graph = await this.graphOf(b);
      t.extrema = [...(b.signs ? [b.signs] : []), ...b.notes, ...(await this.extremaOf(b))];
      this.lastTable = t;
      return [t.heading, tableText(t), ...t.extrema, 'Justification:', t.justification].join('\n');
    }
    if (expr.t === 'op' && expr.op === 'tangent') {
      return renderProof((await this.tangent(expr)).proof);
    }
    if (expr.t === 'op' && (expr.op === 'fmax' || expr.op === 'fmin')) {
      const r = await this.extremum(expr);
      return `${show(expr)} = ${show(r.value)}, at ${r.where}\n${renderProof(r.proof)}`;
    }
    return super.showAnalysis(expr);
  }

  /** max(f) and min(f) inside a term: their values, justified below. */
  protected override async resolveAnalysis(t: Term, steps: Proof[]): Promise<Term> {
    if (t.t === 'op' && (t.op === 'variations' || t.op === 'graph' || t.op === 'asymptotes' || t.op === 'signs')) throw new S4MError(`${show(t)} is a statement of its own: write it alone on its line`);
    if (t.t === 'op' && (t.op === 'fmax' || t.op === 'fmin')) {
      const r = await this.extremum(t);
      steps.push(r.proof);
      return r.value;
    }
    if (t.t === 'op' && t.op === 'compose') return this.composition(t, steps);
    if (t.t === 'op' && t.op === 'tangent') {
      const r = await this.tangent(t);
      if (!r.fn) throw new S4MError(`${show(t)}: ${r.text[0].toLowerCase()}${r.text.slice(1)}`);
      steps.push(r.proof);
      return r.fn;
    }
    return super.resolveAnalysis(t, steps);
  }

  /** f is increasing on I (strictly, decreasing): decided by the table on I. Null for another question. */
  protected async monotonicity(prop: Term): Promise<Answer | null> {
    if (prop.t !== 'op' || prop.op !== 'monotone') return null;
    const [f, I, dir, strict] = prop.args;
    const d = (dir as { p: bigint }).p;
    const num = (p: bigint): Term => ({ t: 'num', p, q: 1n });
    // Monotonic: increasing or decreasing (in the same sense, strictly or not).
    if (d === 2n) {
      const inc = (await this.monotonicity(op('monotone', f, I, num(1n), strict)))!;
      if (inc.value === 'True') return { value: 'True', proof: note(`${show(prop)}`, 'it is increasing there', [inc.proof!]) };
      const dec = (await this.monotonicity(op('monotone', f, I, num(-1n), strict)))!;
      if (dec.value === 'True') return { value: 'True', proof: note(`${show(prop)}`, 'it is decreasing there', [dec.proof!]) };
      return { value: 'False', proof: note(`${show(f)} is not monotonic on ${show(I)}: neither increasing nor decreasing`, 'both fail', [inc.proof!, dec.proof!]) };
    }
    // Constant: ∂f = 0 on every interval of the table, and no jump.
    if (d === 0n) {
      const b = await this.build(f, I, show(prop), true);
      const n = b.st.name;
      const i = b.spans.findIndex((s) => s.kind === 'defined' && s.sign !== 0);
      if (i < 0 && b.cols.every((c) => c.contL && c.contR)) return { value: 'True', proof: note(`${n} is constant on ${show(b.st.S)}`, `∂${n} = 0 on each interval of the table, and ${n} is continuous at their ends`, [b.proof]) };
      if (i >= 0) {
        const [a, c] = testPoints(b.cols[i], b.cols[i + 1]);
        const [fa, fc] = [await this.valueOf(b.st.fn, a), await this.valueOf(b.st.fn, c)];
        return { value: 'False', proof: note(`${n} is not constant on ${show(b.st.S)}: ${n}(${show(a)}) = ${show(fa)} ≠ ${n}(${show(c)}) = ${show(fc)}`, `∂${n} ${b.spans[i].sign > 0 ? '> 0' : '< 0'} on ${spanText(b.cols[i], b.cols[i + 1])}`, [b.proof]) };
      }
      const jump = b.cols.find((c) => !c.contL || !c.contR)!;
      return { value: 'False', proof: note(`${n} is not constant on ${show(b.st.S)}: it jumps at ${show(jump.at!)}`, `limits ${jump.left ? valueText(jump.left) : '—'} and ${jump.right ? valueText(jump.right) : '—'}`, [b.proof]) };
    }
    const up = (dir as { p: bigint }).p > 0n;
    const strictly = (strict as { p: bigint }).p > 0n;
    const b = await this.build(f, I, show(prop), true);
    const { st, cols, spans } = b;
    const name = st.name;
    const where = (i: number) => `]${pointShown(cols[i])}, ${pointShown(cols[i + 1])}[`;
    // f must be defined on all of I.
    const hole = spans.findIndex((s) => s.kind !== 'defined');
    if (hole >= 0 || cols.some((c, i) => i > 0 && i < cols.length - 1 && !c.inD)) {
      const at = hole >= 0 ? `on ${where(hole)}` : `at ${pointShown(cols.find((c, i) => i > 0 && i < cols.length - 1 && !c.inD)!)}`;
      throw new S4MError(`${show(prop)}: ${name} is not defined on all of ${show(st.S)} (not ${at}); ask the question on a part of D_${name}`);
    }
    const word = `${strictly ? 'strictly ' : ''}${up ? 'increasing' : 'decreasing'}`;
    const want = up ? 1 : -1;
    // A span going the other way, or flat for a strict question: two values that contradict it.
    for (let i = 0; i < spans.length; i++) {
      const s = spans[i];
      if (s.sign === want || (s.sign === 0 && !strictly)) continue;
      const [a, c] = testPoints(cols[i], cols[i + 1]);
      const [fa, fc] = [await this.valueOf(st.fn, a), await this.valueOf(st.fn, c)];
      const rel = s.sign === 0 ? '=' : (s.sign > 0) ? '<' : '>';
      const text = `${name}(${show(a)}) = ${show(fa)} ${rel} ${name}(${show(c)}) = ${show(fc)}, with ${show(a)} < ${show(c)}`;
      const sign = s.sign === 0 ? `∂${name} = 0` : s.sign > 0 ? `∂${name} > 0` : `∂${name} < 0`;
      return { value: 'False', proof: note(`${name} is not ${word} on ${show(st.S)}: ${text}`, `${sign} on ${where(i)}`, [b.proof]) };
    }
    // At a point where f jumps, the values on each side must keep the order.
    for (let i = 1; i < cols.length - 1; i++) {
      const c = cols[i];
      if (!c.value || (await this.continuous(c, c.left) && await this.continuous(c, c.right))) continue;
      const order = async (a: Value | Term | null, b: Value | Term | null) => this.order(a, b);
      const l = await order(c.left, c.value);
      const r = await order(c.value, c.right);
      const ok = (o: number | null) => o !== null && (up ? o <= 0 : o >= 0);
      if (!ok(l) || !ok(r)) {
        return { value: 'False', proof: note(`${name} is not ${word} on ${show(st.S)}: it jumps at ${show(c.at!)} the wrong way`, `${name}(${show(c.at!)}) = ${show(c.value)}, limits ${valueText(c.left!)} on the left and ${valueText(c.right!)} on the right`, [b.proof]) };
      }
    }
    const zeros = cols.filter((c, i) => i > 0 && i < cols.length - 1 && c.derivative === '0').map((c) => show(c.at!));
    const sign = `∂${name} ${up ? (strictly ? '> 0' : '≥ 0') : strictly ? '< 0' : '≤ 0'}`;
    const except = strictly && zeros.length ? `, except at ${zeros.join(', ')} where it vanishes` : '';
    return { value: 'True', proof: note(`${name} is ${word} on ${show(st.S)}`, `${sign} on each interval of the table${except}: ${name} is ${word} on each, and continuous at their ends`, [b.proof]) };
  }

  /** max(f), min(f), max(f, I), min(f, I): the value, where it is reached, the justification. */
  private async extremum(t: Extract<Term, { t: 'op' }>): Promise<{ value: Term; where: string; proof: Proof }> {
    const b = await this.build(t.args[0], t.args[1], show(t));
    const isMax = t.op === 'fmax';
    const e = await this.extremumOf(b, isMax);
    const word = isMax ? 'maximum' : 'minimum';
    if (!e.value) throw new S4MError(`${show(t)}: no ${word}: ${e.why}`);
    if (e.approx) throw new S4MError(`${show(t)}: the ${word} is reached at ${e.where}, a zero of ∂${b.st.name} found by nsolve: its exact value is not known (≈ ${show(e.value)})`);
    return { value: e.value, where: e.where, proof: note(`${show(t)} = ${show(e.value)}`, `the ${word} of Im_${b.st.name} = ${show(b.image!)}, reached at ${e.where}`, [b.proof]) };
  }

  // ---------------------------------------------------------------- composition

  /** The sets already computed for f ∘ g, so that Let h := f ∘ g does not compute them again. */
  protected composed = new WeakMap<Term, { domain: Term; image: Term | null }>();

  /** A function declared without a rule (f ∈ 𝓕(A → B)): f ∘ g stays a symbolic term. */
  private declaredFunction(f: Term): boolean {
    return f.t === 'sym' && this.kb.hyps.some((h) => h.prop.t === 'op' && h.prop.op === 'in' && key(h.prop.args[0]) === key(f)
      && h.prop.args[1].t === 'op' && (h.prop.args[1].op === 'Fun' || h.prop.args[1].op === 'FA'));
  }

  /**
   * f ∘ g: the function x ↦ f(g(x)), its start set {x ∈ Src_g : g(x) ∈ Src_f}
   * where f(g(x)) has a value (the whole of Src_g when Tgt_g ⊆ Src_f), its
   * arrival set its image, else Tgt_f. Rules by pieces compose piece by piece.
   */
  protected async composition(t: Extract<Term, { t: 'op' }>, steps: Proof[]): Promise<Term> {
    const [f0, g0] = t.args;
    const [f, g] = [await this.resolveAnalysis(f0, steps), await this.resolveAnalysis(g0, steps)];
    const shown = show(t);
    // f ∘ (a, b, c) = (f(a), f(b), f(c)): a tuple is a function on ⟦1, n⟧.
    const tupleOf = (u: Term) => { const v = u.t === 'sym' ? this.kb.symbols.get(u.name)?.value : u; return v && v.t === 'op' && v.op === 'tuple' ? v : null; };
    const [tf, tg] = [tupleOf(f), tupleOf(g)];
    // (a, b, c) as a function: k ↦ a if k = 1, b if k = 2, c if k = 3, from ⟦1, 3⟧ onto {a, b, c}.
    const asRule = (t: Extract<Term, { t: 'op' }>): Lambda => {
      const k: Term = { t: 'var', name: 'k' };
      const body = op('pieces', ...t.args.map((c, j) => op('piece', c, op('eq', k, num(BigInt(j + 1))))));
      return op('lambda', k, body, op('inter', op('icc', num(1n), num(BigInt(t.args.length))), { t: 'set', name: 'Z' }), op('finite', ...t.args)) as Lambda;
    };
    // (a, b, c) ∘ (3, 1): (c, a), when every component of the right one is an index of the left one.
    if (tf && tg) {
      const n = tf.args.length;
      const parts: Term[] = [];
      for (const j of tg.args) {
        const k = this.expandDefinitions(j);
        if (!(k.t === 'num' && k.q === 1n && k.p >= 1n && k.p <= BigInt(n))) throw new S4MError(`${shown}: ${show(j)} ∉ ⟦1, ${n}⟧ = Src_${show(f0)}, so ${shown} is not a tuple`);
        parts.push(tf.args[Number(k.p) - 1]);
      }
      const t = op('tuple', ...parts);
      steps.push(note(`${shown} = ${show(t)}`, `(${shown})_k = ${show(f0)}_(${show(g0)}_k): the components of ${show(f0)} at the indices given by ${show(g0)}`));
      return t;
    }
    const [F, G] = [tf ? asRule(tf) : this.asFunction(f), this.asFunction(g)];
    if (tg && F) {
      const Sf = this.resolveOperators(isAuto(partsOf(F).start) ? (partsOf(F).start as Extract<Term, { t: 'op' }>).args[0] : partsOf(F).start);
      const parts: Term[] = [];
      for (const c of tg.args) {
        const inside = await this.decideExpanded(op('in', this.expandDefinitions(c), Sf));
        if (inside.value !== 'True') throw new S4MError(`${shown}: ${show(c)} ∉ Src_${show(f0)} = ${show(Sf)}${inside.value === 'False' ? '' : ' (not proved)'}, so ${shown} is not a tuple`);
        parts.push(fold(applyRule(F, c)));
      }
      const t = op('tuple', ...parts);
      steps.push(note(`${shown} = ${show(t)}`, `a tuple is a function on ⟦1, ${tg.args.length}⟧: (${shown})_k = ${show(f0)}(${show(g0)}_k)`));
      return t;
    }
    if (!F || !G) {
      const bad = [f, g].find((u) => !this.asFunction(u) && !this.declaredFunction(u));
      if (bad) throw new S4MError(`${shown}: ${show(bad)} is not a function`);
      return op('compose', f, g); // declared functions: a term, for the theorems
    }
    // A name as an index or before a bracket: Src_(f ∘ g), (f ∘ g)(x).
    const [nf, ng] = [f0, g0].map((u) => (u.t === 'sym' ? u.name : `(${show(u)})`));
    const pf = partsOf(F), pg = partsOf(G);
    const [bf, bg] = [this.expandDefinitions(pf.body), this.expandDefinitions(pg.body)];
    const isPieces = (b: Term) => b.t === 'op' && b.op === 'pieces';
    const y = pg.x;
    // The rule: f's rule at g(x); g by pieces: f at each piece.
    let body: Term;
    if (isPieces(bg)) {
      if (isPieces(bf)) throw new S4MError(`${shown}: f and g both by pieces: not handled yet`);
      body = op('pieces', ...(bg as Extract<Term, { t: 'op' }>).args.map((p) => {
        const [e, c] = (p as Extract<Term, { t: 'op' }>).args;
        return op('piece', applyRule({ ...F, args: [F.args[0], bf, ...F.args.slice(2)] } as Lambda, e), c);
      }));
    } else {
      body = applyRule({ ...F, args: [F.args[0], bf, ...F.args.slice(2)] } as Lambda, bg);
    }
    const [Sf, Sg, Tf, Tg] = [pf.start, pg.start, pf.arrival, pg.arrival].map((s) => this.resolveOperators(isAuto(s) ? (s as Extract<Term, { t: 'op' }>).args[0] : s));
    const proof: Proof[] = [];
    // 1. {x ∈ Src_g : g(x) ∈ Src_f}.
    let A1: Term | null;
    let viaRule = false;
    const within = await this.rangesWithin(Tg, Sf).catch(() => false);
    if (within) {
      A1 = Sg;
      proof.push(note(`{${y} ∈ Src_${ng} : ${ng}(${y}) ∈ Src_${nf}} = Src_${ng} = ${show(Sg)}`, `Tgt_${ng} = ${show(Tg)} ⊆ Src_${nf} = ${show(Sf)}`));
    } else {
      A1 = (await this.analyseRule(y, bg, Sg, Sf, Sf)).domain;
      // g(x) ∈ I ∪ J: solved for each interval, then the union.
      const comps = this.componentsOf(Sf);
      if (A1 && A1.t === 'op' && A1.op === 'builder' && comps && comps.length > 1) {
        const pieces: Term[] = [];
        for (const c of comps) {
          const I = unionOfRanges([c]);
          const d = (await this.analyseRule(y, bg, Sg, I, I)).domain;
          if (!d || (d.t === 'op' && d.op === 'builder')) { pieces.length = 0; break; }
          pieces.push(d);
        }
        if (pieces.length) A1 = this.normalized(pieces.reduce((u, v) => op('union', u, v)));
      }
      if (A1 && A1.t === 'op' && A1.op === 'builder') A1 = null;
      // Src_f finite ({1, 2, 3} for a tuple): g(x) = v solved for each of its elements, the solutions put together.
      const listed = !A1 ? finiteSet(Sf) : null;
      if (!A1 && listed && listed.t === 'op' && listed.op === 'finite' && listed.args.length <= 50) {
        let t = 't_';
        while (this.kb.symbols.has(t)) t += '_';
        const T: Term = { t: 'sym', name: t };
        const saved = this.kb.clone();
        const found: Term[] = [];
        try {
          this.declare(t, 'generic', null, null);
          await this.hypothesis(op('in', T, Sg));
          for (const v of listed.args) {
            const r = await this.solutions(op('eq', replaceX(toSym(bg, y), y, T), v), t).catch(() => null);
            const set = r?.set;
            if (!set || !(set.t === 'op' && set.op === 'finite')) { found.length = 0; found.push(op('fail')); break; }
            found.push(...set.args);
          }
        } finally {
          this.kb.restore(saved);
        }
        if (!(found.length === 1 && found[0].t === 'op' && found[0].op === 'fail')) {
          const kept: Term[] = [];
          for (const c of found) if (await this.member(c, Sg)) kept.push(c);
          A1 = op('finite', ...kept);
          viaRule = true;
          proof.push(note(`{${y} ∈ Src_${ng} : ${ng}(${y}) ∈ Src_${nf}} = ${show(A1)}`, `${ng}(${y}) = v solved for each v ∈ ${show(listed)}`));
        }
      }
      // Src_f is where f's rule has a value: {x : g(x) ∈ Src_f} is where f(g(x)) has one.
      if (!A1) {
        const natural = (await this.analyseRule(pf.x, bf, R, null, R).catch(() => ({ domain: null }))).domain;
        if (natural && (await this.decideExpanded(op('eq', natural, Sf))).value === 'True') {
          const d = (await this.analyseRule(y, body, Sg, null, R).catch(() => ({ domain: null }))).domain;
          if (d && !(d.t === 'op' && d.op === 'builder')) {
            A1 = d;
            viaRule = true;
            proof.push(note(`{${y} ∈ Src_${ng} : ${ng}(${y}) ∈ Src_${nf}} = ${show(d)}`, `Src_${nf} = ${show(Sf)} is where the rule of ${nf} has a value: this is where ${show(toSym(body, y))} has one`));
          }
        }
      }
      if (!A1) throw new S4MError(`${shown}: {${y} ∈ Src_${ng} : ${ng}(${y}) ∈ Src_${nf}} could not be computed; give ${ng} a smaller start set: ${nf} ∘ ${ng}|_I`);
      if (!viaRule) proof.push(note(`{${y} ∈ Src_${ng} : ${ng}(${y}) ∈ Src_${nf}} = ${show(A1)}`, `${ng}(${y}) = ${show(applyRule(G, { t: 'sym', name: y }))} ∈ ${show(Sf)}, solved for ${y} ∈ ${show(Sg)}`));
    }
    // 2. Where f(g(x)) has a value, and the image.
    const empty = (s: Term) => s.t === 'op' && s.op === 'finite' && !s.args.length;
    let start: Term, arrival: Term;
    if (empty(A1)) {
      start = op('finite');
      arrival = op('finite');
      proof.push(note(`Src = ∅: ${shown} is the empty function`, 'no element of Src_' + ng + ' has an image in Src_' + nf));
    } else {
      // f has a value on all of Src_f: f(g(x)) has one on all of A1.
      // (A tuple has a value at each index.)
      const Df = tf ? Sf : (f.t === 'sym' ? this.kb.symbols.get(f.name)?.domain : null) ?? (await this.analyseRule(pf.x, bf, Sf, null, Tf)).domain;
      const whole = Df ? key(Df) === key(Sf) || (await this.rangesWithin(Sf, Df).catch(() => false)) : false;
      const r = await this.analyseRule(y, body, A1, null, Tf).catch(() => ({ domain: null, image: null }));
      // On a finite start set, the image is the set of the values.
      if (whole && !r.image && A1.t === 'op' && A1.op === 'finite') {
        const values: Term[] = [];
        for (const c of A1.args) values.push(await this.valueOf(op('lambda', { t: 'var', name: y }, body, A1, Tf) as Lambda, c));
        r.image = this.normalized(op('finite', ...values.filter((v, i) => values.findIndex((w) => key(w) === key(v)) === i)));
      }
      if (whole) r.domain = A1;
      if (!r.domain) throw new S4MError(`${shown}: the set of definition of x ↦ ${show(toSym(body, y))} could not be computed`);
      start = r.domain;
      if (key(start) !== key(A1)) proof.push(note(`Src = ${show(start)}`, `where ${show(toSym(body, y))} has a value`));
      if (empty(start)) {
        arrival = op('finite');
        proof.push(note(`Src = ∅: ${shown} is the empty function`, 'no value anywhere'));
      } else if (r.image) {
        arrival = r.image;
        proof.push(note(`Tgt = Im = ${show(r.image)}`, `image of ${show(start)}`));
      } else {
        arrival = Tf;
        proof.push(note(`Tgt = Tgt_${nf} = ${show(Tf)} (image not computed)`, `Im ⊆ Tgt_${nf}`));
      }
    }
    const h = op('lambda', { t: 'var', name: y }, body, start, arrival) as Lambda;
    this.composed.set(h, { domain: start, image: proof.some((p) => (p.text ?? '').includes('image not computed')) ? null : arrival });
    steps.push(note(`${shown} = ${show(h)}`, `(${shown})(${y}) = ${nf}(${ng}(${y}))`, proof));
    return h;
  }

  /** The compositions in t replaced by their functions (for the statements that study a function). */
  protected async withCompositions(t: Term, steps: Proof[]): Promise<Term> {
    if (t.t !== 'op') return t;
    if (t.op === 'compose') return this.composition(t, steps);
    const args: Term[] = [];
    for (const a of t.args) args.push(await this.withCompositions(a, steps));
    return { ...t, args };
  }

  // ---------------------------------------------------------------- graphs of functions on finite sets

  /**
   * The points (k, f(k)) of a tuple or of a function whose start set is finite:
   * its graph is these points, with no curve between them. Null for another
   * function; an error when a value is not a real number with a value.
   */
  protected async discreteCurve(f0: Term, on: Term): Promise<GraphData | null> {
    const v = f0.t === 'sym' ? this.kb.symbols.get(f0.name)?.value : f0;
    const tuple = v && v.t === 'op' && v.op === 'tuple' ? v : null;
    const fn = tuple ? null : this.asFunction(f0);
    if (!tuple && !fn) return null;
    let xs: Term[];
    if (tuple) xs = tuple.args.map((_, k) => num(BigInt(k + 1)));
    else {
      const start = partsOf(fn!).start;
      const S = this.resolveOperators(isAuto(start) ? (start as Extract<Term, { t: 'op' }>).args[0] : start);
      const listed = finiteSet(S) ?? finiteSet(this.normalized(S));
      if (!listed || listed.t !== 'op' || listed.op !== 'finite') return null;
      xs = listed.args;
    }
    if (!(on.t === 'op' && on.op === 'keep')) {
      const I = this.resolveOperators(on);
      const kept: Term[] = [];
      for (const k of xs) if (await this.member(k, I)) kept.push(k);
      xs = kept;
    }
    if (xs.length > 500) throw new S4MError(`graph(${show(f0)}): ${xs.length} points, 500 at most`);
    const name = f0.t === 'sym' ? f0.name : 'f';
    const points: GraphPoint[] = [];
    for (const k of xs) {
      // The value with the objects' definitions replaced (a := 1 in a rule a if x = 1, …).
      const y = tuple ? this.expandDefinitions(tuple.args[Number((k as { p: bigint }).p) - 1]) : this.expandDefinitions(await this.valueOf(fn!, k));
      const [px, py] = [floatOf(k), floatOf(y)];
      if (!Number.isFinite(px) || !Number.isFinite(py)) throw new S4MError(`graph(${show(f0)}): ${name}(${show(k)}) = ${show(y)} is not a real number with a value, so it cannot be drawn`);
      points.push({ x: px, y: py, filled: true, label: `(${show(k)}, ${show(y)})` });
    }
    const X = points.map((p) => p.x), Y = points.map((p) => p.y);
    const [x0, x1] = X.length ? [Math.min(...X), Math.max(...X)] : [0, 1];
    const [y0, y1] = Y.length ? [Math.min(...Y), Math.max(...Y)] : [0, 1];
    const mx = Math.max(1, (x1 - x0) * 0.1), my = Math.max(1, (y1 - y0) * 0.1);
    return {
      heading: `Graph of ${name}: ${points.length} point${points.length === 1 ? '' : 's'}`,
      name, x: 'x', rule: { t: 'num', p: 0n, q: 1n },
      xmin: x0 - mx, xmax: x1 + mx, ymin: Math.min(0, y0 - my), ymax: Math.max(0, y1 + my),
      breaks: [], asymptotes: [], lines: [], verticalLabels: [], points, period: null, piTicks: false, discrete: true,
    };
  }

  // ---------------------------------------------------------------- several graphs

  /**
   * graph(f, g, …): the curves in one frame, each in its colour, the window
   * holding them all (or I for all), and their intersection points, exact
   * (solve on the window) or certified (nsolve).
   */
  protected async graphsOf(fs: Term[], on: Term): Promise<{ g: GraphData; lines: string[] }> {
    if (fs.length > 6) throw new S4MError(`graph: at most 6 curves (${fs.length} given)`);
    const steps: Proof[] = [];
    const curves: { g: GraphData; fn: Lambda | null; D: Term; legend: string }[] = [];
    for (const f0 of fs) {
      // tangent(f, a) and the like: their values first.
      const has = (t: Term): boolean => t.t === 'op' && (['tangent', 'fmax', 'fmin', 'lim', 'limf', 'deriv', 'pderiv', 'compose'].includes(t.op) || t.args.some(has));
      const f = has(f0) ? await this.resolveAnalysis(f0, steps) : f0;
      const points = await this.discreteCurve(f, on);
      if (points) {
        // No intersections are looked for with a set of points.
        curves.push({ g: { ...points, legend: f0.t === 'sym' ? f0.name : show(f0) }, fn: null, D: op('finite'), legend: f0.t === 'sym' ? f0.name : show(f0) });
        continue;
      }
      const b = await this.build(f, on, `graph(${show(f0)})`);
      const g = await this.graphOf(b);
      const legend = f0.t === 'sym' ? f0.name : `${b.st.name} = ${show(f0)}`;
      curves.push({ g: { ...g, legend }, fn: b.st.fn, D: b.D, legend: f0.t === 'sym' ? f0.name : b.st.name });
    }
    const gs = curves.map((c) => c.g);
    const xmin = Math.min(...gs.map((g) => g.xmin)), xmax = Math.max(...gs.map((g) => g.xmax));
    const ymin = Math.min(...gs.map((g) => g.ymin)), ymax = Math.max(...gs.map((g) => g.ymax));
    // The window as exact numbers, for the intersections.
    const exact = (v: number): Term => {
      const q = 1000000n;
      return fold({ t: 'num', p: BigInt(Math.round(v * 1e6)), q });
    };
    const keep = on.t === 'op' && on.op === 'keep';
    const W = keep ? op('icc', exact(xmin), exact(xmax)) : this.resolveOperators(on);
    const intersections: GraphPoint[] = [];
    const lines: string[] = [];
    for (let i = 0; i < curves.length; i++) {
      for (let j = i + 1; j < curves.length; j++) {
        const [a, c] = [curves[i], curves[j]];
        if (a.g.discrete || c.g.discrete) continue;
        const pair = `${a.legend} and ${c.legend}`;
        try {
          const found = await this.meetings(a.fn!, c.fn!, W, a.D, c.D);
          if (found === 'same') { lines.push(`${pair} coincide on ${show(this.normalized(W))}.`); continue; }
          if (!found.length) { lines.push(`${pair} do not meet on ${show(this.normalized(W))}.`); continue; }
          const text = found.map((p) => `(${p.approx ? '≈ ' : ''}${show(p.at)}, ${p.approx ? '≈ ' : ''}${show(p.value)})`);
          lines.push(`Intersection point${found.length > 1 ? 's' : ''} of ${pair}: ${text.join(', ')}.`);
          found.forEach((p, k) => {
            const [px, py] = [floatOf(p.at), floatOf(p.value)];
            if (Number.isFinite(px) && Number.isFinite(py)) intersections.push({ x: px, y: py, filled: true, label: text[k] });
          });
        } catch (e) {
          lines.push(`Intersection points of ${pair}: not computed (${(e instanceof Error ? e.message : String(e)).split('\n')[0]}).`);
        }
      }
    }
    const names = curves.map((c) => c.legend).join(', ');
    const one = curves.length === 1 ? `Graph of ${gs[0].legend}` : `Graphs of ${names}`;
    const heading = keep ? one : `${one}, for x ∈ ${show(W)}`;
    const [first, ...others] = gs;
    return {
      g: { ...first, heading, xmin, xmax, ymin, ymax, others, intersections, piTicks: gs.some((g) => g.piTicks) },
      lines: [...lines, ...(steps.length ? ['where:', ...steps.map(renderProof)] : [])],
    };
  }

  /** The points where f = g on W (and where both are defined): 'same' when they coincide there. */
  private async meetings(f: Lambda, g: Lambda, W: Term, Df: Term, Dg: Term): Promise<{ at: Term; value: Term; approx: boolean }[] | 'same'> {
    const [pf, pg] = [partsOf(f), partsOf(g)];
    if ([pf.body, pg.body].some((b) => b.t === 'op' && b.op === 'pieces')) throw new S4MError('a rule by pieces');
    // Only where both are defined.
    const where = this.normalized(op('inter', W, op('inter', Df, Dg)));
    if (where.t === 'op' && where.op === 'finite' && !where.args.length) return [];
    // nsolve works on an interval: one at a time.
    const parts = this.componentsOf(where);
    if (parts && parts.length > 1) {
      const all: { at: Term; value: Term; approx: boolean }[] = [];
      for (const part of parts) {
        const found = await this.meetings(f, g, unionOfRanges([part]), Df, Dg);
        if (found === 'same') return 'same';
        all.push(...found);
      }
      return all;
    }
    W = where;
    const saved = this.kb.clone();
    let t = 't_';
    while (this.kb.symbols.has(t)) t += '_';
    const T: Term = { t: 'sym', name: t };
    const at = (p: { x: string; body: Term }) => replaceX(toSym(p.body, p.x), p.x, T);
    let found: { set: Term }, approx = false;
    try {
      this.declare(t, 'generic', null, null);
      await this.hypothesis(op('in', T, W));
      const prop = op('eq', at(pf), at(pg));
      try {
        found = await this.solutions(prop, t);
      } catch {
        found = await this.solutions(prop, t, false, 10);
        approx = true;
      }
    } finally {
      this.kb.restore(saved);
    }
    let set = found.set;
    if (!(set.t === 'op' && set.op === 'finite')) set = this.normalized(op('inter', set, W));
    if (!(set.t === 'op' && set.op === 'finite')) {
      if ((await this.rangesWithin(W, set).catch(() => false))) return 'same';
      throw new S4MError(`the solutions are ${show(set)}`);
    }
    const out: { at: Term; value: Term; approx: boolean }[] = [];
    for (const c of set.args) {
      if (!(await this.member(c, W)) || !(await this.member(c, Df)) || !(await this.member(c, Dg))) continue;
      let value = await this.valueOf(f, c);
      if (approx) {
        // f(c) or g(c), whichever is the plainer decimal (0 for g = 0 rather than 2.5·10⁻¹¹).
        const both = await Promise.all([value, await this.valueOf(g, c)].map((v) => approximateNumber(v, 10).catch(() => v)));
        value = show(both[1]).length < show(both[0]).length ? both[1] : both[0];
      }
      out.push({ at: c, value, approx });
    }
    const order = await Promise.all(out.map((p) => floatOf(p.at)));
    return out.map((p, k) => ({ p, v: order[k] })).sort((u, v) => u.v - v.v).map((u) => u.p);
  }

  // ---------------------------------------------------------------- tangents

  /**
   * tangent(f, a): the affine function x ↦ ∂f(a)·(x - a) + f(a) when f is
   * differentiable at a; otherwise the limits of (f(x) - f(a))/(x - a) on each
   * side tell what there is: a half-tangent at an end of D_f, a vertical
   * tangent, two half-tangents (an angular point, a cusp), or none.
   */
  protected async tangent(t: Extract<Term, { t: 'op' }>): Promise<{ fn: Lambda | null; text: string; proof: Proof }> {
    const [f, a] = t.args;
    const shown = show(t);
    const fn = this.asFunction(f);
    if (!fn) throw new S4MError(`${shown}: ${show(f)} is not a function defined by a rule`);
    const n = f.t === 'sym' ? f.name : 'f';
    const { x, body, start } = partsOf(fn);
    const at = this.resolveOperators(a);
    if (symbolsOf(at).size) throw new S4MError(`${shown}: ${show(at)} must be a number`);
    const D = (f.t === 'sym' ? this.kb.symbols.get(f.name)?.domain : undefined) ?? (await this.analyseRule(x, body, start, null, R)).domain ?? start;
    if (!(await this.member(at, D))) throw new S4MError(`${shown}: ${n} is not defined at ${show(at)} (D_${n} = ${show(D)}), so it has no tangent there`);
    const value = await this.valueOf(fn, at);
    const X: Term = { t: 'sym', name: x };
    const num = (p: number): Term => ({ t: 'num', p: BigInt(p), q: 1n });
    // The line y = m·(x - a) + f(a), as a·x + b.
    const line = async (m: Term): Promise<Term> => {
      const b = await this.simplifiedNumber(fold(op('sub', value, op('mul', m, at))));
      if ((await this.order(m, ZERO)) === 0) return b;
      return linear(m, X, (await this.order(b, ZERO)) === 0 ? null : b);
    };
    const affine = (e: Term): Lambda => op('lambda', { t: 'var', name: x }, toVar(e, x), R, R) as Lambda;
    const minusA = (await this.order(at, ZERO)) === 0 ? x : `(${x} ${((await this.order(at, ZERO)) ?? 0) < 0 ? `+ ${show(fold(op('neg', at)))}` : `- ${show(at)}`})`;
    const eq = `y = ${n}'(${show(at)})·${minusA} + ${n}(${show(at)})`;
    // At an end of D_f, the tangent is a half-tangent.
    const end = !sideIn(D, at, -1) ? 1 : !sideIn(D, at, 1) ? -1 : 0;
    const kind = end ? `Half-tangent to ${n} at ${show(at)}, ${end < 0 ? 'on the left' : 'on the right'}` : `Tangent to ${n} at ${show(at)}`;
    // Differentiable at a: the slope is ∂f(a).
    try {
      const d = await this.deriveFunction(fn, { t: 'sym', name: n }, 1);
      if (await this.member(at, partsOf(d.f).start)) {
        const slope = await this.valueOf(d.f, at);
        const e = await line(slope);
        const why = d.proof.children.find((c) => (c.text ?? show(c.prop)).includes(` at ${show(at)}`));
        return {
          fn: affine(e),
          text: `${kind}: y = ${show(e)}`,
          proof: note(`${kind}: y = ${show(e)}`, `${eq}, with ${n}(${show(at)}) = ${show(value)} and ∂${n}(${show(at)}) = ${show(slope)}`, why ? [why] : [d.proof]),
        };
      }
    } catch { /* ∂f not computed: the limits below */ }
    // Otherwise: the limit of the difference quotient on each side.
    const ruleNear = await this.pieceNear(fn, x, at);
    const quotient = (rule: Term) => op('div', op('sub', rule, value), op('sub', X, at));
    const steps: Proof[] = [];
    const sides: { side: -1 | 1; v: Value | null }[] = [];
    for (const side of [-1, 1] as const) {
      if (!sideIn(D, at, side)) continue;
      const q = quotient(ruleNear(side));
      const shownLim = op('lim', q, X, at, num(side));
      const r = await this.limitOn(q, x, D, at, num(side), shownLim, (s) => quotient(ruleNear(s))).catch(() => null);
      if (r) steps.push(r.proof);
      sides.push({ side, v: r ? r.value : null });
    }
    const word = (s: -1 | 1) => (s < 0 ? 'on the left' : 'on the right');
    const why = (text: string) => note(text, `limits of (${n}(${x}) - ${n}(${show(at)}))/${minusA} at ${show(at)}`, steps);
    if (!sides.length) throw new S4MError(`${shown}: ${show(at)} is an isolated point of D_${n}: no tangent there`);
    const unknown = sides.find((s) => !s.v || s.v.kind === 'bounded');
    if (unknown) {
      const text = `No tangent to ${n} at ${show(at)}: the difference quotient has no limit ${word(unknown.side)}${unknown.v ? '' : ' (or it could not be computed)'}`;
      return { fn: null, text, proof: why(text) };
    }
    const halves: string[] = [];
    for (const s of sides) {
      const v = s.v!;
      if (v.kind === 'finite') { halves.push(`y = ${show(await line(v.v))} ${word(s.side)}`); }
      else halves.push(`x = ${show(at)} (vertical) ${word(s.side)}`);
    }
    // One side only, at an end of D_f: a half-tangent.
    if (sides.length === 1) {
      const v = sides[0].v!;
      if (v.kind === 'finite') {
        const e = await line(v.v);
        const text = `Half-tangent to ${n} at ${show(at)}, ${word(sides[0].side)}: y = ${show(e)}`;
        return { fn: affine(e), text, proof: why(text) };
      }
      const text = `Vertical half-tangent to ${n} at ${show(at)}, ${word(sides[0].side)}: x = ${show(at)}`;
      return { fn: null, text, proof: why(text) };
    }
    const [l, r] = [sides[0].v!, sides[1].v!];
    if (l.kind === 'finite' && r.kind === 'finite' && (await this.order(l.v, r.v)) === 0) {
      // The same limit on each side: f is differentiable at a after all (a junction of pieces).
      const e = await line(l.v);
      const text = `Tangent to ${n} at ${show(at)}: y = ${show(e)}`;
      return { fn: affine(e), text, proof: note(text, `${eq}, ${n} being differentiable at ${show(at)}: the difference quotient has the limit ${show(l.v)} on each side`, steps) };
    }
    if (l.kind === 'inf' && r.kind === 'inf') {
      const text = l.sign === r.sign
        ? `Vertical tangent to ${n} at ${show(at)}: x = ${show(at)}`
        : `No tangent to ${n} at ${show(at)}: a cusp, with the vertical half-tangent x = ${show(at)} on each side`;
      return { fn: null, text, proof: why(text) };
    }
    const text = `No tangent to ${n} at ${show(at)}: two half-tangents, ${halves.join(', ')}`;
    return { fn: null, text, proof: why(text) };
  }

  // ---------------------------------------------------------------- convexity

  /**
   * The convexity of f on S, from the sign of ∂²f (a table of signs, not
   * shown): convex where ∂²f ≥ 0 (∂f increasing), concave where ∂²f ≤ 0; an
   * inflection point where ∂²f changes sign, f being differentiable there.
   */
  protected async convexity(name: string, fn: Lambda, S: Term, D: Term, shown: string, periodic = false): Promise<Convexity> {
    const { x, body } = partsOf(fn);
    if (body.t === 'op' && body.op === 'pieces') throw new S4MError(`${shown}: a rule by pieces: convexity not computed`);
    const e = toSym(body, x);
    const d2 = await this.deriveExpression(e, x, 2);
    const d1 = await this.deriveExpression(e, x, 1);
    const compS = this.componentsOf(S), compD = this.componentsOf(D);
    if (!compS || !compD) throw new S4MError(`${shown}: ${show(S)} is not a union of finitely many intervals`);
    const steps: Proof[] = [...d2.steps];
    const pieces: { s: number; set: Term }[] = [];
    const inflections: { at: Term; value: Term; approx: boolean }[] = [];
    let witness: { t: Term; s: number } | null = null;
    const undefinedInside: Term[] = [];
    if (!symbolsOf(d2.value).has(x)) {
      // ∂²f constant: one sign on every interval of S.
      const s = await this.order(d2.value, ZERO);
      if (s === null) throw new S4MError(`${shown}: the sign of ∂²${name} = ${show(d2.value)} could not be decided`);
      for (const r of compS) pieces.push({ s, set: unionOfRanges([r]) });
    } else {
      // A fresh name for the variable, in case x is an object with a value.
      let v = x;
      while (this.kb.symbols.get(v)?.value) v += '_';
      const data = await this.signData(v === x ? d2.value : replaceX(d2.value, x, { t: 'sym', name: v }), S, shown);
      steps.push(...data.steps.map((p) => (v === x ? p : renamed(p, v, x))));
      const { cols, signs, marks } = data;
      const inFD = async (t: Term) => (await this.inComponents(compS, t)) && (await this.inComponents(compD, t));
      const differentiableAt = async (t: Term) => {
        try { await this.checkDomains(fold(replaceX(d1.value, x, t))); return true; } catch { return false; }
      };
      const point = (c: Point) => (c.inf ? (c.inf > 0 ? PLUS_INF : MINUS_INF) : c.at!);
      for (let i = 0; i < signs.length; i++) {
        const s = signs[i];
        if (!s) continue;
        if (!witness || s < 0) witness = witness && witness.s < 0 ? witness : { t: between(cols[i], cols[i + 1]), s };
        // Across a zero of ∂²f where its sign does not change: one interval.
        let j = i;
        while (j + 1 < signs.length && signs[j + 1] === s && marks[j + 1] === '0') j++;
        const lo = !cols[i].inf && (await inFD(cols[i].at!));
        const hi = !cols[j + 1].inf && (await inFD(cols[j + 1].at!));
        pieces.push({ s, set: cols[i].inf < 0 && cols[j + 1].inf > 0 ? R : op(lo ? (hi ? 'icc' : 'ico') : hi ? 'ioc' : 'ioo', point(cols[i]), point(cols[j + 1])) });
        i = j;
      }
      for (let k = 1; k + 1 < cols.length; k++) {
        const c = cols[k];
        if (c.inf || !(await inFD(c.at!))) continue;
        const [l, r] = [signs[k - 1], signs[k]];
        if (marks[k] === '‖' && l && r) undefinedInside.push(c.at!);
        if (!l || !r || l === r || !(await differentiableAt(c.at!))) continue;
        inflections.push({ at: c.at!, value: await this.valueOf(fn, c.at!), approx: data.approx.has(key(c.at!)) });
      }
      // f periodic, studied on one period: its ends are one point, an inflection point if the sign changes across it.
      const [first, last] = [cols[0], cols[cols.length - 1]];
      const [s0, s1] = [signs[0], signs[signs.length - 1]];
      if (periodic && !first.inf && s0 && s1 && s0 !== s1 && (await inFD(first.at!)) && (await differentiableAt(first.at!))) {
        inflections.unshift({ at: first.at!, value: await this.valueOf(fn, first.at!), approx: data.approx.has(key(first.at!)) });
      }
    }
    steps.push(note(`${name} is convex where ∂²${name} ≥ 0, concave where ∂²${name} ≤ 0`, `∂${name} is increasing where ∂²${name} ≥ 0, decreasing where ∂²${name} ≤ 0; an inflection point where ∂²${name} changes sign, ${name} being differentiable there`));
    return { d2: d2.value, x, pieces, inflections, witness, undefinedInside, proof: note(`Convexity of ${name}`, `sign of ∂²${name}`, steps) };
  }

  /** The lines of `about f, all` for the convexity. */
  protected async convexityLines(name: string, c: Convexity, b: Built | null): Promise<string[]> {
    const prefix = b?.period ? `on one period ${show(b.st.S)}, ` : '';
    const why = `   [∂²${name}(${c.x}) = ${show(c.d2)}]`;
    if (c.pieces.length && c.pieces.every((p) => p.s === 0)) return [`Convexity: ${name} is affine: both convex and concave${why}`];
    const words = c.pieces.map((p) => `${p.s > 0 ? 'convex' : 'concave'} on ${show(this.normalized(p.set))}`);
    const value = (p: Convexity['inflections'][number]) => `${p.approx ? '≈ ' : ''}${show(p.value)}`;
    const points: string[] = [];
    for (const p of c.inflections) {
      points.push(b?.period ? `(${c.x}, ${value(p)}) for ${await this.familyText(b, p.at, p.approx)}` : `(${p.approx ? '≈ ' : ''}${show(p.at)}, ${value(p)})`);
    }
    const inflection = points.length
      ? `Inflection point${points.length > 1 || b?.period ? 's' : ''}: ${points.join(', ')}.`
      : 'No inflection point.';
    return [`Convexity: ${prefix}${words.join(', ')}${why}`, inflection];
  }

  /** f is convex [on I], f is concave [on I]: ∂²f ≥ 0 (≤ 0) on the interval I. */
  private async convexQuestion(prop: Extract<Term, { t: 'op' }>): Promise<Answer> {
    const [f, I, kind] = prop.args;
    const want = (kind as { p: bigint }).p > 0n ? 1 : -1;
    const fn = this.asFunction(f)!;
    const n = f.t === 'sym' ? f.name : 'f';
    const start = partsOf(fn).start;
    const S = I.t === 'op' && I.op === 'keep' ? start : this.resolveOperators(I);
    const comps = this.componentsOf(S);
    if (!comps || comps.length !== 1) throw new S4MError(`${show(prop)}: convexity is a property on an interval, and ${show(S)} is not one; ask on each of its intervals`);
    const D = (f.t === 'sym' ? this.kb.symbols.get(f.name)?.domain : null) ?? start;
    if (!(await this.rangesWithin(S, D))) throw new S4MError(`${show(prop)}: ${n} is not defined on all of ${show(S)} (D_${n} = ${show(D)})`);
    const c = await this.convexity(n, fn, S, D, show(prop));
    const word = want > 0 ? 'convex' : 'concave';
    const bad = c.pieces.find((p) => p.s === -want);
    if (bad) {
      const t = c.witness && c.witness.s === -want ? c.witness.t : null;
      const at = t ? `: ∂²${n}(${show(t)}) ${want > 0 ? '<' : '>'} 0` : '';
      return { value: 'False', proof: note(`${n} is not ${word} on ${show(S)}${at}`, `${n} is ${want > 0 ? 'strictly concave' : 'strictly convex'} on ${show(this.normalized(bad.set))}`, [c.proof]) };
    }
    if (c.undefinedInside.length) return { value: 'Unknown', proof: note(`${show(prop)}: not decided`, `∂²${n} is not defined at ${c.undefinedInside.map(show).join(', ')}`, [c.proof]) };
    return { value: 'True', proof: note(`${n} is ${word} on ${show(S)}`, `∂²${n} ${want > 0 ? '≥' : '≤'} 0 on ${show(S)}: ∂${n} is ${want > 0 ? 'increasing' : 'decreasing'} there`, [c.proof]) };
  }

  // ---------------------------------------------------------------- tables of signs

  /**
   * signs(f), signs(expr) [on I]: the table of signs, one row per factor (as
   * written, else as Giac factors it), then the row of the whole expression:
   * each factor's zeros (solve, else nsolve on a bounded set), its sign on each
   * interval between the points (a value test: no zero inside, continuous), and
   * the sign of the product or quotient by the rule of signs.
   */
  protected async signTable(arg: Term, on: Term, shown: string): Promise<SignTable> {
    return (await this.signData(arg, on, shown)).table;
  }

  /** The table of signs, with what it is made of: its points, the sign of the whole on each interval, and the approximate points. */
  protected async signData(arg: Term, on: Term, shown: string): Promise<{ table: SignTable; cols: Point[]; signs: (number | null)[]; marks: string[]; approx: Set<string>; steps: Proof[]; x: string }> {
    let x: string, body: Term, S: Term, label: string, name: string;
    let named = '';
    const fn = this.asFunction(arg);
    if (fn) {
      const st = await this.studied(arg, on, shown);
      x = st.x; body = partsOf(st.fn).body; S = st.S; name = st.name; label = `${name}(${x})`;
      // A restriction or an extension keeps its own name, said once: "g = f|_I, the restriction of f to I".
      if (st.heading.startsWith('Variations of ') && name !== show(arg)) named = st.heading.slice('Variations of '.length);
      if (body.t === 'op' && body.op === 'pieces') throw new S4MError(`${shown}: a rule by pieces has no factors; its sign is in "variations ${show(arg)}"`);
    } else {
      const e = this.expandDefinitions(arg);
      const objects = [...symbolsOf(e)].filter((s) => this.kb.symbols.get(s)?.kind === 'generic' || !this.kb.symbols.has(s));
      if (objects.length !== 1) throw new S4MError(`${shown}: the expression must have one variable${objects.length ? ` (it has ${objects.join(', ')})` : ''}`);
      // x(x - 1): brackets after the variable multiply.
      // exp(x)(x - 2), (x + 1)(x - 2) as well; and x(x - 1)^2 is x·(x - 1)^2, as on paper.
      const times = (t: Term) => t.t === 'op' && t.op === 'apply' && t.args.length === 2
        && ((t.args[0].t === 'sym' && t.args[0].name === x) || t.args[0].t === 'op');
      const products = (t: Term): Term => t.t !== 'op' ? t
        : times(t) ? op('mul', products(t.args[0]), products(t.args[1]))
        : t.op === 'pow' && times(t.args[0]) ? op('mul', products((t.args[0] as { args: Term[] }).args[0]), op('pow', products((t.args[0] as { args: Term[] }).args[1]), t.args[1]))
        : { ...t, args: t.args.map(products) };
      const flat = (t: Term): Term => t.t !== 'op' ? t
        : t.op === 'mul' ? (() => {
          const all: Term[] = [];
          const gather = (u: Term): void => { if (u.t === 'op' && u.op === 'mul') u.args.forEach(gather); else all.push(flat(u)); };
          gather(t);
          return all.reduce((p, q) => op('mul', p, q));
        })()
        : { ...t, args: t.args.map(flat) };
      x = objects[0];
      const written = flat(products(e));
      body = toVar(written, x);
      S = on.t === 'op' && on.op === 'keep' ? R : this.resolveOperators(on);
      name = show(written);
      label = name.length <= 32 ? name : 'product';
    }
    const steps: Proof[] = [];
    // The factors: as written when it is a product or a quotient, else as Giac factors it.
    let e = toSym(body, x);
    const isProduct = (t: Term) => t.t === 'op' && ['mul', 'jmul', 'div', 'neg', 'pow'].includes(t.op);
    if (!isProduct(e)) {
      const factored = await factoredExpression(e);
      if (factored && isProduct(factored) && key(factored) !== key(e)) {
        steps.push(note(`${show(e)} = ${show(factored)}`, 'Factorization (Giac)'));
        e = factored;
      }
    }
    const factors: { u: Term; den: boolean; zeros: Term[] }[] = [];
    let constant: Term = ONE;
    const walk = (t: Term, den: boolean): void => {
      if (!symbolsOf(t).has(x)) { constant = fold(den ? op('div', constant, t) : op('mul', constant, t)); return; }
      if (t.t === 'op') {
        if (t.op === 'mul' || t.op === 'jmul') { t.args.forEach((a) => walk(a, den)); return; }
        if (t.op === 'div') { walk(t.args[0], den); walk(t.args[1], !den); return; }
        if (t.op === 'neg') { constant = fold(op('neg', constant)); walk(t.args[0], den); return; }
        if (t.op === 'pow' && t.args[1].t === 'num' && t.args[1].q === 1n && t.args[1].p < 0n) { walk(op('pow', t.args[0], { t: 'num', p: -t.args[1].p, q: 1n }), !den); return; }
      }
      factors.push({ u: t, den, zeros: [] });
    };
    walk(e, false);
    const D = (await this.analyseRule(x, body, S, null, R)).domain ?? S;
    const compS = this.componentsOf(S);
    const compD = this.componentsOf(D);
    if (!compS || !compD) throw new S4MError(`${shown}: ${show(S)} is not a union of finitely many intervals`);
    // The zeros of each factor.
    const points: Term[] = [];
    const addPoint = async (t: Term | null) => {
      if (!t || isInf(t)) return;
      for (const p of points) if ((await this.order(p, t)) === 0) return;
      points.push(t);
    };
    for (const r of [...compS, ...compD]) { await addPoint(r.lo.value); await addPoint(r.hi.value); }
    const bounded = compS.length > 0 && compS[0].lo.value !== null && compS[compS.length - 1].hi.value !== null;
    const approx = new Set<string>();
    for (const f of factors) {
      const found = await this.factorZeros(f.u, x, S, bounded, shown, steps);
      for (const z of found.zeros) {
        await addPoint(z);
        f.zeros.push(z);
        if (found.approx) approx.add(key(z));
      }
    }
    const isZeroOf = async (f: { zeros: Term[] }, t: Term) => { for (const z of f.zeros) if ((await this.order(z, t)) === 0) return true; return false; };
    const kept: Term[] = [];
    for (const p of points) if (await this.inClosure(compS, p)) kept.push(p);
    const sorted = await this.sortedPoints(kept, shown);
    const cols: Point[] = [
      ...(compS[0].lo.value === null ? [{ at: null, inf: -1 as const }] : []),
      ...sorted.map((p) => ({ at: p, inf: 0 as const })),
      ...(compS[compS.length - 1].hi.value === null ? [{ at: null, inf: 1 as const }] : []),
    ];
    const zones: SignTable['zones'] = [];
    for (let i = 0; i + 1 < cols.length; i++) {
      const m = between(cols[i], cols[i + 1]);
      zones.push(!(await this.inComponents(compS, m)) ? 'outside' : (await this.inComponents(compD, m)) ? 'defined' : 'undefined');
    }
    const valueAt = async (u: Term, t: Term): Promise<Term | null> => {
      try {
        const v = fold(replaceX(u, x, t));
        await this.checkDomains(v);
        return await this.simplifiedNumber(v);
      } catch { return null; }
    };
    const signText = (s: number) => (s > 0 ? '+' : '−');
    const rows: SignRow[] = [];
    const spanSigns: number[][] = zones.map(() => []);
    const rowOf = async (f: { u: Term; zeros: Term[] }, labelU: string): Promise<SignRow> => {
      const u = f.u;
      const at: string[] = [];
      for (const c of cols) {
        if (c.inf) { at.push(''); continue; }
        if (await isZeroOf(f, c.at!)) { at.push('0'); continue; }
        const v = await valueAt(u, c.at!);
        at.push(v === null ? '‖' : (await this.order(v, ZERO)) === 0 ? '0' : '');
      }
      const signs: string[] = [];
      for (let i = 0; i < zones.length; i++) {
        if (zones[i] !== 'defined') { signs.push(''); continue; }
        const t = between(cols[i], cols[i + 1]);
        const v = await valueAt(u, t);
        const s = v ? await this.order(v, ZERO) : null;
        if (!s) throw new S4MError(`${shown}: the sign of ${show(u)} at ${show(t)} could not be decided`);
        spanSigns[i].push(s);
        signs.push(signText(s));
      }
      return { label: labelU, at, on: signs };
    };
    // One factor alone is the expression itself: its row only.
    if (factors.length > 1 || !(constant.t === 'num' && constant.p === constant.q)) {
      if (!(constant.t === 'num' && constant.p === constant.q)) rows.push(await rowOf({ u: constant, zeros: [] }, show(constant)));
      for (const f of factors) rows.push(await rowOf(f, f.den ? `${show(f.u)} (denominator)` : show(f.u)));
    } else {
      for (const f of factors) await rowOf(f, show(f.u));
    }
    // The whole expression: the rule of signs on each interval; 0 where a factor of the numerator vanishes, ‖ where it is not defined.
    const whole: SignRow = { label, at: [], on: [] };
    const exprSigns: (number | null)[] = [];
    for (let i = 0; i < cols.length; i++) {
      const c = cols[i];
      if (c.inf) { whole.at.push(''); continue; }
      const inD = await this.inComponents(compD, c.at!);
      if (!inD) { whole.at.push((await this.inComponents(compS, c.at!)) || (i > 0 && i < cols.length - 1) ? '‖' : ''); continue; }
      let mark = '';
      for (const f of factors) {
        if (!(await isZeroOf(f, c.at!))) continue;
        if (f.den) { mark = '‖'; break; }
        mark = '0';
      }
      if (!mark) {
        const v = await valueAt(toSym(body, x), c.at!);
        mark = v === null ? '‖' : (await this.order(v, ZERO)) === 0 ? '0' : '';
      }
      whole.at.push(mark);
    }
    for (let i = 0; i < zones.length; i++) {
      if (zones[i] !== 'defined') { whole.on.push(''); exprSigns.push(null); continue; }
      const s = spanSigns[i].reduce((p, q) => p * q, 1);
      whole.on.push(signText(s));
      exprSigns.push(s);
    }
    rows.push(whole);
    steps.push(note(`The sign of each factor on each interval`, 'each factor is continuous there and does not vanish: one value tells its sign (intermediate value theorem); the sign of a product or a quotient by the rule of signs'));
    // As a sentence: unions of intervals of one sign.
    const point = (c: Point) => (c.inf ? (c.inf > 0 ? PLUS_INF : MINUS_INF) : c.at!);
    const pieces: { s: number; set: Term }[] = [];
    for (let i = 0; i < zones.length; i++) {
      const s = exprSigns[i];
      if (!s) continue;
      let j = i;
      while (j + 1 < zones.length && exprSigns[j + 1] === s && whole.at[j + 1] === '') j++;
      // An end of the set where the expression is defined and not 0 belongs to the interval.
      const closedAt = async (k: number) => !cols[k].inf && whole.at[k] === '' && (await this.inComponents(compS, cols[k].at!)) && (await this.inComponents(compD, cols[k].at!));
      const lo = await closedAt(i), hi = await closedAt(j + 1);
      pieces.push({ s, set: cols[i].inf < 0 && cols[j + 1].inf > 0 ? R : op(lo ? (hi ? 'icc' : 'ico') : hi ? 'ioc' : 'ioo', point(cols[i]), point(cols[j + 1])) });
      i = j;
    }
    const join = (s: number) => pieces.filter((p) => p.s === s).map((p) => show(this.normalized(p.set))).join(' ∪ ');
    const shownPoint = (c: Point) => (approx.has(key(c.at!)) ? `≈ ${show(c.at!)}` : show(c.at!));
    const zerosAt = cols.filter((c, i) => whole.at[i] === '0').map(shownPoint);
    const undefinedAt = cols.filter((c, i) => whole.at[i] === '‖').map(shownPoint);
    const listed = (xs: string[]) => (xs.length === 1 && xs[0].startsWith('≈') ? `${x} ${xs[0]}` : `${x} = ${xs.join(', ')}`);
    const parts: string[] = [];
    if (join(1)) parts.push(`${label} > 0 on ${join(1)}`);
    if (join(-1)) parts.push(`${label} < 0 on ${join(-1)}`);
    if (zerosAt.length) parts.push(`${label} = 0 at ${listed(zerosAt)}`);
    if (undefinedAt.length) parts.push(`not defined at ${listed(undefinedAt)}`);
    const table: SignTable = {
      heading: named ? `Signs of ${named}` : `Signs of ${label}, for ${x} ∈ ${show(S)}`,
      x,
      points: cols.map((c) => (c.inf ? (c.inf > 0 ? '+∞' : '-∞') : shownPoint(c))),
      zones, rows,
      sentence: parts.length ? `Sign: ${parts.join('; ')}.` : '',
      justification: renderProof(note(`Table of signs of ${name}`, 'zeros and signs of each factor', steps)),
    };
    return { table, cols, signs: exprSigns, marks: whole.at, approx, steps, x };
  }

  /** The zeros of a factor on S: solve, else nsolve on a bounded S. */
  private async factorZeros(u: Term, x: string, S: Term, bounded: boolean, shown: string, steps: Proof[]): Promise<{ zeros: Term[]; approx: boolean }> {
    const saved = this.kb.clone();
    let fresh = `${x}_`;
    while (this.kb.symbols.has(fresh)) fresh += '_';
    const prop = op('eq', replaceX(u, x, { t: 'sym', name: fresh }), ZERO);
    try {
      this.declare(fresh, 'generic', null, null);
      await this.hypothesis(op('in', { t: 'sym', name: fresh }, S));
      let found;
      let approx = false;
      try {
        found = await this.solutions(prop, fresh);
      } catch {
        if (!bounded) throw new S4MError(`${shown}: the zeros of ${show(u)} could not be found exactly, and nsolve needs a bounded interval: "signs(…, on [a, b])"`);
        found = await this.solutions(prop, fresh, false, 10);
        approx = true;
      }
      const set = found.set;
      steps.push(note(`${show(u)} = 0: ${x} ∈ ${show(set).split(fresh).join(x)}`, 'Zeros of a factor', [renamed(found.proof, fresh, x)]));
      if (set.t === 'op' && set.op === 'finite') return { zeros: set.args, approx };
      throw new S4MError(`${shown}: ${show(u)} vanishes at infinitely many points (${show(set).split(fresh).join(x)}); give a bounded interval: "signs(…, on [a, b])"`);
    } finally {
      this.kb.restore(saved);
    }
  }

  // ---------------------------------------------------------------- zeros and sign of f

  /** The sign of f at a point of the table, seen from one side (its value, else its limit). */
  private async signAt(c: Col, side: -1 | 1): Promise<number | null> {
    const cont = side > 0 ? c.contR : c.contL;
    if (c.value && cont) return this.order(c.value, ZERO);
    const v = side > 0 ? c.right : c.left;
    if (!v) return null;
    if (v.kind === 'inf') return v.sign;
    if (v.kind === 'finite') return this.order(v.v, ZERO);
    return null;
  }

  /**
   * Where f changes sign inside an interval of the table (f monotone and
   * continuous there, with values of opposite signs at the ends): exactly one
   * zero (intermediate value theorem, strict monotonicity), found by solve, or
   * certified by nsolve (an unbounded interval is first cut where f has the
   * sign of its limit). It becomes a point of the table, 0 on the arrow.
   */
  private async insertZeros(st: Studied, cols: Col[], spans: Sp[], steps: Proof[]): Promise<void> {
    const ruleNear = await this.ruleNearOf(st.fn, st.x);
    for (let i = spans.length - 1; i >= 0; i--) {
      const s = spans[i];
      if (s.kind !== 'defined' || s.sign === 0) continue;
      const [a, b] = [cols[i], cols[i + 1]];
      const [sa, sb] = [await this.signAt(a, 1), await this.signAt(b, -1)];
      if (!sa || !sb || sa === sb) continue;
      const rule = await ruleNear(between(a, b));
      const zero = await this.zeroIn(st, rule, a, b, sa, steps);
      if (!zero) continue;
      if (!zero.approx) zero.at = await this.shorterNumber(zero.at);
      const col: Col = { ...blank({ at: zero.at, inf: 0 }), inS: true, inD: true, value: ZERO, left: { kind: 'finite', v: ZERO, approach: 0 }, right: { kind: 'finite', v: ZERO, approach: 0 }, approx: zero.approx, zero: true };
      cols.splice(i + 1, 0, col);
      spans.splice(i + 1, 0, { ...s });
    }
  }

  /** The zero of f strictly between a and b (f of sign sa after a, of the other sign before b). */
  private async zeroIn(st: Studied, rule: Term, a: Point, b: Point, sa: number, steps: Proof[]): Promise<{ at: Term; approx: boolean } | null> {
    const x = st.x;
    const e = toSym(rule, x);
    const f = (t: Term) => this.simplifiedNumber(fold(replaceX(e, x, t)));
    // An unbounded end: moved to a number where f already has the sign of its limit there.
    let [lo, hi] = [a, b];
    for (const [end, other, s] of [[a, b, sa], [b, a, -sa]] as const) {
      if (!end.inf) continue;
      const from = other.inf ? ZERO : other.at!;
      let found: Term | null = null;
      for (let k = 1n; k <= 1n << 20n; k *= 2n) {
        const t = fold(op('add', from, { t: 'num', p: BigInt(end.inf) * k, q: 1n }));
        if ((await this.order(await f(t), ZERO)) === s) { found = t; break; }
      }
      if (!found) return null;
      if (end === a) lo = { at: found, inf: 0 }; else hi = { at: found, inf: 0 };
    }
    const saved = this.kb.clone();
    let fresh = `${x}_`;
    while (this.kb.symbols.has(fresh)) fresh += '_';
    const interval = op('ioo', a.inf ? MINUS_INF : a.at!, b.inf ? PLUS_INF : b.at!);
    const where = a.inf && b.inf ? R : this.normalized(interval);
    const name = st.name;
    const label = (how: string) => `${name} is continuous and strictly monotone there, with values of opposite signs at the ends: exactly one zero (intermediate value theorem), ${how}`;
    try {
      this.declare(fresh, 'generic', null, null);
      const prop = op('eq', replaceX(e, x, { t: 'sym', name: fresh }), ZERO);
      await this.hypothesis(op('in', { t: 'sym', name: fresh }, interval));
      try {
        const r = await this.solutions(prop, fresh);
        if (r.set.t === 'op' && r.set.op === 'finite' && r.set.args.length === 1) {
          steps.push(note(`${name}(${x}) = 0 on ${show(where)}: ${x} = ${show(r.set.args[0])}`, label('by solve'), [renamed(r.proof, fresh, x)]));
          return { at: r.set.args[0], approx: false };
        }
      } catch { /* not solved exactly */ }
      // Certified: on a bounded interval holding the zero.
      this.kb.restore(saved);
      this.declare(fresh, 'generic', null, null);
      await this.hypothesis(op('in', { t: 'sym', name: fresh }, op('ioo', lo.at!, hi.at!)));
      const r = await this.solutions(prop, fresh, false, 10);
      if (r.set.t === 'op' && r.set.op === 'finite' && r.set.args.length === 1) {
        steps.push(note(`${name}(${x}) = 0 on ${show(where)}: ${x} ≈ ${show(r.set.args[0])}`, label('certified by nsolve'), [renamed(r.proof, fresh, x)]));
        return { at: r.set.args[0], approx: true };
      }
      return null;
    } catch {
      return null;
    } finally {
      this.kb.restore(saved);
    }
  }

  /** The sign of f on the intervals of the table, as a sentence: f > 0 on …, f < 0 on …, f = 0 at …. */
  private async signsOf(st: Studied, cols: Col[], spans: Sp[]): Promise<{ text: string | null; signs: (number | null)[] }> {
    const signs: (number | null)[] = [];
    const ruleNear = await this.ruleNearOf(st.fn, st.x);
    for (let i = 0; i < spans.length; i++) {
      if (spans[i].kind !== 'defined') { signs.push(null); continue; }
      const t = between(cols[i], cols[i + 1]);
      const v = await this.simplifiedNumber(fold(replaceX(toSym(await ruleNear(t), st.x), st.x, t))).catch(() => null);
      signs.push(v ? await this.order(v, ZERO) : null);
    }
    if (signs.some((s, k) => s === null && spans[k].kind === 'defined')) return { text: null, signs };
    // Unions of consecutive intervals of one sign, with the points between them where f has that sign too.
    const pieces: { sign: number; set: Term }[] = [];
    const point = (c: Col) => (c.inf ? null : c.shownAt ?? c.at!);
    const signOfValue = async (c: Col) => (c.value && c.inD ? this.order(c.value, ZERO) : null);
    let i = 0;
    while (i < spans.length) {
      const s = signs[i];
      if (s === null || s === 0) { i++; continue; }
      let j = i;
      while (j + 1 < spans.length && signs[j + 1] === s && cols[j + 1].contL && cols[j + 1].contR && (await signOfValue(cols[j + 1])) === s) j++;
      const [a, b] = [cols[i], cols[j + 1]];
      const closedA = !a.inf && a.contR && (await signOfValue(a)) === s;
      const closedB = !b.inf && b.contL && (await signOfValue(b)) === s;
      pieces.push({ sign: s, set: a.inf && b.inf ? R : op(`i${closedA ? 'c' : 'o'}${closedB ? 'c' : 'o'}`, point(a) ?? MINUS_INF, point(b) ?? PLUS_INF) });
      i = j + 1;
    }
    const shown = (t: Term) => show(this.normalized(t));
    const join = (s: number) => pieces.filter((p) => p.sign === s).map((p) => shown(p.set)).join(' ∪ ');
    const zeros: string[] = [];
    for (const c of cols) if (!c.inf && c.inD && c.value && (await this.order(c.value, ZERO)) === 0) zeros.push(`${c.approx ? '≈ ' : ''}${show(c.shownAt ?? c.at!)}`);
    const flat = spans.map((s, k) => (s.kind === 'defined' && signs[k] === 0 ? spanText(cols[k], cols[k + 1]) : null)).filter((t): t is string => !!t);
    const parts: string[] = [];
    if (join(1)) parts.push(`${st.name} > 0 on ${join(1)}`);
    if (join(-1)) parts.push(`${st.name} < 0 on ${join(-1)}`);
    if (zeros.length) parts.push(`${st.name} = 0 at ${st.x} = ${zeros.join(', ')}`);
    if (flat.length) parts.push(`${st.name} = 0 on ${flat.join(', ')}`);
    return { text: parts.length ? `Sign: ${parts.join('; ')}.` : null, signs };
  }

  // ---------------------------------------------------------------- asymptotes

  /**
   * The asymptotes of the function studied, and its parabolic branches:
   * vertical where a limit of the table is infinite; at ±∞, horizontal for a
   * finite limit, else a = lim f(x)/x and b = lim (f(x) - a·x) give an oblique
   * asymptote (a, b finite, a ≠ 0) or a parabolic branch, with the position of
   * the curve when the limits say from which side it comes.
   */
  private async asymptotesOf(b: Built): Promise<Asymptote[]> {
    const { st, cols } = b;
    const n = st.name;
    const out: Asymptote[] = [];
    const ruleNear = await this.ruleNearOf(st.fn, st.x);
    // Vertical: a point of the table with an infinite limit on a side.
    for (const c of cols) {
      if (c.inf) continue;
      const sides = ([[c.left, '⁻'], [c.right, '⁺']] as const).filter(([v]) => v?.kind === 'inf');
      if (!sides.length) continue;
      const where = b.period ? `${st.x} ∈ ${show(await this.family(c.at!, b.period))}` : `${st.x} = ${show(c.at!)}`;
      if (b.period && out.some((a) => a.text.includes(where))) continue;
      const why = sides.map(([v, s]) => `${n} → ${(v as { sign: number }).sign > 0 ? '+∞' : '-∞'} at ${show(c.at!)}${s}`).join(', ');
      out.push({ text: `Vertical asymptote ${where} (${why})`, proof: note(`Vertical asymptote ${where}`, `an infinite limit: ${why}`), vertical: floatOf(c.at!), verticalLabel: where });
    }
    // At ±∞.
    for (const c of [cols[0], cols[cols.length - 1]]) {
      if (!c.inf) continue;
      const side = c.inf;
      const at = side > 0 ? '+∞' : '-∞';
      const v = side > 0 ? c.left : c.right;
      if (!v) continue;
      if (v.kind === 'finite' && !v.approach) {
        const g = await this.farRule(ruleNear, side, st.x);
        const X0: Term = { t: 'sym', name: st.x };
        const point0 = side > 0 ? PLUS_INF : MINUS_INF;
        const lim0 = async (h: Term) => {
          try { return await this.limitOn(h, st.x, b.D, point0, ZERO, op('lim', h, X0, point0, ZERO), () => h); } catch { return { value: { kind: 'none', why: '' } as Value, proof: note('', '') }; }
        };
        const ap = await this.sideOfLimit(op('sub', g, v.v), st.x, b.D, side, lim0);
        if (ap) (v as { approach: -1 | 0 | 1 }).approach = ap;
      }
      if (v.kind === 'finite') {
        const position = v.approach === 1 ? ', the curve above it' : v.approach === -1 ? ', the curve below it' : '';
        const text = `Horizontal asymptote y = ${show(v.v)} at ${at}${position}`;
        out.push({ text, proof: note(text, `lim ${n} = ${show(v.v)} at ${at}${v.approach ? ` (from ${v.approach > 0 ? 'above' : 'below'})` : ''}`), line: { a: 0, b: floatOf(v.v), side, label: `y = ${show(v.v)}`, below: v.approach === 1 } });
        continue;
      }
      if (v.kind !== 'inf') continue;
      // a = lim f(x)/x, then b = lim (f(x) - a·x).
      const X: Term = { t: 'sym', name: st.x };
      const far = await this.farRule(ruleNear, side, st.x);
      const point = side > 0 ? PLUS_INF : MINUS_INF;
      const limit = async (g: Term): Promise<{ value: Value; proof: Proof }> => {
        const shown = op('lim', g, X, point, ZERO);
        try {
          return await this.limitOn(g, st.x, b.D, point, ZERO, shown, () => g);
        } catch (e) {
          if (!(e instanceof S4MError)) throw e;
          return { value: { kind: 'none', why: e.message }, proof: note(`${show(shown)}: not computed`, e.message) };
        }
      };
      const ra = await limit(op('div', far, X));
      const steps = [ra.proof];
      const fx = `${n}(${st.x})`;
      if (ra.value.kind === 'inf') {
        const text = `Parabolic branch of direction (Oy) at ${at} (${fx}/${st.x} → ${ra.value.sign > 0 ? '+∞' : '-∞'})`;
        out.push({ text, proof: note(text, `${fx} → ±∞ and ${fx}/${st.x} → ±∞`, steps) });
        continue;
      }
      if (ra.value.kind !== 'finite') {
        out.push({ text: `No asymptote found at ${at}: ${fx}/${st.x} has no limit`, proof: note(`No asymptote at ${at}`, `${fx}/${st.x} has no limit`, steps) });
        continue;
      }
      const a = ra.value.v;
      if ((await this.order(a, ZERO)) === 0) {
        const text = `Parabolic branch of direction (Ox) at ${at} (${fx}/${st.x} → 0)`;
        out.push({ text, proof: note(text, `${fx} → ±∞ and ${fx}/${st.x} → 0`, steps) });
        continue;
      }
      const aX = linear(a, X, null);
      const rb = await limit(op('sub', far, aX));
      steps.push(rb.proof);
      const ax = show(aX);
      if (rb.value.kind === 'inf') {
        const text = `Parabolic branch of direction y = ${ax} at ${at} (${fx}/${st.x} → ${show(a)}, ${fx} - ${ax} → ${rb.value.sign > 0 ? '+∞' : '-∞'})`;
        out.push({ text, proof: note(text, `${fx}/${st.x} → ${show(a)} but ${fx} - ${ax} has an infinite limit`, steps) });
        continue;
      }
      if (rb.value.kind !== 'finite') {
        out.push({ text: `No asymptote found at ${at}: ${fx}/${st.x} → ${show(a)}, but ${fx} - ${ax} has no limit`, proof: note(`No asymptote at ${at}`, `${fx} - ${ax} has no limit`, steps) });
        continue;
      }
      const bv = rb.value.v;
      const line = `y = ${show(linear(a, X, (await this.order(bv, ZERO)) === 0 ? null : bv))}`;
      const approach = rb.value.approach || await this.sideOfLimit(op('sub', far, linear(a, X, bv)), st.x, b.D, side, limit);
      const position = approach === 1 ? ', the curve above it' : approach === -1 ? ', the curve below it' : '';
      const text = `Oblique asymptote ${line} at ${at}${position}`;
      out.push({ text, proof: note(text, `${fx}/${st.x} → ${show(a)} and ${fx} - ${ax} → ${show(bv)}${rb.value.approach ? ` (from ${rb.value.approach > 0 ? 'above' : 'below'})` : approach ? ` (from ${approach > 0 ? 'above' : 'below'}, by the sign of x^k·(${fx} - (${line.slice(4)})))` : ''}`, steps), line: { a: floatOf(a), b: floatOf(bv), side, label: line, below: approach === 1 } });
    }
    return out;
  }

  /**
   * The sign of d(x) near ±∞ when d → 0: from lim x^k·d(x), k = 1, 2, 3, the
   * first that is not 0 (its sign, with that of x^k). 1: above, -1: below, 0: not found.
   */
  private async sideOfLimit(d: Term, x: string, D: Term, side: 1 | -1, limit: (g: Term) => Promise<{ value: Value; proof: Proof }>): Promise<-1 | 0 | 1> {
    void D;
    const X: Term = { t: 'sym', name: x };
    for (const k of [1n, 2n, 3n]) {
      const r = await limit(op('mul', op('pow', X, { t: 'num', p: k, q: 1n }), d));
      const v = r.value;
      const xSign = side > 0 || k % 2n === 0n ? 1 : -1;
      if (v.kind === 'inf') return (v.sign * xSign) as -1 | 1;
      if (v.kind !== 'finite') return 0;
      const s = await this.order(v.v, ZERO);
      if (s === null) return 0;
      if (s !== 0) return (s * xSign) as -1 | 1;
    }
    return 0;
  }

  /** The rule that holds far towards ±∞ (the piece reaching it), with x as an object. */
  private async farRule(ruleNear: (t: Term) => Promise<Term>, side: 1 | -1, x: string): Promise<Term> {
    for (const k of [10n ** 6n, 10n ** 12n]) {
      try { return toSym(await ruleNear({ t: 'num', p: BigInt(side) * k, q: 1n }), x); } catch { /* next */ }
    }
    return toSym(await ruleNear({ t: 'num', p: BigInt(side), q: 1n }), x);
  }

  // ---------------------------------------------------------------- decimals

  /**
   * The same table with its numbers as decimals (n significant digits):
   * points, values, limits, image. Rationals stay as they are (-10, 1/2).
   */
  private async decimalBuilt(b: Built, digits: number): Promise<Built> {
    const cache = new Map<string, Term>();
    const dec = async (t: Term): Promise<Term> => {
      // A rational stays as it is (-10, 1/2); a decimal (from nsolve) is rounded again to n digits.
      if (t.t === 'num' && !('decimals' in t) && t.q <= 1000n) return t;
      const k = key(t);
      if (!cache.has(k)) cache.set(k, await approximateNumber(t, digits).catch(() => t));
      return cache.get(k)!;
    };
    const decValue = async (v: Value | null): Promise<Value | null> => (v && v.kind === 'finite' ? { ...v, v: await dec(v.v) } : v);
    const cols: Col[] = [];
    for (const c of b.cols) {
      cols.push({ ...c, shownAt: c.at ? await dec(c.at) : undefined, value: c.value ? await dec(c.value) : c.value, left: await decValue(c.left), right: await decValue(c.right), approx: false });
    }
    const bound = async (x: Bound): Promise<Bound> => {
      // The place in the sentences, x = c, written again with the decimal c (x.at stays exact, for the families).
      const shown = x.at ? await dec(x.at) : null;
      const where = shown && x.where.length === 1 && / [=≈] /.test(x.where[0]) ? [`${b.st.x} = ${show(shown)}`] : x.where;
      return { ...x, v: x.v ? await dec(x.v) : x.v, approx: false, where };
    };
    const ends: { lo: Bound; hi: Bound }[] = [];
    for (const e of b.ends) ends.push({ lo: await bound(e.lo), hi: await bound(e.hi) });
    const image = b.image ? await approximateSet(b.image, digits).catch(() => b.image) : null;
    const { text: signs } = await this.signsOf(b.st, cols, b.spans);
    return { ...b, cols, ends, image, decimals: digits, signs };
  }

  // ---------------------------------------------------------------- graph

  /**
   * The graph of the function studied, from its table: the window (the set
   * studied, or around the points of the table; two periods for a periodic f),
   * and what is exact: where the curve is cut (f not defined, or a jump), the
   * asymptotes, the extrema and the ends. The curve itself is sampled where it
   * is drawn (the notebook samples it again when the window changes).
   */
  protected async graphOf(b: Built, given?: Convexity['inflections']): Promise<GraphData> {
    const { st, cols } = b;
    const body = partsOf(st.fn).body;
    // The window from the points of the table, its zeros left out (they lie between them, or near).
    const finite = cols.filter((c) => !c.inf && !c.zero).map((c) => floatOf(c.at!)).filter(Number.isFinite);
    let xmin: number, xmax: number;
    const T = b.period ? floatOf(b.period) : NaN;
    const period = b.period && Number.isFinite(T) ? T : null;
    if (period) {
      [xmin, xmax] = [-period, period];
    } else {
      const lo = Math.min(...finite), hi = Math.max(...finite);
      const span = finite.length > 1 ? hi - lo : 0;
      const margin = Math.max(2, span * 0.5);
      const first = cols[0], last = cols[cols.length - 1];
      xmin = first.inf ? (finite.length ? lo - margin : -5) : floatOf(first.at!);
      xmax = last.inf ? (finite.length ? hi + margin : 5) : floatOf(last.at!);
      if (!(xmax > xmin)) { xmin -= 1; xmax += 1; }
    }
    const breaks: number[] = [];
    const asymptotes: number[] = [];
    const points: GraphPoint[] = [];
    const important: number[] = [];
    const limitOf = (v: Value | null) => (v && v.kind === 'finite' ? floatOf(v.v) : NaN);
    for (let i = 0; i < cols.length; i++) {
      const c = cols[i];
      if (c.inf) {
        const l = limitOf(c.inf > 0 ? c.left : c.right);
        if (Number.isFinite(l)) important.push(l);
        continue;
      }
      const x0 = floatOf(c.at!);
      const value = c.value ? floatOf(c.value) : NaN;
      const [l, r] = [limitOf(c.left), limitOf(c.right)];
      const localExtremum = c.value && i > 0 && i < cols.length - 1 && b.spans[i - 1].kind === 'defined' && b.spans[i].kind === 'defined'
        && b.spans[i - 1].sign !== 0 && b.spans[i].sign !== 0 && b.spans[i - 1].sign !== b.spans[i].sign && c.contL && c.contR;
      if (!c.inD || !c.contL || !c.contR) breaks.push(x0);
      if ([c.left, c.right].some((v) => v?.kind === 'inf')) asymptotes.push(x0);
      if (Number.isFinite(value)) {
        points.push({ x: x0, y: value, filled: true, ...(localExtremum ? { label: `(${show(c.at!)}, ${c.approx ? '≈ ' : ''}${show(c.value!)})` } : {}) });
        important.push(value);
      }
      for (const [lim, cont] of [[l, c.contL], [r, c.contR]] as const) {
        if (Number.isFinite(lim) && (!c.inD || !cont)) { points.push({ x: x0, y: lim, filled: false }); important.push(lim); }
      }
    }
    // The inflection points, drawn apart (a diamond).
    let inflections = given;
    if (!inflections) {
      try {
        inflections = (await this.convexity(st.name, st.fn, st.S, b.D, `graph ${st.name}`, !!b.period)).inflections;
      } catch { inflections = []; }
    }
    for (const p of inflections) {
      const [px, py] = [floatOf(p.at), floatOf(p.value)];
      if (Number.isFinite(px) && Number.isFinite(py)) points.push({ x: px, y: py, filled: true, inflection: true, label: `(${p.approx ? '≈ ' : ''}${show(p.at)}, ${p.approx ? '≈ ' : ''}${show(p.value)})` });
    }
    const samples = sampleCurves(body, st.x, xmin, xmax, periodicCopies(breaks, period, xmin, xmax)).flat().map((p) => p[1]);
    const [ymin, ymax] = yWindow(important, samples);
    const fmt = (v: number) => (Math.abs(v - Math.round(v)) < 1e-9 ? String(Math.round(v)) : v.toPrecision(3));
    const window = b.period ? `two periods, ${st.x} ∈ [-${show(b.period)}, ${show(b.period)}]` : `${st.x} ∈ [${fmt(xmin)}, ${fmt(xmax)}]`;
    // Asymptotes: the verticals labelled, the horizontal and oblique ones drawn from the last point of the table.
    const asym = await this.asymptotesOf(b).catch(() => [] as Asymptote[]);
    // An affine f is its own asymptote: not drawn twice.
    const itself = (l: { a: number; b: number }) => [-2, 0.5, 3].every((v) => Math.abs(evalAt(body, st.x, v) - (l.a * v + l.b)) < 1e-9 * (1 + Math.abs(l.b)));
    const lines = asym.filter((a) => a.line && !itself(a.line)).map((a) => ({ ...a.line!, from: a.line!.side > 0 ? (finite.length ? Math.max(...finite) : 0) : (finite.length ? Math.min(...finite) : 0) }));
    const verticalLabels = asym.filter((a) => a.vertical !== undefined && Number.isFinite(a.vertical)).map((a) => ({ x: a.vertical!, label: a.verticalLabel ?? '' }));
    return {
      lines, verticalLabels,
      heading: `Graph of ${st.definition}, for ${window}`,
      name: st.name, x: st.x, rule: body,
      xmin, xmax, ymin, ymax,
      breaks, asymptotes, points, period,
      piTicks: isTrigonometric(body),
    };
  }

  // ---------------------------------------------------------------- about f, all

  /**
   * The study of a function for `about f, all`: parity, where it is
   * differentiable, its variations, extrema and bounds (from the table on
   * Src_f, not shown). Nothing here is an error: what cannot be computed is said so.
   */
  protected async studyLines(name: string, imageMissing: boolean): Promise<string[]> {
    const f: Term = { t: 'sym', name };
    const lines: string[] = [];
    const fn = this.asFunction(f);
    if (!fn) return lines;
    const { x, body } = partsOf(fn);
    const D = this.kb.symbols.get(name)?.domain ?? partsOf(fn).start;
    // Parity.
    lines.push(await this.parityLine(name, x, body, D));
    // Derivative.
    try {
      const d = await this.deriveFunction(fn, f, 1);
      const Src = partsOf(d.f).start;
      const left = this.normalized(op('setminus', D, Src));
      const nowhere = Src.t === 'op' && Src.op === 'finite' && Src.args.length === 0;
      const not = left.t === 'op' && left.op === 'finite' && left.args.length ? `, not at ${left.args.map(show).join(', ')}` : '';
      lines.push(nowhere ? `Differentiable nowhere   [∂${name}]` : `Differentiable on ${show(Src)}${not}   [∂${name}]`);
    } catch (e) {
      lines.push(`Differentiable: not computed (${e instanceof Error ? e.message : String(e)})`);
    }
    // Variations, extrema, bounds.
    let b: Built;
    try {
      b = await this.build(f, op('keep'), `about ${name}`);
    } catch (e) {
      const why = (e instanceof Error ? e.message : String(e)).replace(/^about \S+: /, '').split('\n')[0];
      lines.push(`Variations: not computed (${why})`);
      return lines;
    }
    if (imageMissing && b.image) lines.push(`Im_${name} = ${show(b.image)}   [from the table of variations]`);
    // The table itself: as text in the console, drawn in the notebook (its justification folded).
    const t = this.written(b);
    t.heading = '';
    // The convexity: its lines after the sign, its inflection points on the graph.
    let convexLines: string[];
    let inflections: Convexity['inflections'] = [];
    try {
      const c = await this.convexity(name, fn, b.st.S, b.D ?? D, `about ${name}`, !!b.period);
      inflections = c.inflections;
      convexLines = await this.convexityLines(name, c, b);
    } catch (e) {
      const why = (e instanceof Error ? e.message : String(e)).replace(/^about \S+: /, '').split('\n')[0];
      convexLines = [`Convexity: not computed (${why})`];
    }
    t.graph = await this.graphOf(b, inflections);
    this.lastTable = t;
    lines.push(TABLE_MARK);
    const pieces: string[] = [];
    for (let i = 0; i < b.spans.length; i++) {
      const s = b.spans[i];
      if (s.kind !== 'defined') continue;
      // Intervals cut by a zero of f, or by a point where f is continuous (x³ at 0, where ∂f vanishes):
      // increasing on [a, c] and on [c, b], it is on [a, b].
      let j = i;
      const joins = (c: (typeof b.cols)[number]) => c.zero || (c.inD && c.inS && c.contL && c.contR);
      while (j + 1 < b.spans.length && b.spans[j + 1].kind === 'defined' && b.spans[j + 1].sign === s.sign && joins(b.cols[j + 1])) j++;
      const word = s.sign > 0 ? 'increasing' : s.sign < 0 ? 'decreasing' : 'constant';
      pieces.push(`${s.sign !== 0 && b.notes.length ? 'strictly ' : ''}${word} on ${show(this.spanSet(b.cols[i], b.cols[j + 1]))}`);
      i = j;
    }
    const period = b.period ? `${name} is ${show(b.period)}-periodic; on one period, ` : '';
    lines.push(`Variations: ${period}${pieces.join(', ')}`);
    if (b.signs) lines.push(b.signs);
    lines.push(...convexLines);
    for (const l of await this.extremaOf(b)) if (/^local /i.test(l)) lines.push(l);
    const max = await this.extremumOf(b, true);
    const min = await this.extremumOf(b, false);
    const v = (e: { value: Term | null; approx?: boolean }) => `${e.approx ? '≈ ' : ''}${show(e.value!)}`;
    const asymptotes = (await this.asymptotesOf(b).catch(() => [] as Asymptote[])).map((a) => `${a.text}.`);
    if (!b.image) {
      lines.push(`Bounds: not decided (${max.why})`, ...asymptotes);
      return lines;
    }
    const side = (e: typeof max, isMax: boolean): { text: string; bound: string | null } => {
      const above = isMax ? 'above' : 'below';
      const word = isMax ? 'Maximum' : 'Minimum';
      if (e.value) return { text: `${word} ${v(e)}, at ${e.where}: ${name} is bounded ${above} by ${v(e)}.`, bound: v(e) };
      if (!e.best || e.best.inf) return { text: `No ${word.toLowerCase()}: not bounded ${above} (${e.reason}).`, bound: null };
      const value = show(e.best.v!);
      return { text: `No ${word.toLowerCase()}: ${isMax ? 'sup' : 'inf'} Im_${name} = ${value} is not reached (${e.reason}); ${name} is bounded ${above} by ${value}.`, bound: value };
    };
    const [hi, lo] = [side(max, true), side(min, false)];
    lines.push(hi.text, lo.text);
    if (hi.bound && lo.bound) {
      lines.push(`Bounded: ${lo.bound} ${min.value ? '≤' : '<'} ${name}(${x}) ${max.value ? '≤' : '<'} ${hi.bound} for every ${x} ∈ D_${name}.`);
    } else lines.push(hi.bound ? 'Not bounded: bounded above only.' : lo.bound ? 'Not bounded: bounded below only.' : 'Not bounded.');
    lines.push(...asymptotes);
    return lines;
  }

  /**
   * The parity of a function: even (f(-x) = f(x)) and odd (f(-x) = -f(x)) are
   * each True (D symmetric about 0 and Giac simplifies the difference to 0),
   * False (D not symmetric, or a number where it fails), or undecided (null).
   */
  private async parityOf(name: string, x: string, body: Term, D: Term): Promise<{ even: boolean | null; odd: boolean | null; evenWhy: string; oddWhy: string; neither?: string }> {
    const undecided = { even: null, odd: null, evenWhy: 'not decided', oddWhy: 'not decided' };
    const comps = this.componentsOf(D);
    const mirrored = comps && comps.map((r) => ({ lo: r.hi.value === null ? { value: null, closed: false, sign: -1 } : { value: fold(op('neg', r.hi.value)), closed: r.hi.closed }, hi: r.lo.value === null ? { value: null, closed: false, sign: 1 } : { value: fold(op('neg', r.lo.value)), closed: r.lo.closed } }) as Range);
    const symmetric = !!comps && !!mirrored && (await this.rangesWithin(unionOfRanges(mirrored), D)) && (await this.rangesWithin(D, unionOfRanges(mirrored)));
    const R_ = D.t === 'set' && D.name === 'R';
    if (!R_ && !symmetric) {
      if (!comps) return undecided;
      const why = `D_${name} = ${show(D)} is not symmetric about 0`;
      return { even: false, odd: false, evenWhy: why, oddWhy: why, neither: why };
    }
    if (body.t === 'op' && body.op === 'pieces') return this.piecesParity(name, x, body, D);
    const e = toSym(body, x);
    const minus = replaceX(e, x, op('neg', { t: 'sym', name: x }));
    const result: { even: boolean | null; odd: boolean | null; evenWhy: string; oddWhy: string; neither?: string } = { ...undecided };
    if (await differenceIsZero(minus, e).catch(() => false)) {
      result.even = true;
      result.evenWhy = `D_${name} is symmetric about 0, and ${name}(-${x}) - ${name}(${x}) simplifies to 0 (Giac)`;
    }
    if (await differenceIsZero(minus, op('neg', e)).catch(() => false)) {
      result.odd = true;
      result.oddWhy = `D_${name} is symmetric about 0, and ${name}(-${x}) + ${name}(${x}) simplifies to 0 (Giac)`;
    }
    // A number where it fails.
    for (const t of [1n, 2n, 3n].map((k) => ({ t: 'num', p: k, q: 1n }) as Term).concat([{ t: 'num', p: 1n, q: 2n }])) {
      if (result.even !== null && result.odd !== null) break;
      if (!(await this.member(t, D)) || !(await this.member(fold(op('neg', t)), D))) continue;
      const [a, c] = [await this.simplifiedNumber(fold(replaceX(e, x, t))), await this.simplifiedNumber(fold(replaceX(e, x, fold(op('neg', t)))))];
      const values = `${name}(${show(fold(op('neg', t)))}) = ${show(c)}, while ${name}(${show(t)}) = ${show(a)}`;
      const same = await this.order(c, a);
      const opposite = await this.order(c, await this.simplifiedNumber(fold(op('neg', a))));
      const [mt, pt] = [show(fold(op('neg', t))), show(t)];
      if (result.even === null && same !== null && same !== 0) { result.even = false; result.evenWhy = `${name}(${mt}) = ${show(c)} ≠ ${name}(${pt}) = ${show(a)}`; }
      if (result.odd === null && opposite !== null && opposite !== 0) {
        result.odd = false;
        result.oddWhy = `${name}(${mt}) = ${show(c)} ≠ -${name}(${pt}) = ${show(await this.simplifiedNumber(fold(op('neg', a))))}`;
      }
      if (result.even === false && result.odd === false && !result.neither && same !== 0 && opposite !== 0 && same !== null && opposite !== null) result.neither = values;
    }
    return result;
  }

  /**
   * The parity of a rule by pieces: f compared with x ↦ f(-x) (even) and with
   * x ↦ -f(-x) (odd), as two functions by pieces are compared (on each part
   * where their pieces meet), D being symmetric about 0.
   */
  private async piecesParity(name: string, x: string, body: Extract<Term, { t: 'op' }>, D: Term): Promise<{ even: boolean | null; odd: boolean | null; evenWhy: string; oddWhy: string; neither?: string }> {
    const info = this.kb.symbols.get(name);
    const own = info?.value && isLambda(info.value) ? info : null;
    const result = { even: null as boolean | null, odd: null as boolean | null, evenWhy: 'not decided', oddWhy: 'not decided', neither: undefined as string | undefined };
    if (!own) return result;
    const X: Term = { t: 'sym', name: x };
    const mirrored = toSym(body, x);
    const flipped = (negate: boolean): Term => toVar({
      ...(mirrored as Extract<Term, { t: 'op' }>),
      args: (mirrored as Extract<Term, { t: 'op' }>).args.map((p) => {
        const [rule, condition] = (p as Extract<Term, { t: 'op' }>).args;
        const r = replaceX(rule, x, op('neg', X));
        const c = condition.t === 'op' && condition.op === 'otherwise' ? condition : replaceX(condition, x, op('neg', X));
        return op('piece', negate ? op('neg', r) : r, c);
      }),
    }, x);
    const { start, arrival } = partsOf(own.value as Lambda);
    for (const odd of [false, true]) {
      const saved = this.kb.clone();
      let g = `${name}_`;
      while (this.kb.symbols.has(g)) g += '_';
      try {
        // x ↦ f(-x) (or -f(-x)), with the sets of f: compared with f as two functions.
        const lambda = op('lambda', { t: 'var', name: x }, flipped(odd), start, arrival);
        this.kb.symbols.set(g, { ...own, name: g, value: lambda, domain: D } as typeof own);
        const answer = await this.decideFunctionEquality(op('eq', { t: 'sym', name }, { t: 'sym', name: g }));
        const statement = odd ? `${name}(-${x}) = -${name}(${x})` : `${name}(-${x}) = ${name}(${x})`;
        if (answer?.value === 'True') {
          if (odd) { result.odd = true; result.oddWhy = `D_${name} is symmetric about 0, and ${statement} on each piece`; }
          else { result.even = true; result.evenWhy = `D_${name} is symmetric about 0, and ${statement} on each piece`; }
        }
      } finally {
        this.kb.restore(saved);
      }
    }
    // Not proved: a number where it fails, the pieces giving the values.
    const fn = own.value as Lambda;
    for (const t of [1n, 2n, 3n, 5n].map((k) => ({ t: 'num', p: k, q: 1n }) as Term).concat([{ t: 'num', p: 1n, q: 2n }, { t: 'num', p: 1n, q: 3n }])) {
      if (result.even !== null && result.odd !== null) break;
      const mt = fold(op('neg', t));
      if (!(await this.member(t, D)) || !(await this.member(mt, D))) continue;
      const a = await this.valueOf(fn, t).catch(() => null);
      const c = await this.valueOf(fn, mt).catch(() => null);
      if (!a || !c) continue;
      const minusA = await this.simplifiedNumber(fold(op('neg', a)));
      const [same, opposite] = [await this.order(c, a), await this.order(c, minusA)];
      if (result.even === null && same !== null && same !== 0) { result.even = false; result.evenWhy = `${name}(${show(mt)}) = ${show(c)} ≠ ${name}(${show(t)}) = ${show(a)}`; }
      if (result.odd === null && opposite !== null && opposite !== 0) { result.odd = false; result.oddWhy = `${name}(${show(mt)}) = ${show(c)} ≠ -${name}(${show(t)}) = ${show(minusA)}`; }
      if (result.even === false && result.odd === false && !result.neither && same !== 0 && opposite !== 0) result.neither = `${name}(${show(mt)}) = ${show(c)}, while ${name}(${show(t)}) = ${show(a)}`;
    }
    if (result.even === false && result.odd === false && !result.neither) result.neither = `${result.evenWhy}; ${result.oddWhy}`;
    return result;
  }

  /** Even, odd, or neither, with why: a line of about f, all. */
  private async parityLine(name: string, x: string, body: Term, D: Term): Promise<string> {
    const p = await this.parityOf(name, x, body, D);
    if (p.even && p.odd) return `Even and odd: ${name} is 0 on D_${name}   [${p.evenWhy}; ${p.oddWhy}]`;
    if (p.even) return `Even: ${name}(-${x}) = ${name}(${x}) for every ${x} ∈ D_${name}   [${p.evenWhy}]`;
    if (p.odd) return `Odd: ${name}(-${x}) = -${name}(${x}) for every ${x} ∈ D_${name}   [${p.oddWhy}]`;
    if (p.even === false && p.odd === false) return `Neither even nor odd: ${p.neither ?? `${p.evenWhy}; ${p.oddWhy}`}`;
    if (p.even === false) return `Not even (${p.evenWhy}); odd: not decided`;
    if (p.odd === false) return `Not odd (${p.oddWhy}); even: not decided`;
    return `Parity: ${p.evenWhy}`;
  }

  /** f is bounded [above / below] [on I], f is periodic: by the table; null for another question. */
  protected async functionQuestion(prop: Term): Promise<Answer | null> {
    if (prop.t !== 'op') return null;
    if (prop.op === 'is:even' || prop.op === 'is:odd') return this.parity(prop);
    // A function given by a rule; a declared one (f ∈ 𝓕_A(A → B)) is left to the theorems.
    if ((prop.op === 'bounded' || prop.op === 'is:bounded') && !this.asFunction(prop.args[0])) return null;
    if (prop.op === 'bounded') return this.boundedness(prop);
    if (prop.op === 'is:bounded') return this.boundedness(op('bounded', prop.args[0], op('keep'), { t: 'num', p: 0n, q: 1n }) as Extract<Term, { t: 'op' }>);
    if (prop.op === 'is:periodic') return this.periodicity(prop);
    // f is continuous, f is differentiable: for a rule; a declared f is left to the theorems.
    if ((prop.op === 'is:continuous' || prop.op === 'is:differentiable') && this.asFunction(prop.args[0])) {
      return this.regularity(prop.args[0], op('keep'), prop.op === 'is:differentiable', show(prop));
    }
    if (prop.op === 'regular' && this.asFunction(prop.args[0])) return this.regularity(prop.args[0], prop.args[1], (prop.args[2] as { p: bigint }).p === 1n, show(prop));
    if (prop.op === 'signed' && this.asFunction(prop.args[0])) return this.signQuestion(prop);
    if (prop.op === 'convex' && this.asFunction(prop.args[0])) return this.convexQuestion(prop);
    if (prop.op === 'regularAt' && this.asFunction(prop.args[0])) return this.regularityAt(prop.args[0], prop.args[1], (prop.args[2] as { p: bigint }).p === 1n, show(prop));
    if (['is:injective', 'is:surjective', 'is:bijective'].includes(prop.op) && this.asFunction(prop.args[0])) {
      const f = prop.args[0];
      if (prop.op === 'is:injective') return this.injectivity(f, show(prop));
      if (prop.op === 'is:surjective') return this.surjectivity(f, show(prop));
      const [inj, sur] = [await this.injectivity(f, show(prop)), await this.surjectivity(f, show(prop))];
      const n = f.t === 'sym' ? f.name : 'f';
      if (inj.value === 'False' || sur.value === 'False') return { value: 'False', proof: note(`${n} is not bijective`, inj.value === 'False' ? 'it is not injective' : 'it is not surjective', [(inj.value === 'False' ? inj : sur).proof!]) };
      if (inj.value === 'True' && sur.value === 'True') return { value: 'True', proof: note(`${n} is bijective`, 'injective and surjective', [inj.proof!, sur.proof!]) };
      return { value: 'Unknown', proof: note(`${show(prop)}: not decided`, 'injective or surjective not decided', [inj.proof!, sur.proof!]) };
    }
    return null;
  }

  /**
   * Injective: strictly monotone on each interval of the table, with images
   * that do not meet. False with two points of the same image (solve), or the
   * images that meet; a periodic f: f(t) = f(t + T).
   */
  private async injectivity(f: Term, shown: string): Promise<Answer> {
    const b = await this.build(f, op('keep'), shown);
    const n = b.st.name;
    if (b.period) return { value: 'False', proof: note(`${n} is not injective: ${n}(${b.st.x}) = ${n}(${b.st.x} + ${show(b.period)}) for every ${b.st.x} ∈ D_${n}`, `${n} is ${show(b.period)}-periodic`, [b.proof]) };
    const flat = b.spans.findIndex((s) => s.kind === 'defined' && s.sign === 0);
    if (flat >= 0) {
      const [a, c] = testPoints(b.cols[flat], b.cols[flat + 1]);
      return { value: 'False', proof: note(`${n} is not injective: ${n}(${show(a)}) = ${n}(${show(c)})`, `${n} is constant on ${spanText(b.cols[flat], b.cols[flat + 1])}`, [b.proof]) };
    }
    // The images of the intervals (and the values at jumps), two by two.
    const meet = async (p: { lo: Bound; hi: Bound }, q: { lo: Bound; hi: Bound }): Promise<boolean | null> => {
      const a = await this.orderBounds(p.lo, q.hi);
      const c = await this.orderBounds(q.lo, p.hi);
      if (a === null || c === null) return null;
      const touch = (x: number, l: Bound, h: Bound) => x < 0 || (x === 0 && l.reached && h.reached);
      return touch(a, p.lo, q.hi) && touch(c, q.lo, p.hi);
    };
    // Two intervals cut only by zeros of f (or points where f goes on the same way) are one monotone piece.
    const together = (p: { span?: number }, q: { span?: number }): boolean => {
      if (p.span === undefined || q.span === undefined) return false;
      const [s, t] = p.span < q.span ? [p.span, q.span] : [q.span, p.span];
      for (let k = s + 1; k <= t; k++) {
        const c = b.cols[k];
        if (b.spans[k].kind !== 'defined' || b.spans[k].sign !== b.spans[s].sign || !c.contL || !c.contR) return false;
      }
      return true;
    };
    for (let i = 0; i < b.ends.length; i++) {
      for (let j = i + 1; j < b.ends.length; j++) {
        if (together(b.ends[i], b.ends[j])) continue;
        const m = await meet(b.ends[i], b.ends[j]);
        if (m === null) return { value: 'Unknown', proof: note(`${shown}: not decided`, 'the images of the intervals of the table could not be compared', [b.proof]) };
        if (!m) continue;
        // Two points with the same image: a value of the first interval, solved for on D.
        const k = b.spans.findIndex((s) => s.kind === 'defined');
        const t = between(b.cols[k], b.cols[k + 1]);
        const y = await this.valueOf(b.st.fn, t);
        const witness = await this.sameImage(b, y);
        const text = witness ? `${n}(${witness.map(show).join(`) = ${n}(`)}) = ${show(y)}` : `the images of two intervals of the table meet`;
        return { value: 'False', proof: note(`${n} is not injective: ${text}`, witness ? `solutions of ${n}(${b.st.x}) = ${show(y)}` : 'two intervals where it is monotone have images that meet', [b.proof]) };
      }
    }
    return { value: 'True', proof: note(`${n} is injective`, 'strictly monotone on each interval of the table, and their images do not meet', [b.proof]) };
  }

  /** Points of D where f takes the value y (two at least), from solve; null if not found. */
  private async sameImage(b: Built, y: Term): Promise<Term[] | null> {
    const { x, body } = partsOf(b.st.fn);
    // Each piece on its own part of D (the whole rule when there are no pieces).
    const parts: { rule: Term; set: Term }[] = [];
    if (body.t === 'op' && body.op === 'pieces') {
      const pieces = this.pieceConditions(body.args);
      const sets = await this.pieceSets(pieces.map((p) => p.condition), x);
      pieces.forEach((p, i) => { if (sets[i]) parts.push({ rule: p.rule, set: this.normalized(op('inter', sets[i]!, b.D)) }); });
    } else parts.push({ rule: body, set: b.D });
    const found: Term[] = [];
    for (const part of parts) {
      const saved = this.kb.clone();
      let fresh = `${x}_`;
      while (this.kb.symbols.has(fresh)) fresh += '_';
      try {
        this.declare(fresh, 'generic', null, null);
        await this.hypothesis(op('in', { t: 'sym', name: fresh }, part.set));
        const r = await this.solutions(op('eq', replaceX(toSym(part.rule, x), x, { t: 'sym', name: fresh }), y), fresh);
        if (r.set.t === 'op' && r.set.op === 'finite') {
          for (const t of r.set.args) if (!(await Promise.all(found.map((u) => this.order(u, t)))).includes(0)) found.push(t);
        }
      } catch {
        /* this piece: not solved */
      } finally {
        this.kb.restore(saved);
      }
      if (found.length >= 2) break;
    }
    return found.length >= 2 ? (await this.sortedPoints(found, 'same image')).slice(0, 2) : null;
  }

  /**
   * f is positive (> 0), negative (< 0), nonnegative (≥ 0), nonpositive (≤ 0), on
   * its start set or on I: by the sign of f on the table (its zeros found).
   */
  private async signQuestion(prop: Extract<Term, { t: 'op' }>): Promise<Answer> {
    const [f, I, kind] = prop.args;
    const k = Number((kind as { p: bigint }).p);
    const want = k > 0 ? 1 : -1;
    const strict = Math.abs(k) === 1;
    const b = await this.build(f, I, show(prop), true);
    const n = b.st.name;
    const where = I.t === 'op' && I.op === 'keep' ? `D_${n}` : show(b.st.S);
    const rel = strict ? (want > 0 ? '>' : '<') : (want > 0 ? '≥' : '≤');
    const ok = (s: number | null) => s !== null && (s === want || (!strict && s === 0));
    const not = `${n} is not ${show(prop).replace(/^.*? is /, '')}`;
    // A point of the table or an interval where the sign is not the one asked.
    for (const c of b.cols) {
      if (c.inf || !c.inD || !c.value) continue;
      const s = await this.order(c.value, ZERO);
      if (!ok(s)) return { value: 'False', proof: note(`${not}: ${n}(${c.approx ? '≈ ' : ''}${show(c.shownAt ?? c.at!)}) = ${show(c.value)}`, b.signs ?? 'the table of variations', [b.proof]) };
    }
    for (let i = 0; i < b.spans.length; i++) {
      if (b.spans[i].kind !== 'defined') continue;
      const s = b.fSigns[i];
      if (s === null) return { value: 'Unknown', proof: note(`${show(prop)}: not decided`, 'the sign of f could not be read on an interval of the table', [b.proof]) };
      if (!ok(s)) {
        const t = between(b.cols[i], b.cols[i + 1]);
        return { value: 'False', proof: note(`${not}: ${n}(${show(t)}) = ${show(await this.valueOf(b.st.fn, t))}`, b.signs ?? 'the table of variations', [b.proof]) };
      }
    }
    return { value: 'True', proof: note(`${n}(${b.st.x}) ${rel} 0 for every ${b.st.x} ∈ ${where}`, b.signs ?? 'the table of variations', [b.proof]) };
  }

  /** Surjective: Im_f = Tgt_f (a deduced arrival set is the image itself). */
  private async surjectivity(f: Term, shown: string): Promise<Answer> {
    const fn = this.asFunction(f)!;
    const n = f.t === 'sym' ? f.name : 'f';
    const arrival = partsOf(fn).arrival;
    const info = f.t === 'sym' ? this.kb.symbols.get(f.name) : undefined;
    let image = info?.image ?? null;
    if (!image) {
      try { image = (await this.build(f, op('keep'), shown)).image; } catch { /* not computed */ }
    }
    if (isAuto(arrival)) return { value: 'True', proof: note(`${n} is surjective`, `its arrival set is deduced: it is its image`) };
    if (!image) return { value: 'Unknown', proof: note(`${shown}: not decided`, `Im_${n} could not be computed`) };
    const covered = await this.decideExpanded(op('subseteq', arrival, image));
    if (covered.value === 'True') return { value: 'True', proof: note(`${n} is surjective: Im_${n} = ${show(image)} = Tgt_${n}`, 'every element of the arrival set is an image') };
    const missing = this.normalized(op('setminus', arrival, image));
    const comps = this.componentsOf(missing);
    let y: Term | null = null;
    if (missing.t === 'op' && missing.op === 'finite' && missing.args.length) y = missing.args[0];
    else if (comps && comps.length) {
      const r = comps[0];
      y = r.lo.closed && r.lo.value ? r.lo.value : r.hi.closed && r.hi.value ? r.hi.value : between({ at: r.lo.value, inf: r.lo.value ? 0 : -1 }, { at: r.hi.value, inf: r.hi.value ? 0 : 1 });
    }
    if (y) return { value: 'False', proof: note(`${n} is not surjective: ${show(y)} ∈ Tgt_${n} = ${show(arrival)} but ${show(y)} ∉ Im_${n} = ${show(image)}`, 'an element of the arrival set that is not an image') };
    return { value: covered.value === 'False' ? 'False' : 'Unknown', proof: note(`${shown}: Tgt_${n} = ${show(arrival)}, Im_${n} = ${show(image)}`, 'compared as sets', covered.proof ? [covered.proof] : []) };
  }

  /** f is continuous at a (the limits on the sides in D equal f(a)), f is differentiable at a (∂f is defined there). */
  private async regularityAt(f: Term, a: Term, differentiable: boolean, shown: string): Promise<Answer> {
    const fn = this.asFunction(f)!;
    const n = f.t === 'sym' ? f.name : 'f';
    const { x, body, start } = partsOf(fn);
    const D = (f.t === 'sym' ? this.kb.symbols.get(f.name)?.domain : undefined) ?? (await this.analyseRule(x, body, start, null, R)).domain ?? start;
    const at = this.resolveOperators(a);
    if (!(await this.member(at, D))) return { value: 'False', proof: note(`${n} is not ${differentiable ? 'differentiable' : 'continuous'} at ${show(at)}: it is not defined there`, `${show(at)} ∉ D_${n} = ${show(D)}`) };
    const value = await this.valueOf(fn, at);
    if (differentiable) {
      const d = await this.deriveFunction(fn, { t: 'sym', name: n }, 1);
      const Src = partsOf(d.f).start;
      const why = d.proof.children.find((c) => (c.text ?? show(c.prop)).includes(` at ${show(at)}`));
      if (await this.member(at, Src)) {
        const slope = await this.valueOf(d.f, at);
        return { value: 'True', proof: note(`${n} is differentiable at ${show(at)}: ∂${n}(${show(at)}) = ${show(slope)}`, `${show(at)} ∈ Src_∂${n} = ${show(Src)}`, why ? [why] : [d.proof]) };
      }
      return { value: 'False', proof: note(`${n} is not differentiable at ${show(at)}`, `${show(at)} ∉ Src_∂${n} = ${show(Src)}`, why ? [why] : [d.proof]) };
    }
    const steps: Proof[] = [];
    for (const side of [-1, 1] as const) {
      if (!sideIn(D, at, side)) continue;
      const shownLim = op('limf', f, at, { t: 'num', p: BigInt(side), q: 1n });
      const r = await this.limitOfFunction(f, at, { t: 'num', p: BigInt(side), q: 1n }, shownLim).catch(() => null);
      if (!r) return { value: 'Unknown', proof: note(`${shown}: not decided`, `the limit of ${n} at ${show(at)}${side < 0 ? '⁻' : '⁺'} could not be computed`) };
      steps.push(r.proof);
      const equal = r.value.kind === 'finite' && (await this.order(r.value.v, value)) === 0;
      if (!equal) return { value: 'False', proof: note(`${n} is not continuous at ${show(at)}: ${n}(${show(at)}) = ${show(value)}, but ${n} → ${valueText(r.value)} at ${show(at)}${side < 0 ? '⁻' : '⁺'}`, 'the limit on that side is not the value', steps) };
    }
    return { value: 'True', proof: note(`${n} is continuous at ${show(at)}: its limits ${steps.length === 2 ? 'on each side are' : 'is'} ${n}(${show(at)}) = ${show(value)}`, 'limits equal to the value', steps) };
  }

  /**
   * f is continuous (differentiable) on all of its start set, or of I: False
   * at a point of it where f is not defined, or jumps (is not differentiable),
   * found by its table and its derivative.
   */
  private async regularity(f: Term, on: Term, differentiable: boolean, shown: string): Promise<Answer> {
    const st = await this.studied(f, on, shown, true);
    const n = st.name;
    const { x, body } = partsOf(st.fn);
    const word = differentiable ? 'differentiable' : 'continuous';
    const where = on.t === 'op' && on.op === 'keep' ? `its start set ${show(st.S)}` : show(st.S);
    // Defined everywhere there?
    const D = (await this.analyseRule(x, body, st.S, null, R)).domain ?? st.S;
    const [cS, cD] = [this.componentsOf(st.S), this.componentsOf(D)];
    const same = key(this.normalized(D)) === key(this.normalized(st.S)) || (!!cS && !!cD && (await this.rangesWithin(st.S, D)));
    if (!same) {
      const left = this.normalized(op('setminus', st.S, D));
      return { value: 'False', proof: note(`${n} is not ${word} on ${where}`, `${n} is not defined ${left.t === 'op' && left.op === 'finite' ? `at ${left.args.map(show).join(', ')}` : `on ${show(left)}`}, in ${show(st.S)} (D_${n} = ${show(D)})`) };
    }
    // The derivative: where it exists.
    let Src: Term | null = null;
    let dProof: Proof | null = null;
    try {
      const d = await this.deriveFunction(st.fn, { t: 'sym', name: n }, 1);
      Src = partsOf(d.f).start;
      dProof = d.proof;
    } catch { /* not computed */ }
    const everywhere = Src && (key(this.normalized(Src)) === key(this.normalized(st.S)) || (await this.rangesWithin(st.S, Src)));
    if (everywhere) {
      const text = differentiable ? `${n} is differentiable at every point of ${where}` : `${n} is continuous on ${where}: it is differentiable at every point of it`;
      return { value: 'True', proof: note(text, `Src_∂${n} = ${show(Src!)}${differentiable ? '' : '; differentiable implies continuous'}`, dProof ? [dProof] : []) };
    }
    if (differentiable) {
      if (!Src) return { value: 'Unknown', proof: note(`${shown}: not decided`, `∂${n} could not be computed`) };
      const left = this.normalized(op('setminus', st.S, Src));
      return { value: 'False', proof: note(`${n} is not differentiable on ${where}`, `not at ${left.t === 'op' && left.op === 'finite' ? left.args.map(show).join(', ') : show(left)} (Src_∂${n} = ${show(Src)})`, dProof ? [dProof] : []) };
    }
    // Continuity at the points where f is not differentiable: the limits of the table on each side.
    let b: Built;
    try { b = await this.table(st, shown); } catch { return { value: 'Unknown', proof: note(`${shown}: not decided`, 'no table of variations to look at the points where it is not differentiable') }; }
    const jump = b.cols.find((c) => !c.inf && c.inD && (!c.contL || !c.contR));
    if (jump) {
      const side = (v: Value | null) => (v ? valueText(v) : '—');
      return { value: 'False', proof: note(`${n} is not continuous on ${where}: not at ${show(jump.at!)}`, `${n}(${show(jump.at!)}) = ${show(jump.value!)}, limits ${side(jump.left)} on the left and ${side(jump.right)} on the right`, [b.proof]) };
    }
    return { value: 'True', proof: note(`${n} is continuous on ${where}`, `differentiable except at finitely many points, where its limits on each side equal its value`, [b.proof]) };
  }

  private async boundedness(prop: Extract<Term, { t: 'op' }>): Promise<Answer> {
    const [f, I, dir] = prop.args;
    const d = Number((dir as { p: bigint }).p);
    const b = await this.build(f, I, show(prop), true);
    const n = b.st.name;
    const where = I.t === 'op' && I.op === 'keep' ? `D_${n}` : show(b.st.S);
    if (!b.image) return { value: 'Unknown', proof: note(`${show(prop)}: Im_${n} could not be computed`, 'a limit of the table does not exist', [b.proof]) };
    // Each side: its best bound, with < where it is not reached.
    const sides: { ok: boolean; bound?: string; rel?: string; why: string }[] = [];
    for (const isMax of d === 0 ? [true, false] : [d > 0]) {
      const e = await this.extremumOf(b, isMax);
      if (e.value) sides.push({ ok: true, bound: show(e.value), rel: isMax ? '≤' : '≥', why: `the ${isMax ? 'maximum' : 'minimum'} of ${n}, reached at ${e.where}` });
      else if (e.best && !e.best.inf) sides.push({ ok: true, bound: show(e.best.v!), rel: isMax ? '<' : '>', why: `${isMax ? 'sup' : 'inf'} Im_${n} = ${show(e.best.v!)}, not reached: ${e.reason}` });
      else sides.push({ ok: false, why: `not bounded ${isMax ? 'above' : 'below'}: ${e.reason || e.why}` });
    }
    const failed = sides.find((s) => !s.ok);
    if (failed) return { value: 'False', proof: note(`${n} is ${failed.why.split(':')[0]}`, failed.why.split(': ').slice(1).join(': '), [b.proof]) };
    const x = b.st.x;
    const inequality = sides.length === 2
      ? `${sides[1].bound} ${sides[1].rel === '>' ? '<' : '≤'} ${n}(${x}) ${sides[0].rel} ${sides[0].bound}`
      : `${n}(${x}) ${sides[0].rel} ${sides[0].bound}`;
    return { value: 'True', proof: note(`${show(prop)}: ${inequality} for every ${x} ∈ ${where}`, sides.map((s) => s.why).join('; '), [b.proof]) };
  }

  /**
   * f is periodic: True with a period T (f(x + T) = f(x) by Giac, the start
   * set unchanged by a shift of T); False when the start set is bounded on a
   * side (x + kT leaves it), or when f has a limit at ±∞ without being constant
   * (a periodic f with a limit is constant); otherwise Unknown.
   */
  private async periodicity(prop: Extract<Term, { t: 'op' }>): Promise<Answer | null> {
    const f = prop.args[0];
    const fn = this.asFunction(f);
    if (!fn) return null;
    const n = f.t === 'sym' ? f.name : 'f';
    const { x, body } = partsOf(fn);
    const st = await this.studied(f, op('keep'), show(prop));
    if (body.t !== 'op' || body.op !== 'pieces') {
      const e = toSym(body, x);
      const found = await this.periodOf(e, x, await periodCandidates(e, x), (t) => shiftInvariant(st.S, t));
      if (found) {
        const T = await this.simplifiedNumber(found);
        return { value: 'True', proof: note(`${n} is ${show(T)}-periodic: ${n}(${x} + ${show(T)}) = ${n}(${x}) for every ${x} ∈ D_${n}`, `${n}(${x} + ${show(T)}) - ${n}(${x}) simplifies to 0 (Giac), and ${show(st.S)} is unchanged by a shift of ${show(T)}`) };
      }
    }
    const comps = this.componentsOf(st.S);
    if (comps && comps.length && (comps[0].lo.value !== null || comps[comps.length - 1].hi.value !== null)) {
      return { value: 'False', proof: note(`${n} is not periodic`, `${show(st.S)} is bounded ${comps[0].lo.value !== null ? 'below' : 'above'}: for T > 0, ${x} ${comps[0].lo.value !== null ? '-' : '+'} m·T leaves it for m large enough`) };
    }
    let b: Built;
    try { b = await this.table(st, show(prop)); } catch { return { value: 'Unknown', proof: note(`${show(prop)}: not decided`, 'no period found, and no table of variations to rule one out') }; }
    const constant = b.spans.every((s) => s.kind !== 'defined' || s.sign === 0);
    if (constant) return { value: 'True', proof: note(`${n} is constant: every T > 0 is a period`, 'its derivative is 0', [b.proof]) };
    for (const c of [b.cols[0], b.cols[b.cols.length - 1]]) {
      if (!c.inf) continue;
      const v = c.inf > 0 ? c.left : c.right;
      if (v && (v.kind === 'finite' || v.kind === 'inf')) {
        return { value: 'False', proof: note(`${n} is not periodic`, `${v.kind === 'inf' ? `${n} → ${valueText(v)}` : `${n} → ${valueText(v)}`} at ${c.inf > 0 ? '+∞' : '-∞'}, and ${n} is not constant; a periodic function with a limit at ±∞ is constant`, [b.proof]) };
      }
    }
    return { value: 'Unknown', proof: note(`${show(prop)}: not decided`, 'no period found among those of its sin, cos and tan') };
  }

  /** f is even, f is odd: decided by the parity; null for another question. */
  protected async parity(prop: Term): Promise<Answer | null> {
    if (prop.t !== 'op' || (prop.op !== 'is:even' && prop.op !== 'is:odd')) return null;
    const f = prop.args[0];
    const fn = this.asFunction(f);
    if (!fn) return this.numberParity(f, prop.op === 'is:even');
    const name = f.t === 'sym' ? f.name : 'f';
    const { x, body } = partsOf(fn);
    const D = (f.t === 'sym' ? this.kb.symbols.get(f.name)?.domain : undefined) ?? (await this.analyseRule(x, body, partsOf(fn).start, null, R)).domain ?? partsOf(fn).start;
    const p = await this.parityOf(name, x, body, D);
    const even = prop.op === 'is:even';
    const verdict = even ? p.even : p.odd;
    const why = even ? p.evenWhy : p.oddWhy;
    const word = even ? 'even' : 'odd';
    const statement = even ? `${name}(-${x}) = ${name}(${x})` : `${name}(-${x}) = -${name}(${x})`;
    if (verdict === true) return { value: 'True', proof: note(`${name} is ${word}: ${statement} for every ${x} ∈ D_${name}`, why) };
    if (verdict === false) return { value: 'False', proof: note(`${name} is not ${word}`, why) };
    return { value: 'Unknown', proof: note(`${name} is ${word}: ${why}`, why) };
  }

  /** A question, decided as a question of the user is (definitions expanded). */
  protected abstract decide(prop: Term): Promise<Answer>;

  /** n is even, n is odd, for an object that is not a function: n ∈ 2ℤ, n ∈ 2ℤ + 1. */
  protected async numberParity(n: Term, even: boolean): Promise<Answer | null> {
    if (this.isSet(n)) return null;
    const twoZ = op('mul', num(2n), { t: 'set', name: 'Z' });
    const a = await this.decide(op('in', n, even ? twoZ : op('add', twoZ, num(1n))));
    const word = even ? 'even' : 'odd';
    const stated = `${show(n)} is ${word}`;
    const why = `by definition: ${show(n)} ${a.value === 'False' ? '∉' : '∈'} ${even ? '2ℤ' : '2ℤ + 1'}`;
    const children = a.proof ? [a.proof] : [];
    if (a.value === 'True') return { ...a, proof: note(stated, why, children) };
    if (a.value === 'False') return { ...a, proof: note(`¬(${stated})`, why, children) };
    return a;
  }

  // ---------------------------------------------------------------- the function studied

  /**
   * `asked`: for a question about f on I (f is increasing on I), I must be a
   * part of Src_f, and the function studied keeps f's name: it is f on I.
   */
  private async studied(f: Term, on: Term, shown: string, asked = false): Promise<Studied> {
    const fn = this.asFunction(f);
    if (!fn) throw new S4MError(`${shown}: ${show(f)} is not a function defined by a rule`);
    const { x, body } = partsOf(fn);
    let { start } = partsOf(fn);
    const deduced = isAuto(start) || (f.t === 'sym' && this.kb.symbols.get(f.name)?.domain !== undefined && isAuto(partsOf(fn).start));
    if (isAuto(start)) start = (await this.analyseRule(x, body, R, null, R)).domain ?? R;
    const own = f.t === 'sym' ? f.name : null;
    const fresh = (): string => {
      for (const n of ['g', 'h', 'φ', 'ψ', 'g1', 'g2']) if (n !== x && n !== own && !this.kb.symbols.has(n)) return n;
      return 'g_';
    };
    const fName = own ?? fresh();
    const plainName = own ? fName : `${fName} = ${show(fn)}`;
    const written = own ?? show(fn);
    const plain = (S: Term): Studied => ({ fn: op('lambda', { t: 'var', name: x }, body, S, partsOf(fn).arrival) as Lambda, x, name: fName, S, heading: `Variations of ${plainName}, on its start set ${show(S)}`, definition: plainName, plain: true, written });
    if (on.t === 'op' && on.op === 'keep') return plain(start);
    const I = this.resolveOperators(on);
    // I ⊆ Src_f: decided, or by the intervals, or (Src_f deduced from the rule) the rule defined on all of I.
    let within = (await this.decideExpanded(op('subseteq', I, start))).value === 'True';
    if (!within) within = await this.rangesWithin(I, start);
    if (!within && (deduced || isAuto(partsOf(fn).start))) {
      const onI = (await this.analyseRule(x, body, I, null, R)).domain;
      within = !!onI && (key(this.normalized(onI)) === key(this.normalized(I)) || await this.rangesWithin(I, onI));
    }
    if (asked) {
      if (!within) throw new S4MError(`${shown}: ${show(I)} is not a part of Src_${fName} = ${show(start)}: ${fName} is not defined on all of it`);
      return { ...plain(I), heading: '', definition: `${fName} on ${show(I)}`, plain: key(this.normalized(I)) === key(this.normalized(start)) };
    }
    const contains = (await this.decideExpanded(op('subseteq', start, I))).value === 'True';
    if (within && contains) return plain(start);
    const name = fresh();
    const base = own ?? show(fn);
    if (within) {
      const g = op('lambda', { t: 'var', name: x }, body, I, partsOf(fn).arrival) as Lambda;
      const definition = `${name} = ${show(op('restrict', own ? f : fn, I, op('keep')))}`;
      return { fn: g, x, name, S: I, heading: `Variations of ${definition}, the restriction of ${base} to ${show(I)} (Src_${base} = ${show(start)})`, definition, plain: false, written };
    }
    if ((await this.decideExpanded(op('subseteq', I, R))).value !== 'True') throw new S4MError(`${shown}: on ${show(I)}: a part of ℝ is expected`);
    const g = op('lambda', { t: 'var', name: x }, body, I, R) as Lambda;
    const what = contains ? `the extension of ${base} to ${show(I)}` : `the rule of ${base} on ${show(I)}`;
    return { fn: g, x, name, S: I, heading: `Variations of ${name} = ${show(g)}, ${what} (Src_${base} = ${show(start)})`, definition: `${name} = ${show(g)}`, plain: false, written };
  }

  // ---------------------------------------------------------------- the table

  private async build(f: Term, on: Term, shown: string, asked = false): Promise<Built> {
    const st = await this.studied(f, on, shown, asked);
    try {
      return await this.table(st, shown);
    } catch (e) {
      if (!(e instanceof UnboundedTable)) throw e;
      // f itself, periodic: the table on one period, said so.
      if (st.plain) {
        const periodic = await this.onePeriod(st, shown);
        if (periodic) return periodic;
      }
      const step = e.zeros ? latticeSteps(e.zeros)[0] : undefined;
      const hint = step ? show(op('icc', ZERO, await this.simplifiedNumber(fold(op('mul', { t: 'num', p: 2n, q: 1n }, step))))) : '[-10, 10]';
      const here = st.plain ? '' : ` (${st.definition})`;
      throw new S4MError(`${shown}: ${e.message}${here}\nGive a bounded interval: "variations ${st.written} on ${hint}" for example`);
    }
  }

  /**
   * f periodic of period T (f(x + T) = f(x), by Giac, and the start set the
   * same once shifted by T): its table on [-T/2, T/2], which is f's on ℝ.
   */
  private async onePeriod(st: Studied, shown: string): Promise<Built | null> {
    const { x, name } = st;
    const body = partsOf(st.fn).body;
    if (body.t === 'op' && body.op === 'pieces') return null;
    const e = toSym(body, x);
    const found = await this.periodOf(e, x, await periodCandidates(e, x), (t) => shiftInvariant(st.S, t));
    if (!found) return null;
    const T = await this.simplifiedNumber(found);
    const half = await this.simplifiedNumber(fold(op('div', T, { t: 'num', p: 2n, q: 1n })));
    const window = op('icc', await this.simplifiedNumber(fold(op('neg', half))), half);
    let S: Term = window;
    if (st.S.t === 'op' && st.S.op === 'setminus') {
      const points = latticePointsIn(window, st.S.args[1]);
      if (!points) return null;
      const simple: Term[] = [];
      for (const p of points) simple.push(await this.simplifiedNumber(p));
      if (simple.length) S = op('setminus', window, op('finite', ...simple));
    }
    const fn = op('lambda', { t: 'var', name: x }, body, S, partsOf(st.fn).arrival) as Lambda;
    const T_ = show(T);
    const heading = `${st.heading}: ${name} is ${T_}-periodic (${name}(${x} + ${T_}) = ${name}(${x})), table on one period ${show(window)}`;
    const b = await this.table({ ...st, fn, S, heading }, shown);
    b.period = T;
    b.proof.children.unshift(note(`${name}(${x} + ${T_}) = ${name}(${x}) for every ${x} ∈ ${show(st.S)}`, `Computer algebra (Giac): ${show(replaceX(e, x, op('add', { t: 'sym', name: x }, T)))} - (${show(e)}) simplifies to 0, and ${show(st.S)} is unchanged by a shift of ${T_}: ${name} is ${T_}-periodic, its table on ${show(window)} is its table on ${show(st.S)}`));
    return b;
  }

  /** The first T among the candidates with e(x + T) = e(x) (Giac) and `ok(T)`; null if none. */
  private async periodOf(e: Term, x: string, candidates: Term[], ok: (t: Term) => boolean): Promise<Term | null> {
    for (const T of candidates) {
      if (!ok(T)) continue;
      const shifted = replaceX(e, x, op('add', { t: 'sym', name: x }, T));
      if (await differenceIsZero(shifted, e).catch(() => false)) return T;
    }
    return null;
  }

  /**
   * ∂f vanishes at infinitely many points but keeps one sign: ∂f periodic of
   * period T (a step of its zeros), with one sign on a period. Null otherwise.
   */
  private async oneSign(rule: Term, x: string, zeros: Term, name: string, steps: Proof[]): Promise<1 | -1 | null> {
    const e = toSym(rule, x);
    const candidates = latticeSteps(zeros).flatMap((p) => [p, fold(op('mul', { t: 'num', p: 2n, q: 1n }, p))]);
    const T = await this.periodOf(e, x, candidates, () => true);
    if (!T) return null;
    const half = fold(op('div', T, { t: 'num', p: 2n, q: 1n }));
    const a: Point = { at: fold(op('neg', half)), inf: 0 };
    const b: Point = { at: half, inf: 0 };
    const inner: Proof[] = [];
    const found = await this.zerosOn(rule, x, a, b, name, inner).catch(() => null);
    if (!found || found === 'all') return null;
    const bounds: Point[] = [a, ...found.roots.map((r) => ({ at: r, inf: 0 as const })), b];
    let sign: number | null = null;
    for (let k = 0; k + 1 < bounds.length; k++) {
      const t = between(bounds[k], bounds[k + 1]);
      const s = await this.order(await this.simplifiedNumber(fold(replaceX(e, x, t))), ZERO);
      if (s === null || s === 0 || (sign !== null && s !== sign)) return null;
      sign = s;
    }
    const word = sign! > 0 ? '≥ 0' : '≤ 0';
    steps.push(note(`∂${name} ${word}, and ∂${name} = 0 only on ${show(zeros)}`, `∂${name}(${x} + ${show(T)}) = ∂${name}(${x}) (Giac), and on one period ${show(op('icc', a.at!, b.at!))} its sign is ${sign! > 0 ? '+' : '−'} between its zeros: the zeros are isolated, ${name} is strictly ${sign! > 0 ? 'increasing' : 'decreasing'}`, inner));
    return sign as 1 | -1;
  }

  /** The table of the function studied. */
  private async table(st: Studied, shown: string): Promise<Built> {
    const { fn, x, name } = st;
    const { body } = partsOf(fn);
    const fail = (why: string): never => { throw new S4MError(`${shown}: ${why}`); };
    const discrete = isIntegral(st.S) || (st.S.t === 'op' && st.S.op === 'finite');
    if (discrete) fail(`the points of ${show(st.S)} are isolated: ${name} has no table of variations (it needs intervals)`);
    const compS = this.componentsOf(st.S);
    if (!compS) throw new UnboundedTable(`${show(st.S)} is not a union of finitely many intervals`, null);
    if (!compS.length) fail(`the start set is empty`);
    if (compS.some((r) => r.lo.value && r.hi.value && key(r.lo.value) === key(r.hi.value))) fail(`${show(st.S)} has isolated points: ${name} has no variations there`);
    const D = (await this.analyseRule(x, body, st.S, null, R)).domain ?? st.S;
    const compD = this.componentsOf(D) ?? fail(`D_${name} = ${show(D)} is not a union of finitely many intervals`);
    // 1. ∂f, where f is differentiable.
    const derived = await this.deriveFunction(fn, { t: 'sym', name }, 1);
    const g = derived.f;
    const Src = partsOf(g).start;
    const compG = this.componentsOf(Src) ?? [];
    const steps: Proof[] = [derived.proof];
    // 2. The points of the table: the ends of S, of D, of Src_∂f, the junctions of pieces.
    const points: Term[] = [];
    const add = async (t: Term | null) => {
      if (!t || isInf(t)) return;
      for (const p of points) if ((await this.order(p, t)) === 0) return;
      points.push(t);
    };
    for (const r of [...compS, ...compD, ...compG]) { await add(r.lo.value); await add(r.hi.value); }
    for (const lambda of [fn, g]) {
      const rule = partsOf(lambda).body;
      if (rule.t !== 'op' || rule.op !== 'pieces') continue;
      const regions = await this.pieceSets(this.pieceConditions(rule.args).map((p) => p.condition), x);
      for (const reg of regions) for (const r of (reg && this.componentsOf(reg)) ?? []) { await add(r.lo.value); await add(r.hi.value); }
    }
    // Only the points of S's closure matter: ends of S and points inside.
    const kept: Term[] = [];
    for (const p of points) if (await this.inClosure(compS, p)) kept.push(p);
    const sorted = await this.sortedPoints(kept, shown);
    const lowInf = compS[0].lo.value === null;
    const highInf = compS[compS.length - 1].hi.value === null;
    let cols: Col[] = [
      ...(lowInf ? [blank({ at: null, inf: -1 })] : []),
      ...sorted.map((p) => blank({ at: p, inf: 0 })),
      ...(highInf ? [blank({ at: null, inf: 1 })] : []),
    ];
    // 3. Each interval between two points: in D, outside D, outside S.
    let spans: Sp[] = [];
    for (let i = 0; i + 1 < cols.length; i++) {
      const m = between(cols[i], cols[i + 1]);
      const kind = !(await this.inComponents(compS, m)) ? 'outside' : (await this.inComponents(compD, m)) ? 'defined' : 'undefined';
      spans.push({ kind, sign: 0 });
    }
    // 4. In D: the zeros of ∂f, then its sign on each interval they leave.
    const derivativeAt = await this.ruleNearOf(g, x);
    const nextCols: Col[] = [cols[0]];
    const nextSpans: Sp[] = [];
    const notes: string[] = [];
    for (let i = 0; i < spans.length; i++) {
      const s = spans[i];
      if (s.kind !== 'defined') { nextSpans.push(s); nextCols.push(cols[i + 1]); continue; }
      const m = between(cols[i], cols[i + 1]);
      const rule = await derivativeAt(m);
      let zeros: Awaited<ReturnType<typeof this.zerosOn>>;
      try {
        zeros = await this.zerosOn(rule, x, cols[i], cols[i + 1], name, steps);
      } catch (e) {
        if (!(e instanceof UnboundedTable) || !e.zeros) throw e;
        // Infinitely many zeros where ∂f keeps one sign (1 + cos(x)): one arrow.
        const sign = await this.oneSign(rule, x, e.zeros, name, steps);
        if (!sign) throw e;
        nextSpans.push({ kind: 'defined', sign });
        nextCols.push(cols[i + 1]);
        notes.push(`∂${name} vanishes on ${show(e.zeros)} without changing sign: ${name} is strictly ${sign > 0 ? 'increasing' : 'decreasing'} on ${spanText(cols[i], cols[i + 1])}.`);
        continue;
      }
      if (zeros === 'all') {
        nextSpans.push({ kind: 'defined', sign: 0 });
        nextCols.push(cols[i + 1]);
        steps.push(note(`∂${name} = 0 on ${spanText(cols[i], cols[i + 1])}`, `${name} is constant there`));
        continue;
      }
      const inner = zeros.roots.map((z) => ({ ...blank({ at: z, inf: 0 }), derivative: '0' as const, approx: zeros.approxRoots.has(key(z)) }));
      const bounds = [cols[i], ...inner, cols[i + 1]];
      for (let k = 0; k + 1 < bounds.length; k++) {
        const t = between(bounds[k], bounds[k + 1]);
        const v = await this.simplifiedNumber(fold(replaceX(toSym(rule, x), x, t)));
        const sign = await this.order(v, ZERO);
        if (sign === null || sign === 0) fail(`the sign of ∂${name} at ${show(t)} could not be decided (∂${name}(${show(t)}) = ${show(v)})`);
        nextSpans.push({ kind: 'defined', sign: sign as 1 | -1 });
        steps.push(note(`∂${name} ${sign! > 0 ? '> 0' : '< 0'} on ${spanText(bounds[k], bounds[k + 1])}`, `∂${name}(${show(t)}) = ${show(v)}; ∂${name} is continuous there and does not vanish: its sign does not change (intermediate value theorem)`));
        nextCols.push(bounds[k + 1]);
      }
    }
    cols = nextCols;
    spans = nextSpans;
    // 5. At each point: f's value, ∂f's, the limits on the sides in D.
    const ruleNear = await this.ruleNearOf(fn, x);
    for (let i = 0; i < cols.length; i++) {
      const c = cols[i];
      const leftIn = i > 0 && spans[i - 1].kind === 'defined';
      const rightIn = i < spans.length && spans[i].kind === 'defined';
      const interior = i > 0 && i < cols.length - 1;
      if (c.inf) {
        const side = leftIn || rightIn;
        if (side) {
          const r = await this.limitAt(st, D, c, 0, ruleNear);
          steps.push(r.proof);
          if (c.inf > 0) c.left = r.value; else c.right = r.value;
        }
        continue;
      }
      const at = c.at!;
      c.inS = await this.inComponents(compS, at);
      c.inD = await this.inComponents(compD, at);
      if (c.inD) {
        c.value = await this.valueOf(fn, at);
        // At a zero found by nsolve, f's value is known only approximately: shown as a decimal.
        if (c.approx) c.value = await approximateNumber(c.value, 10).catch(() => c.value!);
        const differentiable = await this.inComponents(compG, at) || (compG.length === 0 ? false : await this.isAcceptedPoint(Src, at));
        if (c.derivative !== '0') {
          if (!differentiable) c.derivative = '‖';
          else if ((await this.order(await this.simplifiedNumber(fold(replaceX(toSym(await derivativeAt(at), x), x, at))), ZERO)) === 0) c.derivative = '0';
        }
        // Differentiable at c: continuous, the limits are f(c).
        if (differentiable) {
          if (leftIn) c.left = { kind: 'finite', v: c.value, approach: 0 };
          if (rightIn) c.right = { kind: 'finite', v: c.value, approach: 0 };
          continue;
        }
      } else if (interior || c.inS) {
        c.derivative = '‖';
      }
      for (const s of [-1, 1] as const) {
        if (!(s < 0 ? leftIn : rightIn)) continue;
        const r = await this.limitAt(st, D, c, s, ruleNear);
        steps.push(r.proof);
        if (s < 0) c.left = r.value; else c.right = r.value;
      }
    }
    for (const c of cols) {
      c.contL = await this.continuous(c, c.left);
      c.contR = await this.continuous(c, c.right);
    }
    // 6. A point that only cuts an interval where f goes the same way: left out.
    for (let i = cols.length - 2; i >= 1; i--) {
      const c = cols[i];
      const [l, r] = [spans[i - 1], spans[i]];
      const flat = l.sign === 0 && r.sign === 0;
      if (c.inf || !c.inD || (c.derivative !== '' && !flat) || l.kind !== 'defined' || r.kind !== 'defined' || l.sign !== r.sign || (l.sign === 0 && !flat)) continue;
      if (!c.contL || !c.contR) continue;
      cols.splice(i, 1);
      spans.splice(i, 1);
    }
    // 6'. The zeros of f inside an interval where it is monotone: a point of the table, 0 on the arrow.
    await this.insertZeros(st, cols, spans, steps);
    // 7. The image, from the values at the ends of each interval.
    const ends: { lo: Bound; hi: Bound; span?: number }[] = [];
    let known = true;
    for (let i = 0; i < spans.length; i++) {
      if (spans[i].kind !== 'defined') continue;
      const a = await this.boundAt(cols[i], 1, x);
      const b = await this.boundAt(cols[i + 1], -1, x);
      if (!a || !b) { known = false; continue; }
      const s = spans[i].sign;
      if (s === 0) {
        // Constant on the interval: its value, reached everywhere there.
        const value = await this.valueOf(fn, between(cols[i], cols[i + 1]));
        const v: Bound = { v: value, inf: 0, reached: true, where: [`every ${x} ∈ ${show(this.spanSet(cols[i], cols[i + 1]))}`], cover: [cols[i], cols[i + 1]] };
        ends.push({ lo: v, hi: v });
        continue;
      }
      ends.push(s > 0 ? { lo: a, hi: b, span: i } : { lo: b, hi: a, span: i });
    }
    for (let i = 0; i < cols.length; i++) {
      const c = cols[i];
      // A value at a jump is a piece of the image of its own only when no interval next to it reaches it.
      const leftIn = i > 0 && spans[i - 1].kind === 'defined';
      const rightIn = i < spans.length && spans[i].kind === 'defined';
      if (!c.value || (leftIn && await this.continuous(c, c.left)) || (rightIn && await this.continuous(c, c.right))) continue;
      const v: Bound = { v: c.value, inf: 0, reached: true, where: [`${st.x} = ${show(c.at!)}`] };
      ends.push({ lo: v, hi: v });
    }
    let image: Term | null = null;
    if (known && ends.length) {
      image = await this.unionOfPieces(ends);
      steps.push(note(`Im_${name} = ${show(image)}`, `on each interval of the table, ${name} is continuous and monotone: it takes every value between those at the ends, and only these`));
    }
    const proof = note(`Table of variations of ${st.definition}`, `sign of ∂${name}, values and limits at the points of the table`, steps);
    const { text: signs, signs: fSigns } = await this.signsOf(st, cols, spans);
    return { st, cols, spans, image, ends, proof, notes, period: null, D, signs, fSigns };
  }

  /** The table written: its heading, its rows, its extrema. */
  private written(b: Built): VariationTable {
    const { st, cols, spans } = b;
    const arrow = (s: Sp | undefined): Span['arrow'] | null => (!s ? null : s.kind === 'undefined' ? 'undefined' : s.kind === 'outside' ? 'outside' : s.sign > 0 ? 'up' : s.sign < 0 ? 'down' : 'flat');
    const columns: Column[] = cols.map((c, i) => {
      const L = arrow(spans[i - 1]);
      const Rt = arrow(spans[i]);
      const l = L && ['up', 'down', 'flat'].includes(L) ? L : null;
      const r = Rt && ['up', 'down', 'flat'].includes(Rt) ? Rt : null;
      const label = c.inf ? (c.inf > 0 ? '+∞' : '-∞') : `${c.approx ? '≈ ' : ''}${show(c.shownAt ?? c.at!)}`;
      const leftPos = (a: string): Cell['pos'] => (a === 'up' ? 'top' : a === 'down' ? 'bottom' : 'middle');
      const rightPos = (a: string): Cell['pos'] => (a === 'up' ? 'bottom' : a === 'down' ? 'top' : 'middle');
      const text = (v: Value | null): string => (!v ? '' : v.kind === 'finite' ? show(v.v) : v.kind === 'inf' ? (v.sign > 0 ? '+∞' : '-∞') : 'no limit');
      const interior = i > 0 && i < cols.length - 1;
      const jump = c.value !== null && (!c.contL || !c.contR);
      const col: Column = { label, derivative: c.derivative, excluded: !c.inD && (interior || c.inS) && !c.inf };
      if (col.excluded || jump) {
        if (l) col.left = { text: text(c.left), pos: leftPos(l) };
        if (r) col.right = { text: text(c.right), pos: rightPos(r) };
        if (jump) col.value = { text: show(c.value!), pos: 'middle' };
        return col;
      }
      const shown = c.value ? `${c.approx && !c.zero ? '≈ ' : ''}${show(c.value)}` : text(c.inf > 0 || (!r && l) ? c.left : c.right);
      const pos: Cell['pos'] = l && r
        ? (l === 'up' && r === 'down' ? 'top' : l === 'down' && r === 'up' ? 'bottom' : l === 'flat' ? rightPos(r) : r === 'flat' ? leftPos(l) : 'middle')
        : l ? leftPos(l) : r ? rightPos(r) : 'middle';
      if (shown) col.value = { text: shown, pos };
      return col;
    });
    const out: Span[] = spans.map((s) => ({ sign: s.kind !== 'defined' ? '' : s.sign > 0 ? '+' : s.sign < 0 ? '−' : '0', arrow: arrow(s)! }));
    const t: VariationTable = { heading: b.st.heading, x: st.x, derivativeName: `∂${st.name}`, name: st.name, columns, spans: out, extrema: [], justification: renderProof(b.proof) };
    return t;
  }

  // ---------------------------------------------------------------- extrema

  /** The sentences under the table: local extrema, then the global ones. */
  private async extremaOf(b: Built): Promise<string[]> {
    const { st, cols, spans } = b;
    const local: string[] = [];
    for (let i = 1; i < cols.length - 1; i++) {
      const c = cols[i];
      const [l, r] = [spans[i - 1], spans[i]];
      if (!c.value || l.kind !== 'defined' || r.kind !== 'defined' || l.sign === 0 || r.sign === 0 || l.sign === r.sign) continue;
      if (!(await this.continuous(c, c.left)) || !(await this.continuous(c, c.right))) continue;
      local.push(await this.localText(b, l.sign > 0, c));
    }
    // Periodic: the end of the period is a point like the others, between the last interval and the first.
    if (b.period && cols.length > 1) {
      const [first, last] = [spans[0], spans[spans.length - 1]];
      const end = cols[cols.length - 1];
      if (end.value && first.kind === 'defined' && last.kind === 'defined' && first.sign && last.sign && first.sign !== last.sign && end.contL) {
        local.push(await this.localText(b, last.sign > 0, end));
      }
    }
    const out: string[] = [];
    if (local.length) out.push(`${capitalized(local.join('; '))}.`);
    const max = await this.extremumOf(b, true);
    const min = await this.extremumOf(b, false);
    const n = st.name;
    if (!max.value && !min.value && b.image) out.push(`No maximum and no minimum: Im_${n} = ${show(b.image)} (${[max.reason, min.reason].filter((r) => r).join(', ')}).`);
    else {
      const v = (e: { value: Term | null; approx?: boolean }) => `${e.approx ? '≈ ' : ''}${show(e.value!)}`;
      out.push(max.value ? `Maximum of ${n}: ${v(max)}, at ${max.where}.` : `No maximum: ${max.why}.`);
      out.push(min.value ? `Minimum of ${n}: ${v(min)}, at ${min.where}.` : `No minimum: ${min.why}.`);
    }
    return out;
  }

  private async localText(b: Built, isMax: boolean, c: Col): Promise<string> {
    const at = c.approx ? '≈ ' : '';
    if (b.period) return `local ${isMax ? 'maxima' : 'minima'} ${at}${show(c.value!)} at ${await this.familyText(b, c.at!, c.approx)}`;
    return `local ${isMax ? 'maximum' : 'minimum'} ${at}${show(c.value!)} at ${b.st.x} ${c.approx ? '≈' : '='} ${show(c.shownAt ?? c.at!)}`;
  }

  /** x ∈ 2πℤ + π; for a decimal value, x ≈ 2.506725782 (mod 2·π). */
  private async familyText(b: Built, c: Term, approx: boolean): Promise<string> {
    if (b.decimals) {
      // The family from the exact point, its shift then written as a decimal: 2πℤ + 3.14 for π.
      const exact = await this.family(c, b.period!, approx) as Extract<Term, { t: 'op' }>;
      const shift = exact.args[2];
      const decimal = shift.t === 'num' && !('decimals' in shift) && shift.q <= 1000n ? shift : await approximateNumber(shift, b.decimals).catch(() => shift);
      return `${b.st.x} ∈ ${show(op('affset', exact.args[0], exact.args[1], decimal))}`;
    }
    const f = await this.family(c, b.period!, approx);
    if (!approx) return `${b.st.x} ∈ ${show(f)}`;
    return `${b.st.x} ≈ ${show((f as Extract<Term, { t: 'op' }>).args[2])} (mod ${show(b.period!)})`;
  }

  /** c + Tℤ, with c taken in [0, T[: 2πℤ for 0, 2πℤ + π for -π and for π. */
  private async family(c: Term, T: Term, approx = false): Promise<Term> {
    let r = c;
    if ((await this.order(r, ZERO)) === -1) {
      r = fold(op('add', r, T));
      r = approx ? await approximateNumber(r, 10).catch(() => r) : await this.simplifiedNumber(r);
    }
    if ((await this.order(r, T)) === 0) r = ZERO;
    return op('affset', { t: 'set', name: 'Z' }, T, r);
  }

  /** The maximum (or minimum) of the image, where it is reached; or why there is none. */
  private async extremumOf(b: Built, isMax: boolean): Promise<{ value: Term | null; where: string; why: string; reason: string; approx?: boolean; best?: Bound }> {
    const n = b.st.name;
    if (!b.image) return { value: null, where: '', why: `Im_${n} could not be computed (a limit does not exist)`, reason: '' };
    const bounds = b.ends.map((e) => (isMax ? e.hi : e.lo));
    // The best bound: +∞ (−∞) first, then the largest (smallest) number.
    let best: Bound | null = null;
    for (const bd of bounds) {
      if (!best) { best = bd; continue; }
      const o = await this.orderBounds(bd, best);
      if (o === null) return { value: null, where: '', why: `the values ${boundText(bd)} and ${boundText(best)} could not be compared`, reason: '' };
      if (isMax ? o > 0 : o < 0) best = bd;
    }
    const same: Bound[] = [];
    for (const bd of bounds) if ((await this.orderBounds(bd, best!)) === 0) same.push(bd);
    // A point at the end of an interval where f is constant is said with the interval.
    const covers = same.filter((s) => s.cover).map((s) => s.cover!);
    const covered = (t: Term) => covers.some(([a, b]) => [a, b].some((c) => !c.inf && key(c.at!) === key(t)));
    const reached = same.filter((s) => s.reached && !(s.at && covered(s.at)));
    if (reached.length) {
      if (b.period) {
        // The points of one period stand for their families: -π and π are one family.
        const texts: string[] = [];
        for (const s of reached) {
          if (!s.at) continue;
          const t = await this.familyText(b, s.at, !!s.approx);
          if (!texts.includes(t)) texts.push(t);
        }
        if (texts.length) return { value: best!.v!, where: texts.join(' and '), why: '', reason: '', approx: reached.some((s) => s.approx) };
      }
      const where = [...new Set(reached.flatMap((s) => s.where))];
      return { value: best!.v!, where: where.join(' and '), why: '', reason: '', approx: reached.some((s) => s.approx) };
    }
    const at = [...new Set(same.flatMap((s) => s.where))].join(' and ');
    const word = isMax ? 'sup' : 'inf';
    const reason = best!.inf ? `${n} → ${best!.inf > 0 ? '+∞' : '-∞'} ${at}` : `${n} → ${show(best!.v!)} ${at}`;
    const why = best!.inf
      ? `Im_${n} = ${show(b.image)} is not bounded ${isMax ? 'above' : 'below'} (${reason})`
      : `Im_${n} = ${show(b.image)}: its ${word} ${show(best!.v!)} is not reached (${reason})`;
    return { value: null, where: '', why, reason, best: best! };
  }

  // ---------------------------------------------------------------- helpers

  /** The closed interval between two points of the table, ends in D included: where f is constant. */
  private spanSet(a: Col, b: Col): Term {
    const lo = a.inf ? MINUS_INF : a.at!;
    const hi = b.inf ? PLUS_INF : b.at!;
    if (a.inf && b.inf) return R;
    return op(`i${!a.inf && a.inD && a.contR ? 'c' : 'o'}${!b.inf && b.inD && b.contL ? 'c' : 'o'}`, lo, hi);
  }

  /** The union of the pieces of the image, merged where they overlap or touch. */
  private async unionOfPieces(ends: { lo: Bound; hi: Bound }[]): Promise<Term> {
    const pieces = ends.map((e) => ({ lo: { ...e.lo }, hi: { ...e.hi } }));
    // In order of their lower ends.
    for (let i = 1; i < pieces.length; i++) {
      for (let j = i; j > 0; j--) {
        const o = await this.orderBounds(pieces[j - 1].lo, pieces[j].lo);
        if (o === null || o <= 0) break;
        [pieces[j - 1], pieces[j]] = [pieces[j], pieces[j - 1]];
      }
    }
    const out: { lo: Bound; hi: Bound }[] = [];
    for (const p of pieces) {
      const last = out[out.length - 1];
      if (last) {
        const o = await this.orderBounds(p.lo, last.hi);
        // Overlapping, or touching at a value one of them reaches.
        if (o !== null && (o < 0 || (o === 0 && (p.lo.reached || last.hi.reached)))) {
          const h = await this.orderBounds(p.hi, last.hi);
          if (h !== null && (h > 0 || (h === 0 && p.hi.reached))) last.hi = p.hi;
          continue;
        }
      }
      out.push(p);
    }
    return this.normalized(out.map(boundsSet).reduce((a, b) => op('union', a, b)));
  }

  /** A set as its intervals in order, disjoint; null if it is not such a union. */
  private componentsOf(S: Term): Range[] | null {
    const n = this.normalized(S);
    // ℝ ∩ A is A; A ∩ B, two unions of intervals: their pieces two by two.
    if (n.t === 'op' && n.op === 'inter') {
      const [a, b] = n.args.map((t) => this.componentsOf(t));
      if (!a || !b) return null;
      const out: Range[] = [];
      for (const p of a) for (const q of b) {
        const r = intersectRanges(p, q);
        if (r === undefined) return null;
        if (r) out.push(r);
      }
      return out;
    }
    let ranges = this.rangesOf(n);
    // A ∖ (aℤ + b), A bounded: the points of the lattice in A taken out.
    if (!ranges && n.t === 'op' && n.op === 'setminus' && n.args[1].t === 'op' && n.args[1].op === 'affset') {
      const base = this.componentsOf(n.args[0]);
      if (!base || base.some((r) => r.lo.value === null || r.hi.value === null)) return null;
      const points: Term[] = [];
      for (const r of base) {
        const inside = latticePointsIn(intervalTerm(r), n.args[1]);
        if (!inside) return null;
        points.push(...inside);
      }
      return points.length ? this.componentsOf(op('setminus', unionOfRanges(base), op('finite', ...points))) : base;
    }
    if (!ranges && n.t === 'op' && n.op === 'setminus' && n.args[1].t === 'op' && n.args[1].op === 'finite') {
      const base = this.componentsOf(n.args[0]);
      if (!base) return null;
      ranges = base;
      for (const p of n.args[1].args) {
        const next: Range[] = [];
        for (const r of ranges) {
          const lo = r.lo.value ? compareByBounds(r.lo.value, p) : -1;
          const hi = r.hi.value ? compareByBounds(r.hi.value, p) : 1;
          if (lo === null || hi === null) return null;
          if (lo < 0 && hi > 0) next.push({ lo: r.lo, hi: { value: p, closed: false } }, { lo: { value: p, closed: false }, hi: r.hi });
          else if (lo === 0) next.push({ lo: { ...r.lo, closed: false }, hi: r.hi });
          else if (hi === 0) next.push({ lo: r.lo, hi: { ...r.hi, closed: false } });
          else next.push(r);
        }
        ranges = next;
      }
    }
    if (!ranges) return null;
    const sorted = [...ranges].sort((a, b) => (a.lo.value === null ? -1 : b.lo.value === null ? 1 : compareByBounds(a.lo.value, b.lo.value) ?? 0));
    return sorted;
  }

  private async inComponents(comps: Range[], t: Term): Promise<boolean> {
    for (const r of comps) {
      const lo = r.lo.value ? await this.order(t, r.lo.value) : 1;
      const hi = r.hi.value ? await this.order(t, r.hi.value) : -1;
      if (lo === null || hi === null) continue;
      if ((lo > 0 || (lo === 0 && r.lo.closed)) && (hi < 0 || (hi === 0 && r.hi.closed))) return true;
    }
    return false;
  }

  /** A ⊆ B by their intervals: each interval of A inside one of B. */
  private async rangesWithin(A: Term, B: Term): Promise<boolean> {
    // B = B₀ ∖ (aℤ + b) (tan): A ⊆ B₀ and no point of the lattice in A.
    if (B.t === 'op' && B.op === 'setminus' && B.args[1].t === 'op' && B.args[1].op === 'affset') {
      const parts = this.componentsOf(A);
      if (!parts || !(await this.rangesWithin(A, B.args[0]))) return false;
      return parts.every((r) => latticePointsIn(intervalTerm(r), B.args[1])?.length === 0);
    }
    if (B.t === 'set' && B.name === 'R') return !!this.componentsOf(A);
    const [a, b] = [this.componentsOf(A), this.componentsOf(B)];
    if (!a || !b || !a.length) return false;
    for (const p of a) {
      let inside = false;
      for (const q of b) {
        const r = intersectRanges(p, q);
        if (r && endsEqual(r.lo, p.lo) && endsEqual(r.hi, p.hi)) { inside = true; break; }
      }
      if (!inside) return false;
    }
    return true;
  }

  /** t ∈ S, by the intervals of S when it has them (exact comparisons), else decided. */
  private async member(t: Term, S: Term): Promise<boolean> {
    const comps = this.componentsOf(S);
    if (comps) return this.inComponents(comps, t);
    return (await this.decideExpanded(op('in', t, S))).value === 'True';
  }

  private async inClosure(comps: Range[], t: Term): Promise<boolean> {
    for (const r of comps) {
      const lo = r.lo.value ? await this.order(t, r.lo.value) : 1;
      const hi = r.hi.value ? await this.order(t, r.hi.value) : -1;
      if (lo !== null && hi !== null && lo >= 0 && hi <= 0) return true;
    }
    return false;
  }

  /** Whether c is one of the isolated points where ∂f was found by the rate ({c} in Src_∂f). */
  private async isAcceptedPoint(Src: Term, c: Term): Promise<boolean> {
    return (await this.decideExpanded(op('in', c, Src))).value === 'True';
  }

  private async sortedPoints(points: Term[], shown: string): Promise<Term[]> {
    const out = [...points];
    for (let i = 1; i < out.length; i++) {
      for (let j = i; j > 0; j--) {
        const o = await this.order(out[j - 1], out[j]);
        if (o === null) throw new S4MError(`${shown}: ${show(out[j - 1])} and ${show(out[j])} could not be ordered`);
        if (o <= 0) break;
        [out[j - 1], out[j]] = [out[j], out[j - 1]];
      }
    }
    return out;
  }

  /** a < b, a = b, a > b for two closed numbers, limits or ±∞; null if undecided. */
  protected async order(a: Value | Term | null, b: Value | Term | null): Promise<number | null> {
    const asTerm = (v: Value | Term | null): Term | null => {
      if (!v) return null;
      if ('kind' in v) return v.kind === 'finite' ? v.v : v.kind === 'inf' ? (v.sign > 0 ? PLUS_INF : MINUS_INF) : null;
      return v;
    };
    const [x, y] = [asTerm(a), asTerm(b)];
    if (!x || !y) return null;
    const [ix, iy] = [isInf(x), isInf(y)];
    if (ix || iy) return Math.sign(ix - iy) || (ix ? 0 : -iy);
    if (key(x) === key(y)) return 0;
    const c = compareByBounds(x, y);
    if (c !== null && c !== 0) return c;
    const eq = await this.decideExpanded(op('eq', x, y));
    if (eq.value === 'True') return 0;
    if (c === 0) return null;
    const lt = await this.decideExpanded(op('lt', x, y));
    return lt.value === 'True' ? -1 : lt.value === 'False' ? 1 : null;
  }

  private async orderBounds(a: Bound, b: Bound): Promise<number | null> {
    if (a.inf || b.inf) return Math.sign(a.inf - b.inf);
    return this.order(a.v, b.v);
  }

  /** f is continuous at c from a side: the limit there is f(c). */
  private async continuous(c: Col, v: Value | null): Promise<boolean> {
    if (!v || !c.value) return true;
    return v.kind === 'finite' && (await this.order(v.v, c.value)) === 0;
  }

  /** The end of a piece of the image at a point, seen from one side: f(c) if continuous, else the limit. */
  private async boundAt(c: Col, side: -1 | 1, x: string): Promise<Bound | null> {
    const v = side > 0 ? c.right : c.left;
    const at = c.inf ? `at ${c.inf > 0 ? '+∞' : '-∞'}` : `at ${show(c.at!)}${side > 0 ? '⁺' : '⁻'}`;
    if (c.value && (await this.continuous(c, v))) return { v: c.value, inf: 0, reached: true, where: [`${x} ${c.approx ? '≈' : '='} ${show(c.at!)}`], at: c.at!, approx: c.approx };
    if (!v || v.kind === 'none' || v.kind === 'bounded') return null;
    if (v.kind === 'inf') return { v: null, inf: v.sign > 0 ? 1 : -1, reached: false, where: [at] };
    return { v: v.v, inf: 0, reached: false, where: [at] };
  }

  /** The rule that applies near a point (the piece whose set holds it), as an expression in x. */
  private async ruleNearOf(f: Lambda, x: string): Promise<(t: Term) => Promise<Term>> {
    const { body } = partsOf(f);
    if (body.t !== 'op' || body.op !== 'pieces') return async () => body;
    const pieces = this.pieceConditions(body.args);
    const sets = await this.pieceSets(pieces.map((p) => p.condition), x);
    return async (t: Term) => {
      for (let i = 0; i < pieces.length; i++) {
        if (sets[i] && (await this.member(t, sets[i]!))) return pieces[i].rule;
      }
      throw new S4MError(`${show(f)}: no piece applies at ${show(t)}`);
    };
  }

  /** The limit of the function studied at a point (side 0 at ±∞), with its justification. */
  private async limitAt(st: Studied, D: Term, c: Col, side: -1 | 0 | 1, ruleNear: (t: Term) => Promise<Term>): Promise<{ value: Value; proof: Proof }> {
    const point = c.inf ? (c.inf > 0 ? PLUS_INF : MINUS_INF) : c.at!;
    const shown = op('limf', { t: 'sym', name: st.name }, point, { t: 'num', p: BigInt(side), q: 1n });
    // The rule on the side looked at: the piece holding a point next to c.
    const near = c.inf ? (c.inf > 0 ? op('add', ONE, ONE) : op('neg', ONE)) : c.at!;
    const probe = async (s: -1 | 1): Promise<Term> => {
      if (c.inf) {
        // Far away: try growing points until one is in a piece (a piece reaching ±∞).
        for (const k of [10n ** 6n, 10n ** 12n]) {
          try { return toSym(await ruleNear({ t: 'num', p: BigInt(c.inf) * k, q: 1n }), st.x); } catch { /* next */ }
        }
        return toSym(await ruleNear(near), st.x);
      }
      const step: Term = { t: 'num', p: BigInt(s), q: 10n ** 9n };
      return toSym(await ruleNear(fold(op('add', c.at!, step))), st.x);
    };
    const rules = { left: c.inf < 0 ? null : await probe(-1).catch(() => null), right: c.inf > 0 ? null : await probe(1).catch(() => null) };
    const body = (rules.right ?? rules.left)!;
    try {
      return await this.limitOn(body, st.x, D, point, { t: 'num', p: BigInt(side), q: 1n }, shown, (s) => (s < 0 ? rules.left ?? body : rules.right ?? body));
    } catch (e) {
      if (!(e instanceof S4MError)) throw e;
      return { value: { kind: 'none', why: e.message }, proof: note(`${show(shown)}: not computed`, e.message) };
    }
  }

  /** The zeros of ∂f between two points of the table: exact, else certified; 'all' when ∂f is 0 there. */
  private async zerosOn(rule: Term, x: string, a: Point, b: Point, name: string, steps: Proof[]): Promise<{ roots: Term[]; approx: boolean; approxRoots: Set<string> } | 'all'> {
    const e = toSym(rule, x);
    if (!symbolsOf2(e, x)) {
      const o = await this.order(await this.simplifiedNumber(fold(e)), ZERO);
      return o === 0 ? 'all' : { roots: [], approx: false, approxRoots: new Set<string>() };
    }
    const saved = this.kb.clone();
    let fresh = `${x}_`;
    while (this.kb.symbols.has(fresh)) fresh += '_';
    const lo = a.inf ? MINUS_INF : a.at!;
    const hi = b.inf ? PLUS_INF : b.at!;
    const interval = op('ioo', lo, hi);
    const where = lo === MINUS_INF && hi === PLUS_INF ? R : this.normalized(interval);
    const shown = `∂${name}(${x}) = 0 on ${show(where)}`;
    // The factors that may vanish: exp(u) never does, √u and |u| where u does, u^p (p > 0) where u does.
    // Giac's factored form, unless it brings functions of its own (tan for sin and cos: new points of non-definition).
    const fns = (t: Term, out = new Set<string>()): Set<string> => { if (t.t === 'op') { if (t.op.startsWith('fn:')) out.add(t.op); t.args.forEach((u) => fns(u, out)); } return out; };
    const candidate = await factoredExpression(e);
    const factored = candidate && [...fns(candidate)].every((f) => fns(e).has(f)) ? candidate : e;
    const { vanishing, dropped } = factorsOf(factored);
    const reason = dropped.length ? `; ${dropped.map(show).join(', ')} ${dropped.length > 1 ? 'do' : 'does'} not vanish` : '';
    // The factored form is said when it sets factors aside (exp); a polynomial's factors are in solve's proof.
    const factorText = !dropped.length || key(factored) === key(e) ? '' : `${show(e)} = ${show(factored)}${reason}`;
    if (!vanishing.length) {
      steps.push(note(`${shown}: ∅`, factorText || `${show(e)} does not vanish`));
      return { roots: [], approx: false, approxRoots: new Set() };
    }
    try {
      this.declare(fresh, 'generic', null, null);
      await this.hypothesis(op('in', { t: 'sym', name: fresh }, interval));
      let approx = false;
      const roots: Term[] = [];
      const approxRoots = new Set<string>();
      const children: Proof[] = [];
      for (const u of vanishing) {
        const prop = op('eq', replaceX(u, x, { t: 'sym', name: fresh }), ZERO);
        // A factor of constant sign there (1 + 1/(2·√x) > 0 for x > 0): no zero, by the sign rules.
        const factor = replaceX(u, x, { t: 'sym', name: fresh });
        const positive = await this.decideExpanded(op('gt', factor, ZERO)).catch(() => null);
        const negative = positive?.value === 'True' ? null : await this.decideExpanded(op('lt', factor, ZERO)).catch(() => null);
        const signed = positive?.value === 'True' ? positive : negative?.value === 'True' ? negative : null;
        if (signed) {
          children.push(renamed(signed.proof!, fresh, x));
          continue;
        }
        let found;
        let factorApprox = false;
        try {
          found = await this.solutions(prop, fresh);
        } catch {
          try {
            found = await this.solutions(prop, fresh, false, 10);
            approx = true;
            factorApprox = true;
          } catch (err) {
            const why = (err instanceof Error ? err.message : String(err)).split(fresh).join(x);
            const unbounded = !!(a.inf || b.inf);
            if (unbounded) throw new UnboundedTable(`the zeros of ∂${name} on ${show(where)} could not be found exactly, and nsolve needs a bounded interval`, null);
            throw new S4MError(`the zeros of ∂${name} on ${show(where)} could not be found: ${why}`);
          }
        }
        children.push(renamed(found.proof, fresh, x));
        const set = found.set;
        if (set.t === 'op' && set.op === 'finite') {
          for (const r of set.args) {
            if ((await Promise.all(roots.map((q) => this.order(q, r)))).includes(0)) continue;
            roots.push(r);
            if (factorApprox) approxRoots.add(key(r));
          }
          continue;
        }
        if (key(this.normalized(op('setminus', interval, set))) === key(op('finite'))) {
          steps.push(note(`${shown}: ${show(where)}`, factorText || 'Zeros of the derivative, by solve', children));
          return 'all';
        }
        throw new UnboundedTable(`∂${name} vanishes on ${show(set)}, at infinitely many points: the table would never end`, set);
      }
      const sorted = await this.sortedPoints(roots, shown);
      const label = `${approx ? 'Zeros certified by nsolve (no exact solution found)' : 'Zeros of the derivative, by solve'}${factorText ? `: ${factorText}` : ''}`;
      steps.push(note(`${shown}: ${show(op('finite', ...sorted))}`, label, children));
      return { roots: sorted, approx, approxRoots };
    } finally {
      this.kb.restore(saved);
    }
  }
}

// ------------------------------------------------------------------ small helpers

/** p ∩ q for two intervals: null if empty, undefined if their ends cannot be compared. */
function intersectRanges(p: Range, q: Range): Range | null | undefined {
  const cmpEnd = (a: Term | null, b: Term | null, side: -1 | 1): number | null => {
    if (a === null && b === null) return 0;
    if (a === null) return side;
    if (b === null) return -side;
    return compareByBounds(a, b);
  };
  const lo = cmpEnd(p.lo.value, q.lo.value, -1);
  const hi = cmpEnd(p.hi.value, q.hi.value, 1);
  if (lo === null || hi === null) return undefined;
  const L = lo > 0 ? p.lo : lo < 0 ? q.lo : { ...p.lo, closed: p.lo.closed && q.lo.closed };
  const H = hi < 0 ? p.hi : hi > 0 ? q.hi : { ...p.hi, closed: p.hi.closed && q.hi.closed };
  if (L.value && H.value) {
    const c = compareByBounds(L.value, H.value);
    if (c === null) return undefined;
    if (c > 0 || (c === 0 && !(L.closed && H.closed))) return null;
  }
  return { lo: L, hi: H };
}

/** The factors of a product that may vanish, and those that never do (exp, nonzero constants). */
function factorsOf(t: Term): { vanishing: Term[]; dropped: Term[] } {
  const vanishing: Term[] = [];
  const dropped: Term[] = [];
  const closed = (u: Term): boolean => u.t === 'num' || (u.t === 'op' && ['pi', 'euler'].includes(u.op)) || (u.t === 'op' && u.args.every(closed) && !u.op.startsWith('fn:') && u.op !== 'pow');
  const walk = (u: Term): void => {
    if (u.t === 'num') return;
    if (u.t === 'op') {
      switch (u.op) {
        case 'mul': u.args.forEach(walk); return;
        case 'div': walk(u.args[0]); return; // the denominator does not vanish where ∂f is defined
        case 'neg': walk(u.args[0]); return;
        case 'fn:exp': dropped.push(u); return;
        case 'fn:sqrt': case 'fn:abs': walk(u.args[0]); return;
        case 'pow': {
          const [b, p] = u.args;
          if (b.t === 'op' && b.op === 'euler') { dropped.push(u); return; }
          if (p.t === 'num' && p.p > 0n) { walk(b); return; }
          if (p.t === 'num' && p.p < 0n) return;
          break;
        }
      }
      if (closed(u)) return;
    }
    vanishing.push(u);
  };
  walk(t);
  return { vanishing, dropped };
}

/** a·x + b written simply: x for 1·x, -x for -1·x, no + 0. */
function linear(a: Term, X: Term, b: Term | null): Term {
  const ax = a.t === 'num' && a.p === a.q ? X : a.t === 'num' && a.p === -a.q ? op('neg', X) : op('mul', a, X);
  if (!b) return ax;
  if (b.t === 'num' && b.p < 0n) return op('sub', ax, { ...b, p: -b.p });
  return op('add', ax, b);
}

/** A proof with an object renamed (the fresh object of a computation, back to the variable). */
function renamed(p: Proof, from: string, to: string): Proof {
  const term = (t: Term): Term => (t.t === 'sym' && t.name === from ? { t: 'sym', name: to } : t.t === 'op' ? { ...t, args: t.args.map(term) } : t);
  return { ...p, prop: term(p.prop), text: p.text?.split(from).join(to), label: p.label?.split(from).join(to), children: p.children.map((c) => renamed(c, from, to)) } as Proof;
}

function endsEqual(a: Range['lo'], b: Range['lo']): boolean {
  if (a.value === null || b.value === null) return a.value === b.value;
  return a.closed === b.closed && compareByBounds(a.value, b.value) === 0;
}

function unionOfRanges(rs: Range[]): Term {
  return rs.map(intervalTerm).reduce((a, b) => op('union', a, b));
}

/** The steps of the lattices a set is made of: π for πℤ, 2π for (2πℤ + π/6) ∪ (2πℤ + 5π/6). */
function latticeSteps(S: Term): Term[] {
  if (S.t !== 'op') return [];
  if (S.op === 'affset' && S.args[0].t === 'set' && S.args[0].name === 'Z') return [S.args[1]];
  if (S.op === 'periodic') return [S.args[1]];
  if (S.op === 'inter' || S.op === 'setminus') return latticeSteps(S.args[0]).length ? latticeSteps(S.args[0]) : latticeSteps(S.args[1]);
  if (S.op === 'union') {
    const steps = [...latticeSteps(S.args[0]), ...latticeSteps(S.args[1])];
    return steps.filter((s, i) => steps.findIndex((t) => key(t) === key(s)) === i);
  }
  return [];
}

/** r for r·π (r rational), null otherwise. */
function piMultiple(t: Term): { p: bigint; q: bigint } | null {
  if (t.t === 'op' && t.op === 'pi') return { p: 1n, q: 1n };
  if (t.t === 'op' && t.op === 'mul' && t.args.length === 2) {
    const [a, b] = t.args;
    if (a.t === 'num' && b.t === 'op' && b.op === 'pi') return { p: a.p, q: a.q };
    if (b.t === 'num' && a.t === 'op' && a.op === 'pi') return { p: b.p, q: b.q };
  }
  if (t.t === 'op' && t.op === 'div' && t.args[1].t === 'num') {
    const r = piMultiple(t.args[0]);
    return r ? { p: r.p * t.args[1].q, q: r.q * t.args[1].p } : null;
  }
  return null;
}

/**
 * Periods to try for a rule: for each sin(a·x + b), cos(a·x + b) (2π/|a|) and
 * tan(a·x + b) (π/|a|), the period and its half (cos², |sin| have half the
 * period), then the least common multiple of the periods; smallest first.
 */
async function periodCandidates(e: Term, x: string): Promise<Term[]> {
  const periods: { p: bigint; q: bigint }[] = [];
  const walk = async (u: Term): Promise<void> => {
    if (u.t !== 'op') return;
    for (const a of u.args) await walk(a);
    if (!['fn:sin', 'fn:cos', 'fn:tan'].includes(u.op)) return;
    const d = await derivativeOf(u.args[0], x).catch(() => null);
    if (!d || d.t !== 'num' || d.p === 0n) return;
    const a = { p: d.p < 0n ? -d.p : d.p, q: d.q };
    const k = u.op === 'fn:tan' ? 1n : 2n;
    periods.push({ p: k * a.q, q: a.p }); // kπ/|a|, as a multiple of π
  };
  await walk(e);
  if (!periods.length) return [];
  const reduce = (r: { p: bigint; q: bigint }) => { const g = gcdBig(r.p, r.q); return { p: r.p / g, q: r.q / g }; };
  const all = periods.map(reduce);
  const lcm = all.reduce((u, v) => reduce({ p: lcmBig(u.p, v.p), q: gcdBig(u.q, v.q) }));
  const candidates = [...all.flatMap((r) => [reduce({ p: r.p, q: r.q * 2n }), r]), lcm];
  const sorted = candidates
    .filter((r, i) => candidates.findIndex((s) => s.p === r.p && s.q === r.q) === i)
    .sort((u, v) => (u.p * v.q < v.p * u.q ? -1 : u.p * v.q > v.p * u.q ? 1 : 0));
  return sorted.map((r) => fold(op('mul', { t: 'num', p: r.p, q: r.q }, op('pi'))));
}

/** S + T = S: ℝ, or ℝ ∖ (aℤ + b) with T/a an integer (tan: ℝ ∖ (πℤ + π/2), T = π). */
function shiftInvariant(S: Term, T: Term): boolean {
  if (S.t === 'set' && S.name === 'R') return true;
  if (S.t === 'op' && S.op === 'setminus' && S.args[0].t === 'set' && S.args[0].name === 'R') {
    const L = S.args[1];
    if (L.t !== 'op' || L.op !== 'affset' || L.args[0].t !== 'set' || L.args[0].name !== 'Z') return false;
    const [t, a] = [piMultiple(T), piMultiple(L.args[1])];
    if (t && a) return (t.p * a.q) % (t.q * a.p) === 0n;
    const r = fold(op('div', T, L.args[1]));
    return r.t === 'num' && r.q === 1n;
  }
  return false;
}

function blank(p: Point): Col {
  return { ...p, inS: false, inD: false, value: null, left: null, right: null, derivative: '', approx: false, contL: true, contR: true };
}

function pointShown(c: Point): string {
  return c.inf ? (c.inf > 0 ? '+∞' : '-∞') : show(c.at!);
}

function spanText(a: Point, b: Point): string {
  return a.inf < 0 && b.inf > 0 ? 'ℝ' : `]${pointShown(a)}, ${pointShown(b)}[`;
}

/** A simple point strictly between two points of the table. */
function between(a: Point, b: Point): Term {
  if (a.inf && b.inf) return ZERO;
  if (a.inf) return simpleBelow(b.at!);
  if (b.inf) return simpleAbove(a.at!);
  return simpleBetween(a.at!, b.at!);
}

/** Two points a < c strictly inside ]a, b[, to show a variation. */
function testPoints(a: Point, b: Point): [Term, Term] {
  const m = between(a, b);
  const first = a.inf ? simpleBelow(m) : simpleBetween(a.at!, m);
  return [first, m];
}

function approxOf(t: Term): number | null {
  const v = compareByBounds(t, ZERO) === null ? null : numeric(t);
  return v;
}

function numeric(t: Term): number | null {
  if (t.t === 'num') return Number(t.p) / Number(t.q);
  // Bisection on the rationals with compareByBounds.
  let lo = -1e12, hi = 1e12;
  for (let k = 0; k < 80; k++) {
    const mid = (lo + hi) / 2;
    const c = compareByBounds(t, rational(mid));
    if (c === null) return null;
    if (c === 0) return mid;
    if (c > 0) lo = mid; else hi = mid;
  }
  return (lo + hi) / 2;
}

function rational(x: number): Term {
  const q = 1n << 40n;
  return fold({ t: 'num', p: BigInt(Math.round(x * Number(q))), q });
}

/** The simplest rational in ]lo, hi[ (an integer if one fits, then halves, tenths…). */
function simplestIn(lo: number, hi: number): Term {
  for (const d of [1, 2, 4, 10, 100, 1000, 10000, 1e6, 1e9]) {
    const k = Math.floor(lo * d) + 1;
    if (k / d < hi) {
      // Prefer the integer nearest the middle when there are several.
      const kMid = Math.round(((lo + hi) / 2) * d);
      const best = kMid / d > lo && kMid / d < hi ? kMid : k;
      return fold({ t: 'num', p: BigInt(best), q: BigInt(d) });
    }
  }
  return rational((lo + hi) / 2);
}

function simpleBetween(a: Term, b: Term): Term {
  const [x, y] = [approxOf(a), approxOf(b)];
  if (x === null || y === null) return fold(op('div', op('add', a, b), { t: 'num', p: 2n, q: 1n }));
  return simplestIn(x, y);
}

function simpleBelow(b: Term): Term {
  const y = approxOf(b);
  return y === null ? fold(op('sub', b, ONE)) : fold({ t: 'num', p: BigInt(Math.floor(y) - 1), q: 1n });
}

function simpleAbove(a: Term): Term {
  const x = approxOf(a);
  return x === null ? fold(op('add', a, ONE)) : fold({ t: 'num', p: BigInt(Math.ceil(x) + 1), q: 1n });
}

function symbolsOf2(e: Term, x: string): boolean {
  if (e.t === 'sym') return e.name === x;
  return e.t === 'op' && e.args.some((a) => symbolsOf2(a, x));
}

/** A piece of the image as a set: [lo, hi], ]lo, hi], … or {v}. */
function boundsSet(e: { lo: Bound; hi: Bound }): Term {
  const end = (b: Bound) => (b.inf ? (b.inf > 0 ? PLUS_INF : MINUS_INF) : b.v!);
  if (!e.lo.inf && !e.hi.inf && e.lo.v && e.hi.v && key(e.lo.v) === key(e.hi.v)) return op('finite', e.lo.v);
  if (e.lo.inf < 0 && e.hi.inf > 0) return R;
  return op(`i${e.lo.reached ? 'c' : 'o'}${e.hi.reached ? 'c' : 'o'}`, end(e.lo), end(e.hi));
}

function boundText(b: Bound): string {
  return b.inf ? (b.inf > 0 ? '+∞' : '-∞') : show(b.v!);
}

function capitalized(s: string): string {
  return s.charAt(0).toUpperCase() + s.slice(1);
}

