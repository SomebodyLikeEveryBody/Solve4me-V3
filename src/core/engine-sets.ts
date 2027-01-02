/*
 * Sets: a·S + b, lattices, sets in comprehension and images {g(n) | n ∈ S}, domains from conditions.
 */
import { polynomialIn, isRealValue, numeratorOf, evaluate } from '../cas/giac';
import { parseStatement } from '../syntax/parse';
import { type Proof } from './kb';
import { assertFact, type Answer } from './prover';
import { fold, key, num, op, show, sym, symbolsOf, type Term } from './terms';
import { decide as decideExactly } from './deciders';
import { rangeOfInterval, type Range } from './functions';
import { normalizeRealSet } from './setcompare';
import { compareByBounds, enclose } from './intervals';
import { compare as exactCompare, periodicMember, plus, times } from './periodic';
import { compareIntegers, isIntegral } from './lattice';
import { type Solutions } from './solve';
import { absoluteCondition, egcd, gcdBig, isRealSet, isSquare, lcmBig, negationOf, tidySet } from './engine-helpers';
import { EngineCore } from './engine-core';

export abstract class SetsEngine extends EngineCore {
  /** Conditions for g(x) ∈ B, as relations: ℝ₊ is g(x) ≥ 0, [a, b[ is a ≤ g(x) ∧ g(x) < b; null for ℕ, ℤ, ℚ… */
  protected membershipConditions(e: Term, set: Term): Term[] | null {
    const R = (s: Term) => s.t === 'set' && (s.name === 'R' || s.name === 'C');
    if (R(set)) return [];
    const range = rangeOfInterval(set);
    if (range) {
      const out: Term[] = [];
      if (range.lo.value) out.push(range.lo.closed ? op('ge', e, range.lo.value) : op('gt', e, range.lo.value));
      if (range.hi.value) out.push(range.hi.closed ? op('le', e, range.hi.value) : op('lt', e, range.hi.value));
      return out;
    }
    if (set.t === 'op' && set.op === 'setminus' && R(set.args[0]) && set.args[1].t === 'op' && set.args[1].op === 'finite') {
      return set.args[1].args.map((v) => op('not', op('eq', e, v)));
    }
    return null;
  }

  /**
   * The elements of `start` that satisfy the conditions (on the variable x),
   * each condition solved like an equation; the result simplified (ℝ ∖ {0} is ℝ*).
   * Null if a condition cannot be solved exactly.
   */
  protected async domainOf(x: string, start: Term, conditions: Term[], real: boolean): Promise<Term | null> {
    const member = (n: Term, s: Term) => decideExactly(op('in', n, s))?.value ?? null;
    if (conditions.length === 0) return real ? normalizeRealSet(start, member as never) ?? start : start;
    const saved = this.kb.clone();
    // A fresh object for the variable: the user's own x and its hypotheses play no part.
    let fresh = `${x}_`;
    while (this.kb.symbols.has(fresh)) fresh += '_';
    const asObject = (t: Term): Term => (t.t === 'var' && t.name === x ? sym(fresh) : t.t === 'op' ? { ...t, args: t.args.map(asObject) } : t);
    try {
      this.declare(fresh, 'generic', null, null);
      await this.hypothesis(op('in', sym(fresh), { t: 'set', name: real ? 'R' : 'C' }));
      let set: Term = start;
      // |u| ≤ k is -k ≤ u ≤ k; |u| ≥ k is u ≤ -k or u ≥ k (two pieces, joined).
      const expandedConditions: Term[] = [];
      const pieces: Term[][] = [];
      for (const c of conditions) {
        const split = absoluteCondition(c);
        if (!split) expandedConditions.push(c);
        else if (split.kind === 'and') expandedConditions.push(...split.parts);
        else pieces.push(split.parts);
      }
      for (const alternatives of pieces) {
        const solved: Term[] = [];
        for (const alt of alternatives) solved.push((await this.solutions(asObject(alt), fresh, true)).set);
        set = op('inter', set, solved.reduce((u, v) => op('union', u, v)));
      }
      for (const c of expandedConditions) {
        // u ∉ a·ℤ + b, u = α·x + β (tan): x ∉ (a/α)·ℤ + (b - β)/α, taken out directly.
        const lattice = await this.latticeCondition(c, x, asObject, fresh);
        if (lattice) {
          // On a bounded interval, only finitely many points are taken out: [1/3, 1/2] ∖ (πℤ + π/2) is [1/3, 1/2].
          // I ∖ {a, b}, I an interval: the points of I, and a, b already out (]-5, 5[ ∖ {π/2} for tan, then its derivative).
          const base = set.t === 'op' && set.op === 'setminus' && set.args[1].t === 'op' && set.args[1].op === 'finite' ? set : null;
          const points = await this.simplifiedAll(latticePointsIn(base ? base.args[0] : set, lattice));
          if (base && points) {
            const out = [...(base.args[1] as Extract<Term, { t: 'op' }>).args];
            for (const q of points) if (!out.some((o) => key(o) === key(q))) out.push(q);
            set = op('setminus', base.args[0], op('finite', ...out));
            continue;
          }
          set = points === null ? op('setminus', set, lattice) : points.length ? op('setminus', set, op('finite', ...points)) : set;
          continue;
        }
        try {
          set = op('inter', set, (await this.solutions(asObject(c), fresh, true)).set);
        } catch (e) {
          // Not solved (1/x ≠ 0): enough if it holds wherever the previous conditions do.
          const trial = this.kb.clone();
          assertFact(this.kb, op('in', sym(fresh), set), { prop: op('in', sym(fresh), set), kind: 'hyp', label: 'condition', children: [] });
          const holds = (await this.decideExpanded(asObject(c))).value === 'True';
          this.kb.restore(trial);
          if (!holds) throw e;
        }
      }
      if (!real) return tidySet(set);
      // A set of integers that is the start set again (ℕ ∩ (ℝ ∖ {-1}) is ℕ): the start set.
      if (isIntegral(set) && isIntegral(start) && compareIntegers(set, start, 'eq')?.value) return start;
      return normalizeRealSet(set, member as never) ?? tidySet(set);
    } catch {
      return null;
    } finally {
      this.kb.restore(saved);
    }
  }

  /** Each number simplified by Giac: 1·π + π/2 is 3·π/2. */
  protected async simplifiedAll(ts: Term[] | null): Promise<Term[] | null> {
    if (!ts) return null;
    const out: Term[] = [];
    for (const t of ts) {
      if (t.t === 'num') { out.push(t); continue; }
      const st = parseStatement(await evaluate(t));
      out.push(st.kind === 'eval' ? st.expr : t);
    }
    return out;
  }

  /** For a condition u ∉ a·ℤ + b with u affine in the variable: the numbers to take out, (a/α)·ℤ + (b - β)/α. */
  protected async latticeCondition(c: Term, x: string, asObject: (t: Term) => Term, fresh: string): Promise<Term | null> {
    if (c.t !== 'op' || c.op !== 'not') return null;
    const inner = c.args[0];
    if (inner.t !== 'op' || inner.op !== 'in' || inner.args[1].t !== 'op' || inner.args[1].op !== 'affset') return null;
    const [u, lattice] = inner.args;
    const [Z, a, b] = (lattice as Extract<Term, { t: 'op' }>).args;
    const p = await polynomialIn(asObject(u), fresh).catch(() => null);
    if (!p || p.degree !== 1) return null;
    const [alpha, beta] = p.coefficients;
    void x;
    const simplify = async (t: Term) => {
      const st = parseStatement(await evaluate(fold(t)));
      return st.kind === 'eval' ? st.expr : t;
    };
    return op('affset', Z, await simplify(op('div', a, alpha)), await simplify(op('div', op('sub', b, beta), alpha)));
  }

  /** D as a list of intervals: ℝ* is ]-∞, 0[ and ]0, +∞[; null if it is not a union of intervals. */
  protected rangesOf(d: Term): Range[] | null {
    const direct = rangeOfInterval(d);
    if (direct) return [direct];
    if (d.t !== 'op') return null;
    if (d.op === 'union') {
      const parts = d.args.map((a) => this.rangesOf(a));
      return parts.every((p) => p) ? (parts as Range[][]).flat() : null;
    }
    if (d.op === 'finite') return d.args.map((v) => ({ lo: { value: v, closed: true }, hi: { value: v, closed: true } }));
    // ℝ ∖ {a, b}: ]-∞, a[, ]a, b[, ]b, +∞[ (rational points, in order).
    if (d.op === 'setminus' && d.args[0].t === 'set' && d.args[0].name === 'R' && d.args[1].t === 'op' && d.args[1].op === 'finite') {
      const points = d.args[1].args;
      if (!points.every((p) => p.t === 'num')) return null;
      const sorted = [...points].sort((a, b) => {
        const [p, q] = [a as { p: bigint; q: bigint }, b as { p: bigint; q: bigint }];
        const diff = p.p * q.q - q.p * p.q;
        return diff < 0n ? -1 : diff > 0n ? 1 : 0;
      });
      const out: Range[] = [];
      let lo: Range['lo'] = { value: null, sign: -1, closed: false };
      for (const p of sorted) {
        out.push({ lo, hi: { value: p, closed: false } });
        lo = { value: p, closed: false };
      }
      out.push({ lo, hi: { value: null, sign: 1, closed: false } });
      return out;
    }
    return null;
  }

  /**
   * a·ℤ + b ∩ c·ℤ + d, by solving a·m + b = c·n + d in integers. With rational
   * steps: a lattice (2ℤ ∩ 3ℤ = 6ℤ) or ∅ (by the gcd). With numbers p + q·α, α an
   * irrational (π, ⅇ, √k with k not a square), the rational parts and the parts in
   * α give two equations: one point at most when the steps are incommensurable
   * (ℤ ∩ πℤ = {0}, πℤ ∩ (ℤ + 1/2) = ∅). Null for other sets or numbers.
   */
  protected async intersectLattices(A: Term, B: Term): Promise<{ set: Term; rule: string } | null> {
    type Q = { p: bigint; q: bigint };
    const lattice = (t: Term): [Term, Term] | null => {
      if (t.t === 'set' && t.name === 'Z') return [num(1n), num(0n)];
      if (t.t === 'op' && t.op === 'affset' && t.args[0].t === 'set' && t.args[0].name === 'Z') return [t.args[1], t.args[2]];
      return null;
    };
    const la = lattice(A), lb = lattice(B);
    if (!la || !lb) return null;
    // Numbers as r + s·α, r and s rational, for one irrational atom α.
    const atoms: Term[] = [];
    const isAtom = (t: Term) => t.t === 'op' && (t.op === 'pi' || t.op === 'euler' || (t.op === 'fn:sqrt' && t.args[0].t === 'num' && t.args[0].q === 1n && t.args[0].p > 1n && !isSquare(t.args[0].p)));
    const collect = (t: Term): void => {
      if (isAtom(t)) { if (!atoms.some((u) => key(u) === key(t))) atoms.push(t); return; }
      if (t.t === 'op') t.args.forEach(collect);
    };
    [...la, ...lb].forEach(collect);
    if (atoms.length > 1) return null;
    const alpha = atoms[0] ?? null;
    const Z0: Q = { p: 0n, q: 1n };
    const mk = (p: bigint, q: bigint): Q => { if (q < 0n) { p = -p; q = -q; } const g = gcdBig(p < 0n ? -p : p, q) || 1n; return { p: p / g, q: q / g }; };
    const add = (x: Q, y: Q) => mk(x.p * y.q + y.p * x.q, x.q * y.q);
    const sub = (x: Q, y: Q) => mk(x.p * y.q - y.p * x.q, x.q * y.q);
    const mul = (x: Q, y: Q) => mk(x.p * y.p, x.q * y.q);
    const div = (x: Q, y: Q) => mk(x.p * y.q, x.q * y.p);
    const lin = (t: Term): [Q, Q] | null => {
      if (t.t === 'num') return [{ p: t.p, q: t.q }, Z0];
      if (alpha && key(t) === key(alpha)) return [Z0, { p: 1n, q: 1n }];
      if (t.t !== 'op') return null;
      const parts = t.args.map(lin);
      if (parts.some((x) => !x)) return null;
      const [x, y] = parts as [Q, Q][];
      switch (t.op) {
        case 'add': return [add(x[0], y[0]), add(x[1], y[1])];
        case 'sub': return [sub(x[0], y[0]), sub(x[1], y[1])];
        case 'neg': return [mk(-x[0].p, x[0].q), mk(-x[1].p, x[1].q)];
        case 'mul':
          if (x[1].p === 0n) return [mul(x[0], y[0]), mul(x[0], y[1])];
          if (y[1].p === 0n) return [mul(y[0], x[0]), mul(y[0], x[1])];
          return null;
        case 'div':
          if (y[1].p !== 0n || y[0].p === 0n) return null;
          return [div(x[0], y[0]), div(x[1], y[0])];
      }
      return null;
    };
    const [a, b, c, d] = [...la, ...lb].map(lin);
    if (!a || !b || !c || !d) return null;
    const term = (x: [Q, Q]): Term => {
      const r: Term = { t: 'num', p: x[0].p, q: x[0].q };
      if (x[1].p === 0n || !alpha) return r;
      const s: Term = { t: 'num', p: x[1].p, q: x[1].q };
      const part = x[1].p === 1n && x[1].q === 1n ? alpha : op('mul', s, alpha);
      return x[0].p === 0n ? part : op('add', r, part);
    };
    const show2 = (t: Term) => show(t);
    // The integer solutions of u·m - v·n = w (u, v, w rational): x = a·m + b on them.
    const rational = (u: Q, v: Q, w: Q, step: [Q, Q], shift: [Q, Q]): Term => {
      const L = lcmBig(lcmBig(u.q, v.q), w.q);
      const U = u.p * (L / u.q), V = v.p * (L / v.q), W = w.p * (L / w.q);
      const [g, x0] = egcd(U, -V);
      if (g === 0n || W % g !== 0n) return op('finite');
      const m0 = x0 * (W / g);
      // x = a·m + b, m = m0 + (V/g)·t: the lattice of step a·V/g through a·m0 + b.
      const k: Q = mk(V < 0n ? -V : V, g < 0n ? -g : g);
      const stepQ: [Q, Q] = [mul(step[0], k), mul(step[1], k)];
      let base: [Q, Q] = [add(mul(step[0], { p: m0, q: 1n }), shift[0]), add(mul(step[1], { p: m0, q: 1n }), shift[1])];
      // A rational lattice is written with its smallest shift ≥ 0: 6ℤ + 5 rather than 6ℤ - 1.
      if (stepQ[1].p === 0n && base[1].p === 0n && stepQ[0].p !== 0n) {
        const s0 = stepQ[0].p < 0n ? mk(-stepQ[0].p, stepQ[0].q) : stepQ[0];
        const ratio = div(base[0], s0);
        const floor = ratio.p / ratio.q - (ratio.p < 0n && ratio.p % ratio.q !== 0n ? 1n : 0n);
        base = [sub(base[0], mul(s0, { p: floor, q: 1n })), Z0];
      }
      return this.resolveOperators(op('add', op('mul', term(stepQ), { t: 'set', name: 'Z' }), term(base)));
    };
    const name = alpha ? show2(alpha) : '';
    const why = alpha ? `, solved on the rational parts and the parts in ${name}, as ${name} is irrational` : ' (gcd of the steps)';
    const rule = `Intersection of lattices: a·m + b = c·n + d in integers${why}`;
    if (!alpha || (a[1].p === 0n && b[1].p === 0n && c[1].p === 0n && d[1].p === 0n)) {
      return { set: rational(a[0], c[0], sub(d[0], b[0]), a, b), rule };
    }
    // a_r·m - c_r·n = d_r - b_r and a_s·m - c_s·n = d_s - b_s.
    const det = sub(mul(c[0], a[1]), mul(a[0], c[1]));
    const r1 = sub(d[0], b[0]), r2 = sub(d[1], b[1]);
    if (det.p !== 0n) {
      const m = div(sub(mul(c[0], r2), mul(c[1], r1)), det);
      const n = div(sub(mul(a[0], r2), mul(a[1], r1)), det);
      if (m.q !== 1n || n.q !== 1n) return { set: op('finite'), rule };
      const point: [Q, Q] = [add(mul(a[0], m), b[0]), add(mul(a[1], m), b[1])];
      return { set: op('finite', fold(term(point))), rule };
    }
    // Commensurable after all (πℤ ∩ 2πℤ): one equation, if the other one agrees with it.
    const useSecond = a[0].p === 0n && c[0].p === 0n;
    const [u, v, w] = useSecond ? [a[1], c[1], r2] : [a[0], c[0], r1];
    const [u2, v2, w2] = useSecond ? [a[0], c[0], r1] : [a[1], c[1], r2];
    // The other equation must be a multiple of this one: u2 = k·u, v2 = k·v, w2 = k·w.
    const kq = u.p !== 0n ? div(u2, u) : div(v2, v);
    if (sub(u2, mul(kq, u)).p !== 0n || sub(v2, mul(kq, v)).p !== 0n || sub(w2, mul(kq, w)).p !== 0n) return { set: op('finite'), rule };
    return { set: rational(u, v, w, a, b), rule };
  }

  /** The x for which a condition holds (relations solved, ∧ ∨ ¬ and ∈ by set operations); null if not solved. */
  protected async conditionSet(c: Term, x: string): Promise<Term | null> {
    const universe: Term = { t: 'set', name: 'R' };
    if (c.t === 'op' && (c.op === 'and' || c.op === 'or')) {
      const [a, b] = await Promise.all(c.args.map((u) => this.conditionSet(u, x)));
      return a && b ? this.normalized(op(c.op === 'and' ? 'inter' : 'union', a, b)) : null;
    }
    if (c.t === 'op' && c.op === 'in' && c.args[0].t === 'sym' && c.args[0].name === x) return c.args[1];
    if (c.t === 'op' && c.op === 'not' && c.args[0].t === 'op' && c.args[0].op === 'in' && c.args[0].args[0].t === 'sym' && c.args[0].args[0].name === x) {
      return this.normalized(op('setminus', universe, c.args[0].args[1]));
    }
    if (c.t === 'op' && c.op === 'not' && c.args[0].t === 'op' && (c.args[0].op === 'and' || c.args[0].op === 'or')) {
      const inner = await this.conditionSet(c.args[0], x);
      return inner ? this.normalized(op('setminus', universe, inner)) : null;
    }
    try {
      return (await this.solutions(c, x, true)).set;
    } catch {
      return null;
    }
  }

  /**
   * x ∈ a·S + b: (x − b)/a, computed exactly, is in S (with letters, only when that is proved: 2n ∈ 2ℤ for n ∈ ℤ).
   * 7 ∈ 2ℤ + 1: (7 - 1)/2 = 3 ∈ ℤ; 2ⅈ ∈ ⅈℝ₊: 2ⅈ/ⅈ = 2 ∈ ℝ₊.
   */
  protected async decideScaledMembership(p: Term): Promise<Answer | null> {
    const negated = p.t === 'op' && p.op === 'not';
    const q = negated ? (p as Extract<Term, { t: 'op' }>).args[0] : p;
    if (q.t !== 'op' || q.op !== 'in' || q.args[1].t !== 'op') return null;
    const [x, set] = q.args;
    // With letters, only x ∈ a·S + b, and only when (x − b)/a is proved in S: 2n ∈ 2ℤ for n ∈ ℤ.
    const symbolic = symbolsOf(x).size > 0;
    if (symbolic && set.op !== 'affset') return null;
    const hasLattice = (t: Term): boolean => t.t === 'op' && (t.op === 'affset' || t.op === 'periodic' || t.args.some(hasLattice));
    // 0 ∈ ℝ ∖ (πℤ + π/2): through ∖, ∩ and ∪, each part decided.
    if (['setminus', 'inter', 'union'].includes(set.op) && hasLattice(set)) {
      const [A, B] = set.args;
      const inA = await this.decideExpanded(op('in', x, A));
      const inB = await this.decideExpanded(op('in', x, B));
      const t = (a: Answer) => a.value === 'True', f = (a: Answer) => a.value === 'False';
      let value: boolean | null = null;
      if (set.op === 'setminus') value = t(inA) && f(inB) ? true : f(inA) || t(inB) ? false : null;
      if (set.op === 'inter') value = t(inA) && t(inB) ? true : f(inA) || f(inB) ? false : null;
      if (set.op === 'union') value = t(inA) || t(inB) ? true : f(inA) && f(inB) ? false : null;
      if (value === null) return null;
      // Only the parts that decide: π/2 ∉ ℝ ∖ (πℤ + π/2) because π/2 ∈ πℤ + π/2.
      const decisive = set.op === 'setminus'
        ? (value ? [inA, inB] : f(inA) ? [inA] : [inB])
        : set.op === 'inter' ? (value ? [inA, inB] : f(inA) ? [inA] : [inB])
        : (value ? (t(inA) ? [inA] : [inB]) : [inA, inB]);
      const steps = decisive.filter((a) => a.proof).map((a) => a.proof!);
      const RULES: Record<string, string> = {
        setminus: 'Definition of a set difference: x ∈ A ∖ B ⇔ x ∈ A ∧ x ∉ B',
        inter: 'Definition of an intersection: x ∈ A ∩ B ⇔ x ∈ A ∧ x ∈ B',
        union: 'Definition of a union: x ∈ A ∪ B ⇔ x ∈ A ∨ x ∈ B',
      };
      const proved = value ? q : op('not', q);
      const answer: Answer = { value: value ? 'True' : 'False', proof: { prop: proved, kind: 'decider', label: RULES[set.op], children: steps } };
      return negated ? { ...answer, value: value ? 'False' : 'True' } : answer;
    }
    if (set.op === 'periodic') {
      // x ∈ I + pℤ: some x - k·p in I.
      const [I, step] = set.args;
      const inInterval = (y: Term, i: Term) => decideExactly(op('in', y, i))?.value ?? null;
      const found = periodicMember(x, I, step, inInterval);
      if (!found) return null;
      const label = 'Periodic set: x ∈ I + pℤ ⇔ x - k·p ∈ I for some k ∈ ℤ';
      const children: Proof[] = found.value && found.k !== undefined
        ? [{ prop: op('in', plus(x, times(num(-found.k), step)), I), kind: 'decider', label: `k = ${found.k}: interval arithmetic`, children: [] }]
        : [];
      const proved = found.value ? q : op('not', q);
      const answer: Answer = { value: found.value ? 'True' : 'False', proof: { prop: proved, kind: 'decider', label, children } };
      return negated ? { ...answer, value: found.value ? 'False' : 'True' } : answer;
    }
    if (set.op !== 'affset') return null;
    const [S, k, b] = (set as Extract<Term, { t: 'op' }>).args;
    const ratio = op('div', op('sub', x, b), k);
    let value: Term;
    try {
      const st = parseStatement(await evaluate(fold(ratio)));
      if (st.kind !== 'eval') return null;
      value = st.expr;
    } catch {
      return null;
    }
    const inner = await this.decideExpanded(op('in', value, S));
    if (inner.value !== 'True' && (symbolic || inner.value !== 'False')) return null;
    const yes = inner.value === 'True';
    // x written as a·s + b: 6 = 2·3, 3 ∈ ℤ; 7 = 2·(7/2), 7/2 ∉ ℤ.
    const plain = (u: Term) => (u.t === 'num' && (u.p < 0n || u.q !== 1n)) || (u.t === 'op' && ['add', 'sub', 'neg', 'div'].includes(u.op)) ? `(${show(u)})` : show(u);
    const shift = b.t === 'num' && b.p === 0n ? '' : ` + ${show(b)}`;
    const step: Proof = {
      prop: op('in', value, S), kind: 'decider', label: inner.proof?.label ?? 'Exact computation', children: inner.proof?.children ?? [],
      text: `${show(x)} = ${plain(k)}·${plain(value)}${shift}, ${show(value)} ${yes ? '∈' : '∉'} ${show(S)}`,
    };
    const proved = yes ? q : op('not', q);
    const answer: Answer = { value: yes ? 'True' : 'False', proof: { prop: proved, kind: 'decider', label: 'Definition of a·S + b: x ∈ a·S + b ⇔ (x - b)/a ∈ S', children: [step] } };
    return negated ? { ...answer, value: yes ? 'False' : 'True' } : answer;
  }

  /**
   * y ∈ {g(n) | n ∈ S} for a number y: g(n) = y is solved, then the solutions
   * are tested in S (10 ∈ {n² + 1 | n ∈ ℕ}: n ∈ {-3, 3}, and 3 ∈ ℕ).
   */
  protected async decideSetofMembership(p: Term): Promise<Answer | null> {
    const negated = p.t === 'op' && p.op === 'not';
    const q = negated ? (p as Extract<Term, { t: 'op' }>).args[0] : p;
    if (q.t !== 'op' || q.op !== 'in' || q.args[1].t !== 'op' || q.args[1].op !== 'setof') return null;
    const [y, set] = q.args;
    if (symbolsOf(y).size) return null;
    const [xv, e, S] = (set as Extract<Term, { t: 'op' }>).args;
    const x = (xv as { name: string }).name;
    const saved = this.kb.clone();
    let fresh = `${x}_`;
    while (this.kb.symbols.has(fresh)) fresh += '_';
    const asObject = (t: Term): Term => (t.t === 'var' && t.name === x ? sym(fresh) : t.t === 'op' ? { ...t, args: t.args.map(asObject) } : t);
    const bare = (t: Term): Term => (t.t === 'var' && t.name === x ? sym(x) : t.t === 'op' ? { ...t, args: t.args.map(bare) } : t);
    let solutions: Term | null = null;
    try {
      this.declare(fresh, 'generic', null, null);
      await this.hypothesis(op('in', sym(fresh), { t: 'set', name: isRealSet(S) ? 'R' : 'C' }));
      // A rational g(n): its numerator once on one fraction (g is defined on S, so its denominator is not 0 there).
      const hasDivision = (t: Term): boolean => t.t === 'op' && (t.op === 'div' || t.args.some(hasDivision));
      const numerator = hasDivision(e) ? await numeratorOf(op('sub', asObject(e), y)) : null;
      const equation = numerator ? op('eq', numerator, num(0n)) : op('eq', asObject(e), y);
      solutions = (await this.solutions(equation, fresh, true)).set;
    } catch {
      solutions = null;
    } finally {
      this.kb.restore(saved);
    }
    const listed = solutions && solutions.t === 'op' && solutions.op === 'finite' ? solutions.args : null;
    if (!listed) return null;
    const solved: Proof = { prop: op('eq', bare(e), y), kind: 'decider', label: 'Solutions of the equation', children: [], text: `${show(op('eq', bare(e), y))} ⇔ ${x} ∈ ${show(solutions!)}` };
    const tests: Proof[] = [];
    for (const s of listed) {
      const d = await this.decideExpanded(op('in', s, S));
      if (d.value === 'True') {
        const step: Proof = { ...(d.proof ?? { kind: 'decider', label: 'Exact computation', children: [] }), prop: op('in', s, S) } as Proof;
        const answer: Answer = { value: 'True', proof: { prop: q, kind: 'decider', label: 'Definition of an image: y ∈ {g(n) | n ∈ S} ⇔ g(n) = y for some n ∈ S', children: [solved, step] } };
        return negated ? { ...answer, value: 'False' } : answer;
      }
      if (d.value !== 'False') return null;
      tests.push({ ...(d.proof ?? { kind: 'decider', label: 'Exact computation', children: [] }), prop: op('not', op('in', s, S)) } as Proof);
    }
    const answer: Answer = { value: 'False', proof: { prop: op('not', q), kind: 'decider', label: 'Definition of an image: y ∈ {g(n) | n ∈ S} ⇔ g(n) = y for some n ∈ S', children: [solved, ...tests] } };
    return negated ? { ...answer, value: 'True' } : answer;
  }

  /** t ∈ {x ∈ A | P(x)}: t ∈ A and P(t), each decided. */
  protected async decideBuilderMembership(p: Term): Promise<Answer | null> {
    const negated = p.t === 'op' && p.op === 'not';
    const q = negated ? (p as Extract<Term, { t: 'op' }>).args[0] : p;
    if (q.t !== 'op' || q.op !== 'in' || q.args[1].t !== 'op' || q.args[1].op !== 'builder') return null;
    const [t, set] = q.args;
    const [x, A, P] = (set as Extract<Term, { t: 'op' }>).args;
    // {(x, y) ∈ A × B | P}: each name of the pattern takes its component of t.
    const values = new Map<string, Term>();
    if (x.t === 'var') values.set(x.name, t);
    else if (x.t === 'op' && x.op === 'tuple') {
      if (!(t.t === 'op' && t.op === 'tuple' && t.args.length === x.args.length)) {
        const answer: Answer = { value: 'False', proof: { prop: op('not', q), kind: 'decider', label: `The elements of ${show(set)} are ${x.args.length}-tuples`, children: [] } };
        return negated ? { ...answer, value: 'True' } : answer;
      }
      x.args.forEach((v, i) => values.set((v as { name: string }).name, t.args[i]));
    }
    const at = (u: Term): Term => (u.t === 'var' && values.has(u.name) ? values.get(u.name)! : u.t === 'op' ? { ...u, args: u.args.map(at) } : u);
    let condition = await this.resolveRounding(fold(at(P)));
    // Numbers in the condition computed exactly: (√2)^2 ∈ ℕ is 2 ∈ ℕ.
    if (condition.t === 'op' && symbolsOf(condition).size === 0) {
      const simplified: Term[] = [];
      for (const u of condition.args) {
        if (u.t === 'num' || this.isSet(u) || u.t !== 'op' || ['and', 'or', 'not'].includes(condition.op)) { simplified.push(u); continue; }
        try {
          const st = parseStatement(await evaluate(u));
          simplified.push(st.kind === 'eval' ? st.expr : u);
        } catch {
          simplified.push(u);
        }
      }
      condition = fold({ ...condition, args: simplified });
    }
    const inA = await this.decideExpanded(op('in', t, A));
    const holds = inA.value === 'False' ? null : await this.decideExpanded(condition);
    let value: boolean | null = null;
    if (inA.value === 'False' || holds?.value === 'False') value = false;
    else if (inA.value === 'True' && holds?.value === 'True') value = true;
    if (value === null) return null;
    // P(t) as written (Re(1 + ⅈ) > 0), with what the computation gave (1 > 0).
    const written = fold(at(P));
    if (holds?.proof && key(written) !== key(condition)) {
      const shown = holds.value === 'True' ? written : negationOf(written);
      holds.proof = { ...holds.proof, prop: shown, label: `Exact computation: ${show(holds.value === 'True' ? condition : negationOf(condition))}`, children: [] };
    }
    const steps = (value ? [inA, holds!] : inA.value === 'False' ? [inA] : [holds!]).filter((a) => a.proof).map((a) => a.proof!);
    const proved = value ? q : op('not', q);
    const answer: Answer = { value: value ? 'True' : 'False', proof: { prop: proved, kind: 'decider', label: 'Definition of a set in comprehension: t ∈ {x ∈ A | P(x)} ⇔ t ∈ A ∧ P(t)', children: steps } };
    return negated ? { ...answer, value: value ? 'False' : 'True' } : answer;
  }

  /**
   * Inclusion and equality of a·ℤ + b and c·ℤ + d for any numbers (πℤ, (1/2)ℤ):
   * a·ℤ + b ⊆ c·ℤ + d ⇔ a/c ∈ ℤ ∧ (b - d)/c ∈ ℤ (ℕ in place of ℤ on the right,
   * for c > 0); a·ℤ + b ⊆ ℝ ⇔ a, b ∈ ℝ (ℚ, ℂ likewise); ℝ ⊄ c·ℤ + d.
   */
  protected async decideLattices(p: Term): Promise<Answer | null> {
    const negated = p.t === 'op' && p.op === 'not';
    const q = negated ? (p as Extract<Term, { t: 'op' }>).args[0] : p;
    if (q.t !== 'op' || (q.op !== 'subseteq' && q.op !== 'eq')) return null;
    const [A, B] = q.args;
    type L = { base: 'Z' | 'N'; a: Term; b: Term };
    const lattice = (t: Term): L | null => {
      if (t.t === 'set' && (t.name === 'Z' || t.name === 'N')) return { base: t.name, a: num(1n), b: num(0n) };
      if (t.t === 'op' && t.op === 'affset' && t.args[0].t === 'set' && (t.args[0].name === 'Z' || t.args[0].name === 'N')) return { base: t.args[0].name, a: t.args[1], b: t.args[2] };
      return null;
    };
    const numbers = (t: Term) => t.t === 'set' && ['Q', 'R', 'C'].includes(t.name);
    const la = lattice(A), lb = lattice(B);
    if (!(la && (lb || numbers(B))) && !(lb && numbers(A))) return null;
    const simplify = async (t: Term) => {
      try {
        const st = parseStatement(await evaluate(fold(t)));
        return st.kind === 'eval' ? st.expr : t;
      } catch {
        return t;
      }
    };
    const inclusion = async (X: Term, Y: Term): Promise<{ value: boolean; steps: Proof[]; rule: string } | null> => {
      const lx = lattice(X), ly = lattice(Y);
      const member = async (t: Term, S: Term, text: string): Promise<{ value: boolean | null; step: Proof }> => {
        const d = await this.decideExpanded(op('in', t, S));
        const value = d.value === 'True' ? true : d.value === 'False' ? false : null;
        return { value, step: { prop: op('in', t, S), kind: 'decider', label: d.proof?.label ?? 'Exact computation', children: [], text: `${text} ${value === false ? '∉' : '∈'} ${show(S)}` } };
      };
      if (lx && ly) {
        if (ly.base === 'N' && lx.base === 'Z') return null;
        const S: Term = { t: 'set', name: ly.base };
        const r1 = await simplify(op('div', lx.a, ly.a));
        const r2 = await simplify(op('div', op('sub', lx.b, ly.b), ly.a));
        // a/c and (b - d)/c written with their parentheses: (1/2)/1, (π/2)/π.
        const plain = (u: Term) => (u.t === 'num' && (u.p < 0n || u.q !== 1n)) || (u.t === 'op' && ['add', 'sub', 'neg', 'div', 'mul'].includes(u.op)) ? `(${show(u)})` : show(u);
        const zero = (u: Term) => u.t === 'num' && u.p === 0n;
        const m1 = await member(r1, S, `${plain(lx.a)}/${plain(ly.a)} = ${show(r1)}`);
        const noShift = zero(lx.b) && zero(ly.b); // (0 - 0)/c = 0: not worth a step
        const m2 = noShift ? { value: true, step: null as unknown as Proof } : await member(r2, S, `(${show(lx.b)} - ${show(ly.b)})/${plain(ly.a)} = ${show(r2)}`);
        const rule = `Inclusion of lattices: a·${ly.base === 'N' ? 'ℕ' : 'ℤ'} + b ⊆ c·${ly.base === 'N' ? 'ℕ' : 'ℤ'} + d ⇔ a/c ∈ ${ly.base === 'N' ? 'ℕ' : 'ℤ'} ∧ (b - d)/c ∈ ${ly.base === 'N' ? 'ℕ' : 'ℤ'}`;
        if (m1.value === false || m2.value === false) {
          // The element that is missing: b if (b - d)/c fails, a + b otherwise.
          const missing = await simplify(m2.value === false ? lx.b : op('add', lx.a, lx.b));
          const failed = m2.value === false ? m2.step : m1.step;
          return { value: false, rule, steps: [failed, { prop: op('in', missing, X), kind: 'decider', label: 'counterexample', children: [], text: `${show(missing)} ∈ ${show(X)} but ${show(missing)} ∉ ${show(Y)}` }] };
        }
        if (m1.value && m2.value) return { value: true, rule, steps: noShift ? [m1.step] : [m1.step, m2.step] };
        return null;
      }
      if (lx) {
        // a·ℤ + b ⊆ ℚ, ℝ, ℂ: a and b are in it.
        const m1 = await member(lx.a, Y, show(lx.a));
        const m2 = await member(lx.b, Y, show(lx.b));
        const rule = `Inclusion of a lattice: a·ℤ + b ⊆ ${show(Y)} ⇔ a, b ∈ ${show(Y)}`;
        if (m1.value === false || m2.value === false) return { value: false, rule, steps: [m1.value === false ? m1.step : m2.step] };
        if (m1.value && m2.value) return { value: true, rule, steps: [m1.step, m2.step] };
        return null;
      }
      // ℚ, ℝ, ℂ ⊆ c·ℤ + d: never; d + c/2 (or 1/2) is a counterexample.
      if (!ly) return null;
      for (const candidate of [op('add', ly.b, op('div', ly.a, num(2n))), op('div', num(1n), num(2n))]) {
        const x = await simplify(candidate);
        const inX = await this.decideExpanded(op('in', x, X));
        const inY = await this.decideExpanded(op('in', x, Y));
        if (inX.value === 'True' && inY.value === 'False') {
          return { value: false, rule: 'Computation on sets', steps: [{ prop: op('in', x, X), kind: 'decider', label: inY.proof?.label ?? 'Exact computation', children: inY.proof?.children ?? [], text: `${show(x)} ∈ ${show(X)} but ${show(x)} ∉ ${show(Y)}` }] };
        }
      }
      return null;
    };
    const there = await inclusion(A, B);
    if (!there) return null;
    let value = there.value, steps = there.steps, rule = there.rule;
    if (q.op === 'eq' && value) {
      const back = await inclusion(B, A);
      if (!back) return null;
      value = back.value;
      steps = back.value ? [...steps, ...back.steps] : back.steps;
      rule = back.value ? `Double inclusion; ${rule}` : back.rule;
    }
    const proved = value ? q : negationOf(q);
    const answer: Answer = { value: value ? 'True' : 'False', proof: { prop: proved, kind: 'decider', label: rule, children: steps } };
    return negated ? { ...answer, value: value ? 'False' : 'True' } : answer;
  }

  /** x ∈ S, S ⊆ ℝ, for a number x with a nonzero imaginary part (2ⅈ, 1 + ⅈ): False. */
  protected async decideNonReal(p: Term): Promise<Answer | null> {
    const negated = p.t === 'op' && p.op === 'not';
    const q = negated ? (p as Extract<Term, { t: 'op' }>).args[0] : p;
    if (q.t !== 'op' || q.op !== 'in') return null;
    const [x, S] = q.args;
    const hasImag = (t: Term): boolean => t.t === 'op' && (t.op === 'imag' || t.args.some(hasImag));
    if (symbolsOf(x).size || !hasImag(x)) return null;
    const real = (s: Term): boolean => (s.t === 'set' && s.name !== 'C') || (s.t === 'op' && ['icc', 'ico', 'ioc', 'ioo'].includes(s.op))
      || (s.t === 'op' && ['inter', 'setminus'].includes(s.op) && real(s.args[0])) || (s.t === 'op' && s.op === 'union' && s.args.every(real));
    if (!real(S) || (await isRealValue(x))) return null;
    const proof: Proof = { prop: op('not', q), kind: 'decider', label: `Real numbers: ${show(x)} is not real, its imaginary part is not 0`, children: [] };
    return { value: negated ? 'True' : 'False', proof };
  }

}

/**
 * The points of a·ℤ + b (a > 0) in a bounded interval with closed ends, found
 * with guaranteed enclosures; null if the interval is not bounded or a point
 * is too close to an end to tell.
 */
export function latticePointsIn(set: Term, lattice: Term): Term[] | null {
  if (set.t !== 'op' || !['icc', 'ico', 'ioc', 'ioo'].includes(set.op)) return null;
  if (lattice.t !== 'op' || lattice.op !== 'affset' || lattice.args[0].t !== 'set' || lattice.args[0].name !== 'Z') return null;
  const [, a, b] = lattice.args;
  const [lo, hi] = set.args;
  const ia = enclose(a);
  if (!ia || ia.lo.p <= 0n) return null;
  // n between (lo - b)/a and (hi - b)/a, with a margin of one on each side.
  const nLo = enclose(op('div', op('sub', lo, b), a));
  const nHi = enclose(op('div', op('sub', hi, b), a));
  if (!nLo || !nHi) return null;
  const floor = (q: { p: bigint; q: bigint }) => { const d = q.p / q.q; return q.p < 0n && d * q.q !== q.p ? d - 1n : d; };
  const first = floor(nLo.lo) - 1n;
  const last = floor(nHi.hi) + 1n;
  if (last - first > 64n) return null;
  const inside: Term[] = [];
  for (let n = first; n <= last; n++) {
    const point = fold(op('add', op('mul', num(n), a), b));
    // Exactly for numbers r + s·π: π/2 is an end of ]-π/2, π/2[, not a point inside.
    const fromLo = exactCompare(point, lo);
    const fromHi = exactCompare(point, hi);
    if (fromLo === null || fromHi === null) return null;
    const afterLo = fromLo > 0 || (fromLo === 0 && (set.op === 'icc' || set.op === 'ico'));
    const beforeHi = fromHi < 0 || (fromHi === 0 && (set.op === 'icc' || set.op === 'ioc'));
    if (afterLo && beforeHi) inside.push(point);
  }
  return inside;
}
