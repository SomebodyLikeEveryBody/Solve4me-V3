/*
 * The core of the engine: the context, definitions, operators, domains and computed values.
 * The layers above add sets (engine-sets.ts), functions (engine-functions.ts) and questions (engine.ts).
 */
import { algebraicValue, isNonZeroComplex, approximateExact, approximateNumber, complexSquareRoots, evaluate, roundNumber, type Rounding } from '../cas/giac';
import { parseStatement } from '../syntax/parse';
import { formatRefs, KB, type Proof, type RefStyle } from './kb';
import { decideProp, type Answer } from './prover';
import { fold, formatDecimal, isGround, key, num, op, replaceSymbols, show, sym, symbolsOf, type Term } from './terms';
import { decide as decideExactly, finiteSet } from './deciders';
import { isLambda, partsOf, type Lambda } from './functions';
import { normalizeRealSet } from './setcompare';
import { approximateSet, solve, type Solutions } from './solve';
import { S4MError } from './errors';
import { divisors, euclid, factorize, gcd, lcm, showFactors } from './arith';
import { enclose } from './intervals';
import { compare, intervalsOf, periodic, periodicWithin, plus, sumOfSets, times, unionOf } from './periodic';
import { betaReduce, hasDecimals, hasVariable, isAlgebraicForm, isRealSet, isRounding, tidy } from './engine-helpers';

export abstract class EngineCore {
  readonly kb = new KB();
  /** Statements executed so far (empty lines and comments excluded). */
  protected count = 0;
  /** How the current statement is referred to: its number, or its script line. */
  protected at = 0;

  /** Refer to statements by script line ('line') instead of execution number. */
  set references(style: RefStyle) {
    this.kb.refStyle = style;
  }

  /** Number of statements executed so far: the next one will be number count + 1. */
  get executed(): number {
    return this.count;
  }

  protected declare(name: string, kind: 'generic' | 'defined', sort: string | null, value: Term | null): void {
    const prev = this.kb.symbols.get(name);
    if (prev) throw new S4MError(`${name} is already declared (${formatRefs(this.kb.refStyle, [prev.at])})`);
    this.kb.symbols.set(name, { name, kind, sort, value, order: this.count, at: this.at });
  }

  protected checkDeclared(t: Term): void {
    for (const n of symbolsOf(t)) {
      if (!this.kb.symbols.has(n)) throw new S4MError(`${n} is not declared`);
    }
  }

  protected expandDefinitions(t0: Term): Term {
    // D_f: the set computed when f was defined.
    const domains = (u: Term): Term => {
      if (u.t !== 'op') return u;
      // Src_f, Tgt_f: from f's rule, or from its declaration f ∈ 𝓕(A → B) (or 𝓕_A(A → B)).
      if (u.op === 'srcof' || u.op === 'tgtof') {
        const f = u.args[0];
        const info = f.t === 'sym' ? this.kb.symbols.get(f.name) : undefined;
        const which = u.op === 'srcof' ? 0 : 1;
        if (info?.value && isLambda(info.value)) return which === 0 ? partsOf(info.value).start : partsOf(info.value).arrival;
        // A tuple (a, b, c): from ⟦1, 3⟧ to {a, b, c}, its image.
        if (info?.value && info.value.t === 'op' && info.value.op === 'tuple') {
          return which === 0 ? op('inter', op('icc', num(1n), num(BigInt(info.value.args.length))), { t: 'set', name: 'Z' }) : op('finite', ...info.value.args);
        }
        const declared = this.kb.hyps.find((h) => h.prop.t === 'op' && h.prop.op === 'in' && key(h.prop.args[0]) === key(f)
          && h.prop.args[1].t === 'op' && (h.prop.args[1].op === 'Fun' || h.prop.args[1].op === 'FA'));
        if (!declared) throw new S4MError(`${show(u)}: ${show(f)} is not a function (no rule, no declaration ${show(f)} ∈ 𝓕(A → B))`);
        return ((declared.prop as Extract<Term, { t: 'op' }>).args[1] as Extract<Term, { t: 'op' }>).args[which];
      }
      if (u.op === 'dom' || u.op === 'imof') {
        const f = u.args[0];
        const info = f.t === 'sym' ? this.kb.symbols.get(f.name) : undefined;
        if (info?.value && info.value.t === 'op' && info.value.op === 'tuple') {
          return u.op === 'dom' ? op('inter', op('icc', num(1n), num(BigInt(info.value.args.length))), { t: 'set', name: 'Z' }) : op('finite', ...info.value.args);
        }
        if (!info || !info.value || !isLambda(info.value)) throw new S4MError(`${show(u)}: ${show(f)} is not a function defined by a rule`);
        const value = u.op === 'dom' ? info.domain : info.image;
        if (!value) throw new S4MError(`${show(u)} could not be computed`);
        return value;
      }
      return { ...u, args: u.args.map(domains) };
    };
    const t = this.piecesAt(domains(t0));
    const values = new Map<string, Term>();
    for (const s of this.kb.symbols.values()) if (s.kind === 'defined' && s.value) values.set(s.name, s.value);
    // A definition may use earlier ones (c := a + b): replace until none is left.
    // Terminates: a definition only refers to objects declared before it.
    let e = t;
    for (let prev = ''; values.size && key(e) !== prev; ) {
      prev = key(e);
      e = replaceSymbols(e, values);
    }
    const r = this.resolveOperators(betaReduce(this.functionsOf(e), (u) => this.isSet(u)));
    // m_3(2), m_3 = f: the function taken out of a tuple, then applied.
    const again = betaReduce(r, (u) => this.isSet(u));
    return key(again) === key(r) ? r : this.resolveOperators(again);
  }

  /** ƒ(A → B, f) and f|_A as functions: the rule of f with the new sets. */
  protected functionsOf(t: Term): Term {
    if (t.t !== 'op') return t;
    const u = { ...t, args: t.args.map((a) => this.functionsOf(a)) };
    return u.op === 'restrict' ? this.restricted(u) : u;
  }

  /** The function restrict(f, A, B): f's variable and rule, start set A, arrival set B (f's own if not given). */
  protected restricted(t: Extract<Term, { t: 'op' }>): Lambda {
    const [g, A, B] = t.args;
    const info = g.t === 'sym' ? this.kb.symbols.get(g.name) : undefined;
    const value = info?.value ?? g;
    const f = isLambda(value) ? value : value.t === 'op' && value.op === 'tuple' ? this.tupleRule(value) : null;
    if (!f) throw new S4MError(`${show(t)}: ${show(g)} is not a function defined by a rule`);
    const { x, body, arrival } = partsOf(f);
    const keep = B.t === 'op' && B.op === 'keep';
    // ƒ(f within A → B): the sets to deduce, within A and B.
    const set = (S: Term) => (S.t === 'op' && S.op === 'auto' ? op('auto', this.resolveOperators(S.args[0])) : this.resolveOperators(S));
    return op('lambda', { t: 'var', name: x }, body, set(A), keep ? arrival : set(B)) as Lambda;
  }

  /** (a, b, c) as a function: k ↦ a if k = 1, b if k = 2, c if k = 3, from ⟦1, 3⟧ onto {a, b, c}. */
  protected tupleRule(t: Extract<Term, { t: 'op' }>): Lambda {
    const k: Term = { t: 'var', name: 'k' };
    const body = op('pieces', ...t.args.map((c, j) => op('piece', c, op('eq', k, num(BigInt(j + 1))))));
    return op('lambda', k, body, op('inter', op('icc', num(1n), num(BigInt(t.args.length))), { t: 'set', name: 'Z' }), op('finite', ...t.args)) as Lambda;
  }

  /** A subset of ℝ in its simplest form, if it can be computed. */
  protected normalized(t: Term): Term {
    const member = (n: Term, s: Term) => decideExactly(op('in', n, s))?.value ?? null;
    return normalizeRealSet(t, member as never) ?? t;
  }

  /**
   * Operators whose meaning depends on their operands: a - b between two sets
   * is the set difference a ∖ b. A set on one side only is a non-sense.
   */
  protected resolveOperators(t: Term): Term {
    if (t.t !== 'op') return t;
    const args = t.args.map((a) => this.resolveOperators(a));
    // a ∣ b, a a known integer: b ∈ aℤ (0 ∣ b: b = 0). With a letter for a, it stays as it is.
    if (t.op === 'divides') {
      const [a, b] = args.map(fold);
      const integer = (u: Term) => {
        if (u.t === 'num' && u.q !== 1n) throw new S4MError(`${show(op('divides', a, b))}: divisibility is between integers, and ${show(u)} is not one`);
      };
      integer(a);
      integer(b);
      if (a.t !== 'num') return op('divides', a, b);
      if (a.p === 0n) return op('eq', b, num(0n));
      return this.resolveOperators(op('in', b, op('mul', a, { t: 'set', name: 'Z' })));
    }
    // A + B, A - B between two sets: {a + b}, {a - b} (Minkowski); ∖ is the set difference.
    if ((t.op === 'add' || t.op === 'sub') && args.every((a) => this.isSet(a))) return this.sumOfSets(t, args[0], args[1]);
    // (I + pℤ) ∩ J, J bounded: the copies of I that meet J.
    if (t.op === 'inter') {
      const [A, B] = args;
      const [P, J] = A.t === 'op' && A.op === 'periodic' ? [A, B] : B.t === 'op' && B.op === 'periodic' ? [B, A] : [null, null];
      const Ji = J && intervalsOf(J);
      if (P && P.t === 'op' && Ji && Ji.length === 1) {
        const within = periodicWithin(P.args[0], P.args[1], Ji[0]);
        if (within) return within;
      }
    }
    // Eⁿ, n a number: the n-tuples of elements of E; E^A, A a set: the functions from A to E, 𝓕(A → E).
    if (t.op === 'pow' && this.isSet(args[0])) {
      const [E, n] = args;
      if (this.isSet(n)) return op('Fun', n, E);
      if (n.t === 'num' && n.q === 1n && n.p === 0n) return op('finite', op('tuple')); // E⁰ = {()}
      if (n.t === 'num' && n.q === 1n && n.p >= 0n) return op('tpow', E, n);
      throw new S4MError(`${show(t)}: the exponent of a set is a natural number (the ${show(n)}-tuples) or a set (the functions from it to ${show(E)})`);
    }
    if (t.op === 'tprod' && !args.every((a) => this.isSet(a))) {
      const bad = args.find((a) => !this.isSet(a))!;
      throw new S4MError(`Non-sense: ${show(t)} is a Cartesian product, and ${show(bad)} is not a set`);
    }
    // p(k), p a tuple: its k-th component.
    if (t.op === 'apply' && args.length === 2 && args[0].t === 'op' && args[0].op === 'tuple') {
      const [p, k] = args;
      const n = (p as Extract<Term, { t: 'op' }>).args.length;
      if (k.t === 'num') {
        if (k.q === 1n && k.p >= 1n && k.p <= BigInt(n)) return (p as Extract<Term, { t: 'op' }>).args[Number(k.p) - 1];
        throw new S4MError(`${show(p)}(${show(k)}): ${show(k)} ∉ ⟦1, ${n}⟧, the start set of the tuple`);
      }
      if (this.isSet(k) || k.t === 'op' && k.op === 'tuple') throw new S4MError(`${show(p)}(${show(k)}): a tuple takes an integer of ⟦1, ${n}⟧`);
    }
    // A set multiplied by a number and shifted: 2ℤ, 2ℤ + 1, ⅈℝ₊, πℤ + π/2 (a·S + b).
    const scaled = this.scaledSet(t.op, args);
    if (scaled) return scaled;
    if (['add', 'sub', 'mul', 'div', 'pow', 'neg'].includes(t.op) && args.some((a) => this.isSet(a))) {
      throw new S4MError(`Non-sense: ${show(t)} is an arithmetic operation on a set (∪, ∩ and ∖ are the operations on sets)`);
    }
    if (['union', 'inter', 'setminus'].includes(t.op) && !args.every((a) => this.isSet(a))) {
      throw new S4MError(`Non-sense: ${show(t)} needs two sets`);
    }
    return { t: 'op', op: t.op, args };
  }

  /**
   * A + B or A - B between two sets: the sums a + b (a - b). A finite set on the
   * right of - is refused: ℝ - {1} used to mean ℝ ∖ {1}, which is now written so.
   */
  protected sumOfSets(t: Term, A: Term, B: Term): Term {
    const minus = t.t === 'op' && t.op === 'sub';
    const finite = (u: Term) => u.t === 'op' && u.op === 'finite';
    if (minus && finite(B)) {
      const plain = (B as Extract<Term, { t: 'op' }>).args;
      const shift = plain.length === 1 ? `${show(A)} - ${show(plain[0])}` : `${show(A)} - B`;
      const meaning = plain.length === 1 ? `{a - ${show(plain[0])} | a ∈ ${show(A)}}` : `{a - b | a ∈ ${show(A)}, b ∈ B}`;
      throw new S4MError(`${show(A)} - ${show(B)}: write ${show(A)} ∖ ${show(B)} (ASCII: \\). ${shift} means Minkowski's difference ${meaning}: every element minus every element, as [2, 5] - 1 = [1, 4] and [0, 3] - [0, 1] = [-1, 3]`);
    }
    const whole = (u: Term) => u.t === 'set' && (u.name === 'R' || u.name === 'C');
    if (whole(A) || whole(B)) {
      const W = whole(A) ? A : B;
      throw new S4MError(`Non-sense: ${show(t)} is ${show(W)} itself; to take numbers out, write ${show(W)} ∖ {…}`);
    }
    // -B: each element negated.
    const negated = (u: Term): Term => {
      const I = intervalsOf(u);
      if (I) return unionOf(I.map((i) => op(i.op === 'ico' ? 'ioc' : i.op === 'ioc' ? 'ico' : i.op, times(num(-1n), i.hi), times(num(-1n), i.lo))));
      return this.scaledSet('neg', [u]) ?? u;
    };
    const right = minus ? negated(B) : B;
    // A finite set: the union of the other set shifted by each element (a set of numbers if both are finite).
    for (const [F, S] of [[A, right], [right, A]] as const) {
      if (!finite(F)) continue;
      const items = (F as Extract<Term, { t: 'op' }>).args;
      if (finite(S)) {
        const sums = items.flatMap((f) => (S as Extract<Term, { t: 'op' }>).args.map((s) => fold(op('add', f, s))));
        return op('finite', ...sums.filter((u, i) => sums.findIndex((v) => key(v) === key(u)) === i));
      }
      const shifted = items.map((f) => this.scaledSet('add', [S, f]) ?? (() => { throw new S4MError(`${show(t)}: this sum of sets is not computed`); })());
      return shifted.length === 1 ? shifted[0] : unionOf(shifted);
    }
    const lattice = (u: Term): [Term, Term] | null => {
      if (u.t === 'set' && u.name === 'Z') return [num(1n), num(0n)];
      if (u.t === 'op' && u.op === 'affset' && u.args[0].t === 'set' && u.args[0].name === 'Z') return [u.args[1], u.args[2]];
      return null;
    };
    const sum = sumOfSets(A, right, lattice);
    if (sum) return sum;
    const difference = minus ? `; for the set difference, write ${show(A)} ∖ ${show(B)} (ASCII: \\)` : '';
    throw new S4MError(`${show(t)} is the set of the ${minus ? 'differences a - b' : 'sums a + b'}, which is not computed for these sets (only for intervals, an interval and a lattice p·ℤ + b, a finite set and a set)${difference}`);
  }

  /** The elements of the finite sets in a set expression, simplified (by Giac when they are not plain numbers). */
  protected async simplifyElements(t: Term): Promise<Term> {
    if (t.t !== 'op') return t;
    if (t.op === 'finite') {
      const items: Term[] = [];
      for (const e of t.args) {
        const v = e.t === 'num' ? e : fold(e); // a number keeps its decimal writing (approx)
        // An approximated complex number (1.414 - 3.142ⅈ) is kept as written too.
        if (v.t === 'num' || (isAlgebraicForm(v) && hasDecimals(v)) || symbolsOf(v).size || this.isSet(v) || (v.t === 'op' && (v.op === 'tuple' || v.op === 'lambda'))) items.push(v);
        else {
          const st = parseStatement(await evaluate(v));
          items.push(st.kind === 'eval' ? await algebraicValue(st.expr) : v);
        }
      }
      return op('finite', ...items);
    }
    return { t: 'op', op: t.op, args: await Promise.all(t.args.map((a) => this.simplifyElements(a))) };
  }

  /**
   * a·S + b from an arithmetic operation between one set and numbers; a finite
   * set is computed element by element (2·{1, 2} = {2, 4}). Null otherwise.
   */
  protected scaledSet(o: string, args: Term[]): Term | null {
    const sets = args.filter((a) => this.isSet(a));
    if (sets.length !== 1) return null;
    const zero = num(0n), one = num(1n);
    const parts = (S: Term): [Term, Term, Term] => (S.t === 'op' && S.op === 'affset' ? [S.args[0], S.args[1], S.args[2]] : [S, one, zero]);
    const make = (S: Term, k: Term, b: Term): Term | null => {
      // An interval (or a union of them) times k plus b: its ends moved, [2, 5] - 1 = [1, 4], 2·[0, 1] = [0, 2].
      const ends = intervalsOf(S);
      // Real k and b only: ⅈℝ₊ stays a lattice-like set a·S + b.
      const real = (u: Term) => enclose(u) !== null;
      if (ends && real(k) && real(b)) {
        const negative = compare(k, num(0n)) === -1;
        if (compare(k, num(0n)) === 0) return op('finite', b);
        const flip = (o: string) => (o === 'ico' ? 'ioc' : o === 'ioc' ? 'ico' : o);
        const moved = ends.map((i) => {
          const [lo, hi] = [plus(times(k, i.lo), b), plus(times(k, i.hi), b)];
          return negative ? op(flip(i.op), hi, lo) : op(i.op, lo, hi);
        });
        return unionOf(moved);
      }
      // (I + pℤ)·k + b: the interval moved, the step scaled.
      if (S.t === 'op' && S.op === 'periodic') {
        const I = intervalsOf(S.args[0]);
        if (!I) return null;
        const negative = compare(k, num(0n)) === -1;
        const moved = I.map((i) => {
          const [lo, hi] = [plus(times(k, i.lo), b), plus(times(k, i.hi), b)];
          const flip = (o: string) => (o === 'ico' ? 'ioc' : o === 'ioc' ? 'ico' : o);
          return negative ? op(flip(i.op), hi, lo) : op(i.op, lo, hi);
        });
        return periodic(unionOf(moved), negative ? times(num(-1n), times(k, S.args[1])) : times(k, S.args[1]));
      }
      const [T, k0, b0] = parts(S);
      const kk = tidy(op('mul', k, k0)), bb = tidy(op('add', op('mul', k, b0), b));
      if (kk.t === 'num' && kk.p === 0n) return op('finite', bb);
      if (T.t === 'op' && T.op === 'finite') return op('finite', ...T.args.map((e) => fold(op('add', op('mul', kk, e), bb))));
      if (kk.t === 'num' && kk.p === kk.q && bb.t === 'num' && bb.p === 0n) return T;
      // ℝ + 1, 2ℝ, ℂ - ⅈ are ℝ or ℂ themselves: most likely ℝ ∖ {1} was meant.
      const hasImag = (u: Term): boolean => u.t === 'op' && (u.op === 'imag' || u.args.some(hasImag));
      const whole = T.t === 'set' && (T.name === 'C' || (T.name === 'R' && !hasImag(kk) && !hasImag(bb)));
      if (whole) throw new S4MError(`Non-sense: ${show(op('affset', T, kk, bb))} is ${show(T)} itself; to take numbers out, write ${show(T)} ∖ {1}`);
      return op('affset', T, kk, bb);
    };
    const [a, b] = args;
    switch (o) {
      case 'mul': return this.isSet(a) ? make(a, b, zero) : make(b, a, zero);
      case 'div': return this.isSet(a) ? make(a, fold(op('div', one, b)), zero) : null;
      case 'add': return this.isSet(a) ? make(a, one, b) : make(b, one, a);
      case 'sub': return this.isSet(a) ? make(a, one, fold(op('neg', b))) : make(b, num(-1n), a);
      case 'neg': return make(a, num(-1n), zero);
    }
    return null;
  }

  /** Whether a term denotes a set: a set construct, or an object declared as one. */
  protected isSet(t: Term): boolean {
    if (t.t === 'set') return true;
    if (t.t === 'op') return ['icc', 'ioo', 'ico', 'ioc', 'periodic', 'finite', 'Pow', 'FA', 'Fun', 'tprod', 'tpow', 'setminus', 'union', 'inter', 'solve', 'nsolve', 'affset', 'image', 'builder', 'setof'].includes(t.op);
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
   * Whether an object is a number: defined by a value that is neither a set nor
   * a function, or declared in a set of numbers (Let x ∈ ℝ, Let n ∈ ℕ).
   */
  protected isNumberObject(name: string): boolean {
    const info = this.kb.symbols.get(name);
    if (!info || info.sort !== null) return false;
    if (info.kind === 'defined' && info.value) {
      const v = info.value;
      return !isLambda(v) && !(v.t === 'op' && (v.op === 'restrict' || v.op === 'tuple' || v.op === 'rel')) && !this.isSet(v) && !(v.t === 'sym' && !this.isNumberObject(v.name));
    }
    const numbers = (S: Term): boolean => {
      if (S.t === 'set') return true;
      if (S.t !== 'op') return false;
      if (['icc', 'ioo', 'ico', 'ioc', 'affset'].includes(S.op)) return true;
      if (S.op === 'finite') return S.args.every((a) => !this.isSet(a) && !isLambda(a));
      if (['union', 'inter'].includes(S.op)) return S.args.some(numbers) && (S.op === 'inter' || S.args.every(numbers));
      if (S.op === 'setminus') return numbers(S.args[0]);
      if (S.op === 'builder') return numbers(S.args[1]);
      return false;
    };
    return this.kb.hyps.some((h) => h.prop.t === 'op' && h.prop.op === 'in' && h.prop.args[0].t === 'sym'
      && h.prop.args[0].name === name && numbers(h.prop.args[1]));
  }

  /** x(x + 1) with x a number is a product, x·(x + 1), as on paper; f(x + 1) stays an application. */
  protected numberProducts(t: Term): Term {
    if (t.t !== 'op') return t;
    const args = t.args.map((a) => this.numberProducts(a));
    // 2 (x + 1), with a space: a number before parentheses multiplies too.
    if (t.op === 'apply' && args.length === 2 && args[0].t === 'num') return op('mul', args[0], args[1]);
    if (t.op === 'apply' && args.length === 2 && args[0].t === 'sym' && this.isNumberObject(args[0].name)) {
      return op('mul', args[0], args[1]);
    }
    // (x - 1)(x + 2): brackets after an arithmetic expression of numbers multiply, as on paper.
    if (t.op === 'apply' && args.length === 2 && args[0].t === 'op' && ['add', 'sub', 'mul', 'jmul', 'div', 'pow', 'neg', 'apply'].includes(args[0].op)
      && [...symbolsOf(args[0])].every((s) => { const v = this.kb.symbols.get(s)?.value; return !v || !(isLambda(v) || this.isSet(v) || (v.t === 'op' && (v.op === 'tuple' || v.op === 'rel'))); })) {
      return op('mul', args[0], args[1]);
    }
    // A space between two objects: their product, refused between two functions or two sets.
    if (t.op === 'jmul') {
      const [a, b] = args;
      const fn = (u: Term) => isLambda(u) || (u.t === 'sym' && !!this.kb.symbols.get(u.name)?.value && isLambda(this.kb.symbols.get(u.name)!.value!));
      if (fn(a) && fn(b)) throw new S4MError(`${show(a)} ${show(b)}: two functions side by side have no meaning yet (the composition will be written ∘); for the product of their values, write ${show(a)}(x)·${show(b)}(x)`);
      if (this.isSet(a) && this.isSet(b)) throw new S4MError(`${show(a)} ${show(b)}: two sets side by side have no meaning; write ${show(a)} × ${show(b)} for their Cartesian product, or ${show(a)} ∩ ${show(b)}, ${show(a)} ∪ ${show(b)}, ${show(a)} + ${show(b)}`);
      return op('mul', a, b);
    }
    return { ...t, args };
  }

  /**
   * Primitive functions are maps with a domain: evaluating outside it is an
   * error, and so is not being able to prove that the argument is inside.
   */
  protected async checkDomains(t: Term): Promise<void> {
    if (t.t !== 'op') return;
    // solve(P), nsolve(P): P is an equation in its unknown, which solve itself deals with.
    if (t.op === 'solve' || t.op === 'nsolve') return;
    // A function's rule is checked where it is applied; an image is computed on D_f.
    if (t.op === 'lambda' || t.op === 'image' || t.op === 'restrict' || t.op === 'builder' || t.op === 'setof' || t.op === 'select') return;
    for (const a of t.args) await this.checkDomains(a);
    const [a, b] = t.args;
    if (t.op === 'fn:sqrt') {
      await this.require(op('le', num(0n), a), `√ needs ${show(a)} ≥ 0`, async () =>
        isGround(a) && a.t === 'num' ? ` In ℂ, the numbers whose square is ${show(a)} are ${await complexSquareRoots(a)}.` : '');
    }
    if (t.op === 'fn:ln') await this.require(op('lt', num(0n), a), `ln needs ${show(a)} > 0`);
    if (t.op === 'fn:arcsin' || t.op === 'fn:arccos') {
      const name = t.op.slice(3);
      await this.require(op('le', num(-1n), a), `${name} needs -1 ≤ ${show(a)} ≤ 1`);
      await this.require(op('le', a, num(1n)), `${name} needs -1 ≤ ${show(a)} ≤ 1`);
    }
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
    // A closed complex number such as 1 + ⅈ: not 0, since its imaginary part is not.
    if (t.op === 'div' && (await isNonZeroComplex(b))) return;
    if (t.op === 'div') await this.require(op('neq', b, num(0n)), `division needs ${show(b)} ≠ 0`);
  }

  /** Replaces every rounding of a closed expression by its exact value (a rational). */
  protected async resolveRounding(t: Term): Promise<Term> {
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
    // f(a), f by pieces: the piece whose condition holds at a.
    if (node.t === 'op' && node.op === 'select') {
      const chosen = await this.pieceAt(args);
      if (chosen) {
        this.note({ prop: op('eq', node, chosen.rule), kind: 'decider', label: this.piecesLabel(args[0]), children: [], text: `${show(node)} = ${show(chosen.rule)}, as ${chosen.shown}` });
        return this.resolveRounding(chosen.rule);
      }
      return { t: 'op', op: 'select', args };
    }
    // Re(z), Im(z) of a number: computed exactly by Giac.
    if (node.t === 'op' && (node.op === 'fn:re' || node.op === 'fn:im') && symbolsOf(args[0]).size === 0 && !hasVariable(args[0])) {
      try {
        const st = parseStatement(await evaluate({ t: 'op', op: node.op, args }));
        if (st.kind === 'eval') return st.expr;
      } catch {
        // left as it is
      }
    }
    // {x ∈ A | P}, A ⊆ ℝ, P solved: its simplest form ({x ∈ ℝ | x² < 4} is ]-2, 2[).
    if (node.t === 'op' && node.op === 'builder' && isRealSet(args[1])) {
      const [xv, A, P] = args;
      const parts = (u: Term): Term[] => (u.t === 'op' && u.op === 'and' ? u.args.flatMap(parts) : [u]);
      const solved = await this.domainOf((xv as { name: string }).name, A, parts(P), true);
      const listed = solved && finiteSet(solved);
      const simpler = listed ?? solved;
      if (simpler && !(simpler.t === 'op' && simpler.op === 'builder')) {
        this.note({ prop: op('eq', node, simpler), kind: 'decider', label: 'Set in comprehension, its condition solved', children: [] });
        return simpler;
      }
    }
    // {x ∈ A | P ∨ Q}: {x ∈ A | P} ∪ {x ∈ A | Q}, when each part is computed.
    if (node.t === 'op' && node.op === 'builder' && args[0].t === 'var' && args[2].t === 'op' && args[2].op === 'or') {
      const [x, A, P] = args;
      const outer = this.notes;
      this.notes = [];
      const parts: Term[] = [];
      for (const d of (P as Extract<Term, { t: 'op' }>).args) {
        const r = await this.resolveRounding(op('builder', x, A, d)).catch(() => null);
        if (!r || (r.t === 'op' && r.op === 'builder')) break;
        parts.push(r);
      }
      this.notes = outer;
      if (parts.length === (P as Extract<Term, { t: 'op' }>).args.length) {
        const joined = parts.slice(1).reduce((u, v) => op('union', u, v), parts[0]);
        const listed = finiteSet(joined);
        const result = listed ?? (await this.resolveRounding(this.resolveOperators(joined)).catch(() => joined));
        this.note({ prop: op('eq', node, result), kind: 'decider', label: `Set in comprehension: the union of ${parts.map(show).join(' and ')}, one for each part of the disjunction`, children: [] });
        return result;
      }
    }
    // {x ∈ A | x ∈ B}: A ∩ B, when it is simpler ({n ∈ ℤ | 3 ∣ n} = 3ℤ).
    if (node.t === 'op' && node.op === 'builder' && args[0].t === 'var') {
      const [x, A, P] = args;
      const name = (x as { name: string }).name;
      const free = (u: Term): boolean => !(u.t === 'var' && u.name === name) && (u.t !== 'op' || u.args.every(free));
      if (P.t === 'op' && P.op === 'in' && P.args[0].t === 'var' && P.args[0].name === name && free(P.args[1])) {
        const outer = this.notes;
        this.notes = [];
        const r = await this.resolveRounding(this.resolveOperators(op('inter', A, P.args[1]))).catch(() => null);
        this.notes = outer;
        if (r && !(r.t === 'op' && r.op === 'inter')) {
          this.note({ prop: op('eq', node, r), kind: 'decider', label: `Set in comprehension: ${show(A)} ∩ ${show(P.args[1])}`, children: [] });
          return r;
        }
      }
    }
    // {x ∈ A | x ∣ m}, m a known integer ≠ 0: x is among ±divisors(m), kept when it is in A.
    if (node.t === 'op' && node.op === 'builder' && args[0].t === 'var') {
      const [x, A, P] = args;
      // x ∣ m alone, or as one of the conditions of a conjunction (x ∣ m ∧ x > 0).
      const conjuncts = P.t === 'op' && P.op === 'and' ? P.args : [P];
      const bound = conjuncts.find((c) => c.t === 'op' && c.op === 'divides' && c.args[0].t === 'var' && c.args[0].name === (x as { name: string }).name);
      const m = bound && bound.t === 'op' ? fold(bound.args[1]) : null;
      if (m && m.t === 'num' && m.q === 1n && m.p !== 0n) {
        const ds = divisors(m.p);
        const candidates = op('finite', ...[...ds.map((d) => num(-d)).reverse(), ...ds.map((d) => num(d))]);
        const rest = conjuncts.filter((c) => c !== bound);
        const outer = this.notes;
        this.notes = [];
        const result = await this.resolveRounding(op('builder', x, candidates, rest.length ? op('and', op('in', x, A), ...rest) : op('in', x, A)));
        this.notes = outer;
        const n = m.p < 0n ? -m.p : m.p;
        const kept = [...(A.t === 'set' && A.name === 'Z' ? [] : [`in ${show(A)}`]), ...rest.map(show)];
        const within = kept.length ? `, kept when ${kept.join(' and ')}` : '';
        this.note({ prop: op('eq', node, result), kind: 'decider', label: `the divisors of ${m.p} in ℤ: ± the positive divisors of ${n} = ${this.factorText(n, 1n)}${within}`, children: [] });
        return result;
      }
    }
    // {x ∈ A | P}, A finite: P decided for each element ({x ∈ ⟦1, 20⟧ | 3 ∣ x}, {d ∈ divisors(12) | d is prime}).
    if (node.t === 'op' && node.op === 'builder' && args[0].t === 'var') {
      const listed = finiteSet(args[1]);
      if (listed && listed.t === 'op' && listed.op === 'finite' && listed.args.length <= 2000 && listed.args.every((e) => symbolsOf(e).size === 0)) {
        const name = args[0].name;
        const at = (u: Term, e: Term): Term => (u.t === 'var' && u.name === name ? e : u.t === 'op' ? { ...u, args: u.args.map((w) => at(w, e)) } : u);
        const kept: Term[] = [];
        let decided = true;
        const outer = this.notes;
        for (const e of listed.args) {
          this.notes = [];
          const a = await this.decideExpanded(at(args[2], e)).catch(() => null);
          if (!a || (a.value !== 'True' && a.value !== 'False')) { decided = false; break; }
          if (a.value === 'True') kept.push(e);
        }
        this.notes = outer;
        if (decided) {
          const result = op('finite', ...kept);
          this.note({ prop: op('eq', node, result), kind: 'decider', label: `Set in comprehension: the condition tested on each of the ${listed.args.length} elements`, children: [] });
          return result;
        }
      }
    }
    // a·ℤ + b ∩ c·ℤ + d: one lattice, one point or ∅.
    if (node.t === 'op' && node.op === 'inter') {
      const met = await this.intersectLattices(args[0], args[1]);
      if (met) {
        this.note({ prop: op('eq', node, met.set), kind: 'decider', label: met.rule, children: [] });
        return met.set;
      }
    }
    // {g(n) | n ∈ S}: listed for a finite S, a·S + b for an affine g on ℤ, ℕ, a·ℤ + b.
    if (node.t === 'op' && node.op === 'setof') {
      const [xv, e, S] = args;
      const simpler = await this.discreteImage(e, (xv as { name: string }).name, S);
      if (!(simpler.t === 'op' && simpler.op === 'setof')) return simpler;
    }
    // factor(n), divisors(n), gcd, lcm, a mod n: integer arithmetic, on known numbers.
    if (node.t === 'op' && ['ifactor', 'divisors', 'gcd', 'lcm', 'mod'].includes(node.op)) {
      const done = this.arithmetic(node, args);
      if (done) return done;
    }
    // card(A), len(p): numbers of elements.
    if (node.t === 'op' && node.op === 'aleph1') throw new S4MError('ℵ₁ is not a number: it is the least uncountable cardinal (compare it with ℵ₀, 𝔠, card(…))');
    if (node.t === 'op' && (node.op === 'card' || node.op === 'len')) return (this as unknown as { cardinal(t: Term, a: Term): Term }).cardinal(node, args[0]);
    // f(A): the image of a set, as a value.
    if (node.t === 'op' && node.op === 'image' && isLambda(args[0])) return this.imageOfSet(args[0], args[1]);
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
  protected async decimalText(e: Term, value: Term): Promise<string | undefined> {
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

  protected places(t: Term, fn: string): number {
    return this.positiveInteger(t, `${fn}: number of decimal places`, 0);
  }

  protected positiveInteger(t: Term, what: string, min: number): number {
    const MAX = 1000;
    if (t.t !== 'num' || t.q !== 1n || t.p < BigInt(min) || t.p > BigInt(MAX)) {
      throw new S4MError(`${what} must be an integer between ${min} and ${MAX} (got ${show(t)})`);
    }
    return Number(t.p);
  }

  protected async require(prop: Term, need: string, hint?: () => Promise<string>): Promise<void> {
    let a = decideProp(this.kb, prop);
    if (a.value === 'Unknown') a = (await this.decideByFactoring(prop)) ?? a; // 1/(x² - 1) with x ≠ ±1
    if (a.value === 'True') return;
    const extra = a.value === 'False' && hint ? await hint() : '';
    throw new S4MError(a.value === 'False' ? `${need}, which is false.${extra}` : `${need}, which is not proved.`);
  }

  /** Simplifications made while resolving a question, to cite in its proof. */
  protected notes: Proof[] = [];
  /**
   * factor(n), divisors(n), gcd(a, b, …), lcm(a, b, …), a mod n for known
   * numbers: the value, the computation noted as a step. Null with letters
   * (the term stays as it is).
   */
  protected arithmetic(node: Extract<Term, { t: 'op' }>, args: Term[]): Term | null {
    if (args.some((a) => a.t !== 'num')) {
      if (args.some((a) => symbolsOf(a).size || hasVariable(a))) return null;
      throw new S4MError(`${show(node)}: ${node.op === 'ifactor' ? 'an integer or a rational' : 'integers'} expected`);
    }
    const nums = args as Extract<Term, { t: 'num' }>[];
    const whole = (u: Extract<Term, { t: 'num' }>): bigint => {
      if (u.q !== 1n) throw new S4MError(`${show(node)}: ${show(u)} is not an integer`);
      return u.p;
    };
    const step = (value: Term, label: string) => {
      this.note({ prop: op('eq', node, value), kind: 'decider', label, children: [] });
      return value;
    };
    if (node.op === 'ifactor') {
      const [x] = nums;
      if (x.p === 0n) throw new S4MError('0 has no decomposition into prime factors');
      return step(x, `${show(x)} = ${this.factorText(x.p, x.q)}`);
    }
    if (node.op === 'divisors') {
      const n = whole(nums[0]);
      if (n === 0n) throw new S4MError('divisors(0): every integer divides 0, the set is not finite');
      const list = divisors(n);
      return step(op('finite', ...list.map((d) => num(d))), `the positive divisors of ${n}, from ${n < 0n ? -n : n} = ${this.factorText(n < 0n ? -n : n, 1n)}`);
    }
    if (node.op === 'mod') {
      const [a, n] = nums.map(whole);
      if (n === 0n) throw new S4MError(`${show(node)}: division by 0`);
      const { q, r } = euclid(a, n);
      const shown = (v: bigint) => (v < 0n ? `(${v})` : `${v}`);
      return step(num(r), `Euclidean division: ${a} = ${shown(n)}·${shown(q)} + ${r}, 0 ≤ ${r} < ${n < 0n ? -n : n}`);
    }
    const values = nums.map(whole);
    const g = node.op === 'gcd';
    const value = values.reduce((acc, v) => (g ? gcd(acc, v) : lcm(acc, v)), g ? 0n : 1n);
    const nonzero = values.filter((v) => v !== 0n);
    if (nonzero.length < values.length) {
      return step(num(value), g ? 'every integer divides 0' : '0 is a multiple of every integer, the only multiple of 0');
    }
    const decomposed = nonzero.map((v) => `${v < 0n ? -v : v} = ${this.factorText(v < 0n ? -v : v, 1n)}`).join(', ');
    return step(num(value), `${decomposed}: the common primes at their ${g ? 'lowest' : 'highest'} powers`);
  }

  /** p/q in prime factors: -2²·3·7, 2²·3·5⁻¹·7⁻¹; 1 is the empty product. */
  protected factorText(p: bigint, q: bigint): string {
    const sign = p < 0n ? '-' : '';
    const top = factorize(p < 0n ? -p : p);
    const bottom = q === 1n ? { factors: [] as [bigint, number][], probable: [] } : factorize(q);
    const all: [bigint, number][] = [...top.factors, ...bottom.factors.map(([f, k]) => [f, -k] as [bigint, number])].sort((a, b) => (a[0] < b[0] ? -1 : 1));
    if (all.length === 0) return `${sign}1`;
    return sign + showFactors(all);
  }

  protected note(step: Proof): void {
    if (!this.notes.some((n) => key(n.prop) === key(step.prop))) this.notes.push(step);
  }


  // Defined in the layers above (sets, functions, questions).
  protected abstract decideByFactoring(p: Term): Promise<Answer | null>;
  protected abstract decideExpanded(e: Term): Promise<Answer>;
  protected abstract discreteImage(rule: Term, x: string, domain: Term): Promise<Term>;
  protected abstract domainOf(x: string, start: Term, conditions: Term[], real: boolean): Promise<Term | null>;
  protected abstract hypothesis(prop: Term): Promise<void>;
  protected abstract imageOfSet(f: Lambda, set: Term): Promise<Term>;
  protected abstract intersectLattices(A: Term, B: Term): Promise<{ set: Term; rule: string } | null>;
  protected abstract pieceAt(args: Term[]): Promise<{ rule: Term; condition: Term; shown: string } | null>;
  protected abstract piecesAt(t: Term): Term;
  protected abstract piecesLabel(f: Term): string;
  protected abstract solutions(prop: Term, unknown: string | null, expanded?: boolean, digits?: number): Promise<Solutions>;
}
