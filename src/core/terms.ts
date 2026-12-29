/*
 * Terms: one uniform tree for mathematical objects AND propositions.
 *
 *   num   exact rational p/q
 *   sym   a declared object (x, E, f) or a free name
 *   var   a pattern variable, only inside theorems
 *   set   a predefined set (ℕ, ℤ, ℚ, ℝ, ℂ)
 *   op    everything else: arithmetic, set constructors, application,
 *         relations (∈, ⊆, ≤ …), properties ("is compact") and connectives
 *
 * A uniform tree keeps unification, substitution and printing trivial.
 */

export type SetName = 'N' | 'Z' | 'Q' | 'R' | 'C';

export type Term =
  // `decimals`: only for display, set on values given by approx (1.618 rather than 809/500).
  | { t: 'num'; p: bigint; q: bigint; decimals?: number }
  | { t: 'sym'; name: string }
  | { t: 'var'; name: string }
  | { t: 'set'; name: SetName }
  | { t: 'op'; op: string; args: Term[] };

export type Subst = Map<string, Term>;

// ------------------------------------------------------------------ builders

function gcd(a: bigint, b: bigint): bigint {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}

export function num(p: bigint, q: bigint = 1n): Term {
  if (q === 0n) throw new Error('Division by zero');
  if (q < 0n) { p = -p; q = -q; }
  const g = gcd(p, q) || 1n;
  return { t: 'num', p: p / g, q: q / g };
}

export const op = (o: string, ...args: Term[]): Term => ({ t: 'op', op: o, args });
export const sym = (name: string): Term => ({ t: 'sym', name });

/** Relations, properties and connectives: the terms that are propositions. */
const PROP_OPS = new Set(['in', 'notin', 'subseteq', 'subsetneq', 'lt', 'le', 'gt', 'ge', 'eq', 'neq', 'not', 'and', 'or', 'implies']);
export function isProp(t: Term): boolean {
  return t.t === 'op' && (PROP_OPS.has(t.op) || t.op.startsWith('is:'));
}

// ------------------------------------------------------------------ constant folding

/** Folds arithmetic on numbers: 1/2 becomes the rational ½, 3 - 5 becomes -2. */
export function fold(t: Term): Term {
  if (t.t === 'num') {
    // Reduced form: 3.0 is read as 30/10, which is 3. A value given by approx keeps its decimal writing.
    const r = num(t.p, t.q);
    return t.decimals === undefined ? r : { ...(r as { t: 'num'; p: bigint; q: bigint }), decimals: t.decimals };
  }
  if (t.t !== 'op') return t;
  const args = t.args.map(fold);
  const n = args.every((a) => a.t === 'num') ? (args as Extract<Term, { t: 'num' }>[]) : null;
  if (n) {
    switch (t.op) {
      case 'add': return num(n[0].p * n[1].q + n[1].p * n[0].q, n[0].q * n[1].q);
      case 'sub': return num(n[0].p * n[1].q - n[1].p * n[0].q, n[0].q * n[1].q);
      case 'mul': return num(n[0].p * n[1].p, n[0].q * n[1].q);
      case 'div':
        // 1/0 is left as is: the engine reports it with a clear message.
        if (n[1].p === 0n) break;
        return num(n[0].p * n[1].q, n[0].q * n[1].p);
      case 'neg': return num(-n[0].p, n[0].q);
      case 'pow':
        if (n[1].q === 1n && n[1].p >= 0n) return num(n[0].p ** n[1].p, n[0].q ** n[1].p);
    }
  }
  return { t: 'op', op: t.op, args };
}

/**
 * A rational written with exactly `places` decimals (2.50 for places = 2).
 * Only meaningful when 10^places is a multiple of the denominator.
 */
export function formatDecimal(t: Term, places: number): string {
  if (t.t !== 'num') return show(t);
  const scaled = (t.p * 10n ** BigInt(places)) / t.q;
  const sign = scaled < 0n ? '-' : '';
  const digits = (scaled < 0n ? -scaled : scaled).toString().padStart(places + 1, '0');
  return places === 0 ? sign + digits : `${sign}${digits.slice(0, -places)}.${digits.slice(-places)}`;
}

// ------------------------------------------------------------------ keys and printing

/** Canonical string: two terms are identical iff their keys are equal. */
export function key(t: Term): string {
  switch (t.t) {
    case 'num': return t.q === 1n ? `${t.p}` : `${t.p}/${t.q}`;
    case 'sym': return t.name;
    case 'var': return `?${t.name}`;
    case 'set': return `#${t.name}`;
    case 'op': return `${t.op}(${t.args.map(key).join(',')})`;
  }
}

const SET_GLYPH: Record<SetName, string> = { N: 'ℕ', Z: 'ℤ', Q: 'ℚ', R: 'ℝ', C: 'ℂ' };
const REL_GLYPH: Record<string, string> = {
  in: '∈', notin: '∉', subseteq: '⊆', subsetneq: '⊊', lt: '<', le: '≤', gt: '>', ge: '≥', eq: '=', neq: '≠',
};
const PREC: Record<string, number> = {
  implies: 1, or: 2, and: 3, not: 4, add: 6, sub: 6, union: 6, setminus: 6, mul: 7, div: 7, inter: 7, neg: 8, pow: 9,
};

function wrap(child: Term, parentPrec: number): string {
  const s = show(child);
  const p = child.t === 'op' ? PREC[child.op] ?? 10 : 10;
  return p < parentPrec || (p === parentPrec && parentPrec === 9) ? `(${s})` : s;
}

/** Unicode rendering, as a mathematician would write it. */
export function show(t: Term): string {
  switch (t.t) {
    case 'num':
      // A value given by approx keeps its decimal writing, trailing zeros dropped.
      if (t.decimals !== undefined) {
        const text = formatDecimal({ t: 'num', p: t.p, q: t.q }, t.decimals);
        return text.includes('.') ? text.replace(/\.?0+$/, '') : text;
      }
      return t.q === 1n ? `${t.p}` : `${t.p}/${t.q}`;
    case 'sym': return t.name;
    case 'var': return t.name;
    case 'set': return SET_GLYPH[t.name];
    case 'op': {
      const a = t.args;
      if (REL_GLYPH[t.op]) return `${show(a[0])} ${REL_GLYPH[t.op]} ${show(a[1])}`;
      if (t.op.startsWith('is:')) return `${show(a[0])} is ${t.op.slice(3)}`;
      switch (t.op) {
        case 'not': {
          // ¬(x = 1) is written x ≠ 1, ¬(x ∈ E) is written x ∉ E; other relations keep ¬( ).
          const inner = a[0];
          if (inner.t === 'op' && inner.op === 'eq') return `${show(inner.args[0])} ≠ ${show(inner.args[1])}`;
          if (inner.t === 'op' && inner.op === 'in') return `${show(inner.args[0])} ∉ ${show(inner.args[1])}`;
          if (inner.t === 'op' && inner.op === 'subseteq') return `${show(inner.args[0])} ⊈ ${show(inner.args[1])}`;
          if (inner.t === 'op' && (REL_GLYPH[inner.op] || inner.op.startsWith('is:'))) return `¬(${show(inner)})`;
          return `¬${wrap(inner, 5)}`;
        }
        case 'and': return `${wrap(a[0], 3)} ∧ ${wrap(a[1], 3)}`;
        case 'or': return `${wrap(a[0], 2)} ∨ ${wrap(a[1], 2)}`;
        case 'implies': return `${wrap(a[0], 2)} ⇒ ${wrap(a[1], 1)}`;
        case 'add': return `${wrap(a[0], 6)} + ${wrap(a[1], 7)}`;
        case 'sub': return `${wrap(a[0], 6)} - ${wrap(a[1], 7)}`;
        // A number times ⅈ is written as on paper: 2ⅈ, 0.866ⅈ.
        case 'mul': return a[0].t === 'num' && a[1].t === 'op' && a[1].op === 'imag'
          ? `${show(a[0])}ⅈ` : `${wrap(a[0], 7)}·${wrap(a[1], 8)}`;
        case 'div': return `${wrap(a[0], 7)}/${wrap(a[1], 8)}`;
        case 'neg': return a[0].t === 'op' && a[0].op === 'inf' ? '-∞' : `-${wrap(a[0], 8)}`;
        case 'inf': return '+∞';
        case 'imag': return 'ⅈ';
        case 'solve': return `solve(${show(a[0])}${a[1] ? ` for ${show(a[1])}` : ''})`;
        case 'nsolve': return `nsolve(${show(a[0])}${a[2] ? ` for ${show(a[2])}` : ''}${a[1] && key(a[1]) !== '10' ? `, ${show(a[1])}` : ''})`;
        case 'pow': return `${wrap(a[0], 9)}^${wrap(a[1], 9)}`;
        case 'apply': return `${show(a[0])}(${a.slice(1).map(show).join(', ')})`;
        case 'Pow': return `𝒫(${show(a[0])})`;
        case 'FA': return `𝓕_A(${show(a[0])} → ${show(a[1])})`;
        case 'Fun': return `𝓕(${show(a[0])} → ${show(a[1])})`;
        case 'icc': return `[${show(a[0])}, ${show(a[1])}]`;
        case 'ioo': return isZero(a[0]) && isPlusInf(a[1]) ? 'ℝ₊*' : `]${show(a[0])}, ${show(a[1])}[`;
        case 'ico': return isZero(a[0]) && isPlusInf(a[1]) ? 'ℝ₊' : `[${show(a[0])}, ${show(a[1])}[`;
        case 'ioc': return `]${show(a[0])}, ${show(a[1])}]`;
        case 'finite': return a.length ? `{${a.map(show).join(', ')}}` : '∅';
        case 'union': return `${wrap(a[0], 6)} ∪ ${wrap(a[1], 7)}`;
        case 'setminus':
          // S ∖ {0} is written S*.
          if (a[0].t === 'set' && a[1].t === 'op' && a[1].op === 'finite' && a[1].args.length === 1 && isZero(a[1].args[0])) return `${show(a[0])}*`;
          return `${wrap(a[0], 6)} ∖ ${wrap(a[1], 7)}`;
        case 'inter':
          // S ∩ [0, +∞[ is written S₊, S ∩ ]0, +∞[ is written S₊*.
          if (a[0].t === 'set' && a[1].t === 'op' && (a[1].op === 'ico' || a[1].op === 'ioo') && isZero(a[1].args[0]) && isPlusInf(a[1].args[1])) {
            return `${show(a[0])}₊${a[1].op === 'ioo' ? '*' : ''}`;
          }
          return `${wrap(a[0], 7)} ∩ ${wrap(a[1], 8)}`;
        case 'pi': return 'π';
        case 'euler': return 'ⅇ';
      }
      if (t.op === 'fn:sqrt') {
        // √2, √x, √π without parentheses; √(x + 1) with them.
        const r = a[0];
        const atom = (r.t === 'num' && r.q === 1n && r.p >= 0n) || r.t === 'sym' || r.t === 'var' || (r.t === 'op' && (r.op === 'pi' || r.op === 'euler'));
        return atom ? `√${show(r)}` : `√(${show(r)})`;
      }
      if (t.op === 'fn:abs') return `|${show(a[0])}|`;
      if (t.op.startsWith('fn:')) {
        // The default second argument is not shown: round(x) rather than round(x, 0), approx(π) rather than approx(π, 10).
        const fn = t.op.slice(3);
        const d = a[1];
        const isDefault = d?.t === 'num' && d.q === 1n && ((fn === 'approx' && d.p === 10n) || (['round', 'floor', 'ceil'].includes(fn) && d.p === 0n));
        return `${fn}(${(isDefault ? a.slice(0, 1) : a).map(show).join(', ')})`;
      }
      return `${t.op}(${a.map(show).join(', ')})`;
    }
  }
}

// ------------------------------------------------------------------ traversal

export function isGround(t: Term): boolean {
  if (t.t === 'var') return false;
  return t.t !== 'op' || t.args.every(isGround);
}

export function symbolsOf(t: Term, out = new Set<string>()): Set<string> {
  if (t.t === 'sym') out.add(t.name);
  if (t.t === 'op') t.args.forEach((a) => symbolsOf(a, out));
  return out;
}

export function substitute(t: Term, s: Subst): Term {
  switch (t.t) {
    case 'var': {
      const v = s.get(t.name);
      return v ? substitute(v, s) : t;
    }
    case 'op': return fold({ t: 'op', op: t.op, args: t.args.map((a) => substitute(a, s)) });
    default: return t;
  }
}

/** Replaces declared symbols by values (used to plug witnesses in). */
export function replaceSymbols(t: Term, values: Map<string, Term>): Term {
  if (t.t === 'sym') return values.get(t.name) ?? t;
  if (t.t === 'op') return fold({ t: 'op', op: t.op, args: t.args.map((a) => replaceSymbols(a, values)) });
  return t;
}

// ------------------------------------------------------------------ unification

function walk(t: Term, s: Subst): Term {
  while (t.t === 'var' && s.has(t.name)) t = s.get(t.name)!;
  return t;
}

function occurs(name: string, t: Term, s: Subst): boolean {
  t = walk(t, s);
  if (t.t === 'var') return t.name === name;
  return t.t === 'op' && t.args.some((a) => occurs(name, a, s));
}

/** Most general unifier of a and b extending s, or null. */
export function unify(a: Term, b: Term, s: Subst): Subst | null {
  a = walk(a, s);
  b = walk(b, s);
  if (a.t === 'var') {
    if (b.t === 'var' && b.name === a.name) return s;
    if (occurs(a.name, b, s)) return null;
    return new Map(s).set(a.name, b);
  }
  if (b.t === 'var') return unify(b, a, s);
  if (a.t !== b.t) return null;
  if (a.t === 'op') {
    const bo = b as Extract<Term, { t: 'op' }>;
    if (a.op !== bo.op || a.args.length !== bo.args.length) return null;
    let cur: Subst | null = s;
    for (let i = 0; i < a.args.length && cur; i++) cur = unify(a.args[i], bo.args[i], cur);
    return cur;
  }
  return key(a) === key(b) ? s : null;
}

let renameCounter = 0;
/** Fresh copies of pattern variables, so two uses of a theorem never clash. */
export function renamer(): (t: Term) => Term {
  const suffix = `#${++renameCounter}`;
  const go = (t: Term): Term => {
    if (t.t === 'var') return { t: 'var', name: t.name + suffix };
    if (t.t === 'op') return { t: 'op', op: t.op, args: t.args.map(go) };
    return t;
  };
  return go;
}

/** Internal normal form of relations: a > b is handled as b < a, a ∉ E as ¬(a ∈ E). */
export function canonical(p: Term): Term {
  if (p.t !== 'op') return p;
  const a = p.args.map(canonical);
  switch (p.op) {
    case 'gt': return op('lt', a[1], a[0]);
    case 'ge': return op('le', a[1], a[0]);
    case 'notin': return op('not', op('in', a[0], a[1]));
    case 'neq': return op('not', op('eq', a[0], a[1]));
  }
  return { t: 'op', op: p.op, args: a };
}

/** A polynomial: numbers, objects, + − ·, natural powers (and division by a number). */
export function isPolynomial(t: Term): boolean {
  if (t.t === 'num' || t.t === 'sym') return true;
  if (t.t !== 'op') return false;
  switch (t.op) {
    case 'add': case 'sub': case 'mul': case 'neg': return t.args.every(isPolynomial);
    case 'div': return isPolynomial(t.args[0]) && t.args[1].t === 'num';
    case 'pow': return isPolynomial(t.args[0]) && t.args[1].t === 'num' && t.args[1].q === 1n && t.args[1].p >= 0n;
  }
  return false;
}


function isZero(t: Term): boolean {
  return t.t === 'num' && t.p === 0n;
}

function isPlusInf(t: Term): boolean {
  return t.t === 'op' && t.op === 'inf';
}
