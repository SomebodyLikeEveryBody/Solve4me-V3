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
const PROP_OPS = new Set(['in', 'notin', 'subseteq', 'subsetneq', 'lt', 'le', 'gt', 'ge', 'eq', 'neq', 'not', 'and', 'or', 'implies', 'monotone', 'bounded', 'regular', 'regularAt', 'signed', 'convex', 'divides']);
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
  // A computation on numbers written with decimals gives a decimal when it is one: 0.1 + 0.2 is 0.3.
  if (n && n.some((a) => a.decimals !== undefined)) {
    const r = fold({ t: 'op', op: t.op, args: n.map(({ t: _, p, q }) => ({ t: 'num' as const, p, q })) });
    return decimalsAsWritten(r, true);
  }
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
 * The numbers of a term that are decimal numbers (their denominator divides a
 * power of 10) written with their decimals, when `decimals` is true: 33/100 is
 * shown 0.33. Integers and other rationals (1/3) are left as they are.
 */
export function decimalsAsWritten(t: Term, decimals: boolean): Term {
  if (!decimals) return t;
  if (t.t === 'op') return { ...t, args: t.args.map((a) => decimalsAsWritten(a, true)) };
  if (t.t !== 'num' || t.q === 1n || t.decimals !== undefined) return t;
  let q = t.q;
  let places = 0;
  let twos = 0;
  let fives = 0;
  while (q % 2n === 0n) { q /= 2n; twos++; }
  while (q % 5n === 0n) { q /= 5n; fives++; }
  if (q !== 1n) return t;
  places = Math.max(twos, fives);
  return { ...t, decimals: places };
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
  in: '∈', notin: '∉', subseteq: '⊆', subsetneq: '⊊', lt: '<', le: '≤', gt: '>', ge: '≥', eq: '=', neq: '≠', divides: '∣',
};
const PREC: Record<string, number> = {
  implies: 1, or: 2, and: 3, not: 4, add: 6, sub: 6, union: 6, setminus: 6, mul: 7, div: 7, mod: 7, inter: 7, neg: 8, pow: 9,
};

function wrap(child: Term, parentPrec: number): string {
  const s = show(child);
  // a·S + b: a sum when shifted (ℝ ∖ (πℤ + π/2)), a product otherwise (ℝ ∖ 2ℤ).
  const shifted = (u: Extract<Term, { t: 'op' }>) => !(u.args[2]?.t === 'num' && u.args[2].p === 0n);
  const p = child.t === 'op' ? (child.op === 'affset' ? (shifted(child) ? 6 : 8) : PREC[child.op] ?? 10) : 10;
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
      if (t.op.startsWith('is:')) {
        const said: Record<string, string> = { lefttotal: 'left-total', righttotal: 'right-total', equivalence: 'an equivalence', order: 'an order', strictorder: 'a strict order', totalorder: 'a total order' };
        return `${show(a[0])} is ${said[t.op.slice(3)] ?? t.op.slice(3)}`;
      }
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
        case 'and': {
          // a < b ∧ b ≤ c is written a < b ≤ c.
          const [l, r] = a;
          const SIGN: Record<string, string> = { lt: '<', le: '≤' };
          if (l.t === 'op' && r.t === 'op' && SIGN[l.op] && SIGN[r.op] && key(l.args[1]) === key(r.args[0])) {
            return `${show(l.args[0])} ${SIGN[l.op]} ${show(l.args[1])} ${SIGN[r.op]} ${show(r.args[1])}`;
          }
          return `${wrap(a[0], 3)} ∧ ${wrap(a[1], 3)}`;
        }
        case 'or': return `${wrap(a[0], 2)} ∨ ${wrap(a[1], 2)}`;
        case 'implies': return `${wrap(a[0], 2)} ⇒ ${wrap(a[1], 1)}`;
        case 'add': return `${wrap(a[0], 6)} + ${wrap(a[1], 7)}`;
        case 'sub': return `${wrap(a[0], 6)} - ${wrap(a[1], 7)}`;
        // A number times ⅈ is written as on paper: 2ⅈ, 0.866ⅈ.
        case 'mul': {
          if (a[0].t === 'num' && a[1].t === 'op' && a[1].op === 'imag') return `${show(a[0])}ⅈ`;
          // ⅈ before a radical or a constant, as on paper: ⅈ√3, 2ⅈπ, ⅈ(1 + √2).
          const imaginary = (u: Term) => u.t === 'op' && (u.op === 'imag' || (u.op === 'mul' && u.args[0].t === 'num' && u.args[1].t === 'op' && u.args[1].op === 'imag'));
          const glued = (u: Term) => u.t === 'op' && ['fn:sqrt', 'pi', 'euler'].includes(u.op);
          if (imaginary(a[0]) && glued(a[1])) return `${show(a[0])}${show(a[1])}`;
          if (imaginary(a[0]) && a[1].t === 'op' && (a[1].op === 'add' || a[1].op === 'sub')) return `${show(a[0])}(${show(a[1])})`;
          return `${wrap(a[0], 7)}·${wrap(a[1], 8)}`;
        }
        case 'div': return `${wrap(a[0], 7)}/${wrap(a[1], 8)}`;
        case 'neg': return a[0].t === 'op' && a[0].op === 'inf' ? '-∞' : `-${wrap(a[0], 8)}`;
        case 'inf': return '+∞';
        case 'imag': return 'ⅈ';
        case 'solve': return `solve(${show(a[0])}${a[1] ? ` for ${show(a[1])}` : ''})`;
        case 'nsolve': return `nsolve(${show(a[0])}${a[2] ? ` for ${show(a[2])}` : ''}${a[1] && key(a[1]) !== '10' ? `, ${show(a[1])}` : ''})`;
        // A negative or fractional base is put in parentheses: (-1)^4, (1/2)^3.
        case 'pow': {
          // An exponent that is a fraction or negative is written in parentheses: ⅇ^(1/2), h^(-1/2).
          const e = a[1].t === 'num' && (a[1].q !== 1n || a[1].p < 0n) ? `(${show(a[1])})` : wrap(a[1], 9);
          return a[0].t === 'num' && (a[0].p < 0n || a[0].q !== 1n) ? `(${show(a[0])})^${e}` : `${wrap(a[0], 9)}^${e}`;
        }
        case 'apply': return `${show(a[0])}(${a.slice(1).map(show).join(', ')})`;
        case 'tuple': return a.length === 1 ? `(${show(a[0])},)` : `(${a.map(show).join(', ')})`;
        // A × B × C (n-ary); (A × B) × C, a product of two, keeps its brackets.
        case 'tprod': return a.map((u) => (u.t === 'op' && ['tprod', 'union', 'setminus', 'add', 'sub'].includes(u.op) ? `(${show(u)})` : show(u))).join(' × ');
        case 'tpow': return `${wrap(a[0], 9)}${a[1].t === 'num' && a[1].q === 1n && a[1].p >= 0n ? [...String(a[1].p)].map((c) => '⁰¹²³⁴⁵⁶⁷⁸⁹'[+c]).join('') : `^${wrap(a[1], 9)}`}`;
        // card(ℕ) is ℵ₀, card(ℝ) is 𝔠, the power of the continuum.
        case 'rel': return `Rel(${show(a[0])} → ${show(a[1])}, ${show(a[2])})`;
        case 'relmake': return a.length === 1 ? `Rel(${show(a[0])})` : `Rel(${show(a[0])} → ${show(a[1])}, ${show(a[2])})`;
        case 'relcompl': return `¬${a[0].t === 'sym' ? show(a[0]) : `(${show(a[0])})`}`;
        case 'relgraph': return `GR(${show(a[0])})`;
        case 'reldl': return a[0].t === 'sym' ? `DL_${show(a[0])}` : `DL(${show(a[0])})`;
        case 'reldr': return a[0].t === 'sym' ? `DR_${show(a[0])}` : `DR(${show(a[0])})`;
        case 'relclass': return a[0].t === 'sym' ? `[${show(a[1])}]_${show(a[0])}` : `[${show(a[1])}]_(${show(a[0])})`;
        // x R y as written, not as the product x·R·y it is read as.
        case 'holds': {
          const e = a[0];
          if (e.t === 'op' && e.op !== 'apply' && e.args[0].t === 'op') return `${show(e.args[0].args[0])} ${show(e.args[0].args[1])} ${show(e.args[1])}`;
          return show(e);
        }
        case 'card': return a[0].t === 'set' && a[0].name === 'N' ? 'ℵ₀' : a[0].t === 'set' && a[0].name === 'R' ? '𝔠' : `card(${show(a[0])})`;
        case 'aleph1': return 'ℵ₁';
        case 'len': return `len(${show(a[0])})`;
        case 'ifactor': return `factor(${show(a[0])})`;
        case 'divisors': return `divisors(${show(a[0])})`;
        case 'gcd': case 'lcm': return `${t.op}(${a.map(show).join(', ')})`;
        case 'mod': return `${wrap(a[0], 7)} mod ${wrap(a[1], 8)}`;
        case 'Pow': return `𝒫(${show(a[0])})`;
        case 'FA': return `𝓕_A(${show(a[0])} → ${show(a[1])})`;
        case 'Fun': return `𝓕(${show(a[0])} → ${show(a[1])})`;
        case 'icc': return `[${show(a[0])}, ${show(a[1])}]`;
        case 'ioo': return isZero(a[0]) && isPlusInf(a[1]) ? 'ℝ₊*' : `]${show(a[0])}, ${show(a[1])}[`;
        case 'ico': return isZero(a[0]) && isPlusInf(a[1]) ? 'ℝ₊' : `[${show(a[0])}, ${show(a[1])}[`;
        case 'ioc': return `]${show(a[0])}, ${show(a[1])}]`;
        case 'finite': return a.length ? `{${a.map(show).join(', ')}}` : '∅';
        case 'union': {
          // (2πℤ + π/6) ∪ (2πℤ + 5π/6): a shifted lattice or a periodic set in parentheses on both sides.
          const shifted = (u: Term) => u.t === 'op' && (u.op === 'periodic' || (u.op === 'affset' && !(u.args[2].t === 'num' && u.args[2].p === 0n)));
          const side = (u: Term, prec: number) => (shifted(u) ? `(${show(u)})` : wrap(u, prec));
          return `${side(a[0], 6)} ∪ ${side(a[1], 7)}`;
        }
        case 'setminus':
          // S ∖ {0} is written S*.
          if (a[0].t === 'set' && a[1].t === 'op' && a[1].op === 'finite' && a[1].args.length === 1 && isZero(a[1].args[0])) return `${show(a[0])}*`;
          return `${wrap(a[0], 6)} ∖ ${wrap(a[1], 7)}`;
        case 'inter':
          // [a, b] ∩ ℤ (as written ⟦a, b⟧) is written ⟦a, b⟧; ]a, b[ ∩ ℤ is ⟧a, b⟦. With ℕ, the same
          // when a ≥ 0 is a number ([1, n] ∩ ℕ is ⟦1, n⟧); a < 0 starts it at 0 ([-2, n] ∩ ℕ is ⟦0, n⟧).
          {
            const [I, S] = a[0].t === 'set' ? [a[1], a[0]] : [a[0], a[1]];
            const sixth = !(a[0].t === 'set' && (a[1].t === 'op' && (a[1].op === 'ico' || a[1].op === 'ioo') && isZero(a[1].args[0]) && isPlusInf(a[1].args[1])));
            if (sixth && S.t === 'set' && (S.name === 'Z' || S.name === 'N') && I.t === 'op' && ['icc', 'ico', 'ioc', 'ioo'].includes(I.op)) {
              let [lo, hi] = I.op === 'icc' ? ['⟦', '⟧'] : I.op === 'ico' ? ['⟦', '⟦'] : I.op === 'ioc' ? ['⟧', '⟧'] : ['⟧', '⟦'];
              let from: Term | null = I.args[0];
              const f0: Term = I.args[0];
              const lower = f0.t === 'num' ? f0 : f0.t === 'op' && f0.op === 'neg' && f0.args[0].t === 'num' ? { t: 'num' as const, p: -f0.args[0].p, q: f0.args[0].q } : null;
              const minusInf = f0.t === 'op' && f0.op === 'neg' && f0.args[0].t === 'op' && f0.args[0].op === 'inf';
              if (S.name === 'N') {
                if (lower && lower.p < 0n) [from, lo] = [{ t: 'num', p: 0n, q: 1n }, '⟦'];
                else if (minusInf) [from, lo] = [{ t: 'num', p: 0n, q: 1n }, '⟦'];
                else if (!lower) from = null; // [a, n] ∩ ℕ, a unknown: as written
              }
              if (from) return `${lo}${show(from)}, ${show(I.args[1])}${hi}`;
            }
          }
          // S ∩ [0, +∞[ is written S₊, S ∩ ]0, +∞[ is written S₊*.
          if (a[0].t === 'set' && a[1].t === 'op' && (a[1].op === 'ico' || a[1].op === 'ioo') && isZero(a[1].args[0]) && isPlusInf(a[1].args[1])) {
            return `${show(a[0])}₊${a[1].op === 'ioo' ? '*' : ''}`;
          }
          const periodicSide = (u: Term, prec: number) => (u.t === 'op' && u.op === 'periodic' ? `(${show(u)})` : wrap(u, prec));
          return `${periodicSide(a[0], 7)} ∩ ${periodicSide(a[1], 8)}`;
        case 'pi': return 'π';
        case 'lambda': {
          // ƒ(A → B, x ↦ g(x)); deduced sets not yet computed are left out: ƒ(x ↦ g(x)).
          const [x, body, start, arrival] = a;
          const bare = (u: Term): Term => (u.t === 'var' && x.t === 'var' && u.name === x.name ? { t: 'sym', name: u.name } : u.t === 'op' ? { ...u, args: u.args.map(bare) } : u);
          const rule = `${show(bare(x))} ↦ ${show(bare(body))}`;
          const auto = (u: Term) => u.t === 'op' && u.op === 'auto';
          if (auto(start) && auto(arrival)) {
            const within = [start, arrival].map((u) => (u as Extract<Term, { t: 'op' }>).args[0]);
            const plain = within.every((u) => u.t === 'set' && u.name === 'R');
            return plain ? `ƒ(${rule})` : `ƒ(${rule} within ${show(within[0])} → ${show(within[1])})`;
          }
          return `ƒ(${show(start)} → ${show(arrival)}, ${rule})`;
        }
        case 'auto': return show(a[0]);
        case 'pieces': return a.map(show).join(', ');
        case 'select': return `${a[0].t === 'var' ? a[0].name : show(a[0])}(${show(a[1])})`; // f(t), f by pieces, its piece not known yet
        case 'piece': return a[1].t === 'op' && a[1].op === 'otherwise' ? `${show(a[0])} otherwise` : `${show(a[0])} if ${show(a[1])}`;
        case 'affset': {
          // a·S + b: 2ℤ, 2ℤ + 1, ⅈℝ₊, πℤ + π/2.
          const [S, k, b] = a;
          const one = (u: Term, v: bigint) => u.t === 'num' && u.p === v && u.q === 1n;
          const constant = (u: Term) => u.t === 'op' && (u.op === 'imag' || u.op === 'pi' || u.op === 'euler');
          const coefficient = one(k, 1n) ? '' : one(k, -1n) ? '-' : k.t === 'num' && k.q === 1n ? show(k)
            : constant(k) ? show(k)
            : k.t === 'op' && k.op === 'mul' && k.args[0].t === 'num' && k.args[0].q === 1n && constant(k.args[1]) ? `${show(k.args[0])}${show(k.args[1])}` // 2πℤ
            : `(${show(k)})`;
          const main = `${coefficient}${show(S)}`;
          if (b.t === 'num' && b.p === 0n) return main;
          if (b.t === 'num' && b.p < 0n) return `${main} - ${show({ ...b, p: -b.p })}`;
          // 2πℤ - π/6 rather than 2πℤ + -π/6 (not for a sum: 2πℤ + (-1 + π)).
          const text = show(b);
          if (text.startsWith('-') && !(b.t === 'op' && (b.op === 'add' || b.op === 'sub'))) return `${main} - ${text.slice(1)}`;
          return `${main} + ${text}`;
        }
        case 'signs': return a[1].t === 'op' && a[1].op === 'keep' ? `signs(${show(a[0])})` : `signs(${show(a[0])}, on ${show(a[1])})`;
        case 'asymptotes': return a[1].t === 'op' && a[1].op === 'keep' ? `asymptotes(${show(a[0])})` : `asymptotes(${show(a[0])}, on ${show(a[1])})`;
        case 'graph': {
          const fs = [a[0], ...a.slice(2)].map(show).join(', ');
          return a[1].t === 'op' && a[1].op === 'keep' ? `graph(${fs})` : `graph(${fs}, on ${show(a[1])})`;
        }
        case 'jmul': return show({ ...t, op: 'mul' }); // a product written with a space, before the engine reads it
        case 'variations': return a[1].t === 'op' && a[1].op === 'keep' ? `variations(${show(a[0])})` : `variations(${show(a[0])}, on ${show(a[1])})`;
        case 'fmax': case 'fmin': {
          const name = t.op === 'fmax' ? 'max' : 'min';
          return a[1].t === 'op' && a[1].op === 'keep' ? `${name}(${show(a[0])})` : `${name}(${show(a[0])}, ${show(a[1])})`;
        }
        case 'regular': return `${show(a[0])} is ${a[2].t === 'num' && a[2].p === 1n ? 'differentiable' : 'continuous'} on ${show(a[1])}`;
        case 'bounded': {
          const d = a[2].t === 'num' ? (a[2].p > 0n ? ' above' : a[2].p < 0n ? ' below' : '') : '';
          return `${show(a[0])} is bounded${d}${a[1].t === 'op' && a[1].op === 'keep' ? '' : ` on ${show(a[1])}`}`;
        }
        case 'monotone': {
          const d = a[2].t === 'num' ? a[2].p : 1n;
          return `${show(a[0])} is ${a[3].t === 'num' && a[3].p === 1n ? 'strictly ' : ''}${d === 1n ? 'increasing' : d === -1n ? 'decreasing' : d === 2n ? 'monotonic' : 'constant'} on ${show(a[1])}`;
        }
        case 'signed': {
          const k = a[2].t === 'num' ? a[2].p : 1n;
          return `${show(a[0])} is ${k === 1n ? 'positive' : k === -1n ? 'negative' : k === 2n ? 'nonnegative' : 'nonpositive'}${a[1].t === 'op' && a[1].op === 'keep' ? '' : ` on ${show(a[1])}`}`;
        }
        case 'compose': {
          // f ∘ g ∘ h without brackets (it is associative); brackets around anything but a name or ƒ(…).
          const part = (u: Term, left: boolean) => (u.t !== 'op' || u.op === 'lambda' || u.op === 'tuple' || (left && u.op === 'compose') ? show(u) : `(${show(u)})`);
          return `${part(a[0], true)} ∘ ${part(a[1], false)}`;
        }
        case 'tangent': return `tangent(${show(a[0])}, ${show(a[1])})`;
        case 'convex': return `${show(a[0])} is ${a[2].t === 'num' && a[2].p < 0n ? 'concave' : 'convex'}${a[1].t === 'op' && a[1].op === 'keep' ? '' : ` on ${show(a[1])}`}`;
        case 'regularAt': return `${show(a[0])} is ${a[2].t === 'num' && a[2].p === 1n ? 'differentiable' : 'continuous'} at ${show(a[1])}`;
        case 'lim': {
          // lim(g, x → a⁺)
          const side = a[3].t === 'num' ? (a[3].p > 0n ? '⁺' : a[3].p < 0n ? '⁻' : '') : '';
          return `lim(${show(a[0])}, ${show(a[1])} → ${showPoint(a[2])}${side})`;
        }
        case 'limf': {
          const side = a[2].t === 'num' ? (a[2].p > 0n ? '⁺' : a[2].p < 0n ? '⁻' : '') : '';
          return `lim(${show(a[0])}, ${showPoint(a[1])}${side})`;
        }
        case 'deriv': {
          // ∂f, ∂^2f, ∂(x^2 + 1)
          const order = a[1].t === 'num' && a[1].p !== 1n ? `^${show(a[1])}` : '';
          const arg = a[0].t === 'sym' || (a[0].t === 'op' && a[0].op === 'deriv') ? show(a[0]) : `(${show(a[0])})`;
          return `∂${order}${arg}`;
        }
        case 'pderiv': {
          const order = a[2].t === 'num' && a[2].p !== 1n ? `^${show(a[2])}` : '';
          return `∂_${show(a[1])}${order}(${show(a[0])})`;
        }
        case 'periodic': {
          // I + pℤ: ]π/6, 5π/6[ + 2πℤ, (]0, 1[ ∪ ]2, 3[) + 4ℤ.
          const lattice = show({ t: 'op', op: 'affset', args: [{ t: 'set', name: 'Z' }, a[1], { t: 'num', p: 0n, q: 1n }] });
          const base = a[0].t === 'op' && a[0].op === 'union' ? `(${show(a[0])})` : show(a[0]);
          return `${base} + ${lattice}`;
        }
        case 'restrict': return a[2].t === 'op' && a[2].op === 'keep' ? `${show(a[0])}|_${show(a[1])}` : `ƒ(${show(a[1])} → ${show(a[2])}, ${show(a[0])})`;
        case 'image': return `${show(a[0])}(${show(a[1])})`;
        case 'dom': return a[0].t === 'sym' ? `D_${a[0].name}` : `dom(${show(a[0])})`;
        case 'imof': return a[0].t === 'sym' ? `Im_${a[0].name}` : `im(${show(a[0])})`;
        case 'srcof': return a[0].t === 'sym' ? `Src_${a[0].name}` : `src(${show(a[0])})`;
        case 'tgtof': return a[0].t === 'sym' ? `Tgt_${a[0].name}` : `tgt(${show(a[0])})`;
        case 'euler': return 'ⅇ';
        case 'setof': {
          // {g(x) | x ∈ S}, the bound variable shown as a plain name.
          const [x, e, set] = a;
          const bare = (u: Term): Term => (u.t === 'var' && x.t === 'var' && u.name === x.name ? { t: 'sym', name: u.name } : u.t === 'op' ? { ...u, args: u.args.map(bare) } : u);
          return `{${show(bare(e))} | ${show(bare(x))} ∈ ${show(set)}}`;
        }
        case 'builder': {
          // {x ∈ A | P}, the bound variable shown as a plain name.
          const [x, set, p] = a;
          // x, or a pattern of names (x, y) for a set of pairs.
          const names = new Set(x.t === 'var' ? [x.name] : x.t === 'op' ? x.args.filter((v) => v.t === 'var').map((v) => (v as { name: string }).name) : []);
          const bare = (u: Term): Term => (u.t === 'var' && names.has(u.name) ? { t: 'sym', name: u.name } : u.t === 'op' ? { ...u, args: u.args.map(bare) } : u);
          return `{${show(bare(x))} ∈ ${show(set)} | ${show(bare(p))}}`;
        }
      }
      if (t.op === 'fn:re') return `Re(${show(a[0])})`;
      if (t.op === 'fn:im') return `Im(${show(a[0])})`;
      if (t.op === 'csqrt') return show({ t: 'op', op: 'fn:sqrt', args: a });
      if (t.op === 'cln') return show({ t: 'op', op: 'fn:ln', args: a });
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

/** The point of a limit: +∞, -∞, or a number. */
function showPoint(t: Term): string {
  if (t.t === 'op' && t.op === 'inf') return '+∞';
  if (t.t === 'op' && t.op === 'neg' && t.args[0].t === 'op' && t.args[0].op === 'inf') return '-∞';
  return show(t);
}
