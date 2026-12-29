/*
 * Real roots of a polynomial with rational coefficients, isolated and rounded
 * exactly. No floating point: every number is a fraction of big integers.
 *
 *   - Sturm's theorem counts the distinct real roots in any interval ]a, b].
 *     It is applied to the square-free part S = P / gcd(P, P′), which has the
 *     same roots as P, each once.
 *   - Isolation: starting from a bound on the roots (Cauchy), intervals are cut
 *     in half until each holds exactly one root.
 *   - Rounding: an interval is cut further until both its ends round to the same
 *     decimal with n significant digits; that decimal is then the rounding of
 *     the root. A root exactly on a rounding boundary is found exactly.
 */

export interface Q { p: bigint; q: bigint }

const gcd = (a: bigint, b: bigint): bigint => {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
};
export const q = (p: bigint, d: bigint = 1n): Q => {
  if (d < 0n) [p, d] = [-p, -d];
  const g = gcd(p, d) || 1n;
  return { p: p / g, q: d / g };
};
const add = (a: Q, b: Q) => q(a.p * b.q + b.p * a.q, a.q * b.q);
const sub = (a: Q, b: Q) => q(a.p * b.q - b.p * a.q, a.q * b.q);
const mul = (a: Q, b: Q) => q(a.p * b.p, a.q * b.q);
const div = (a: Q, b: Q) => q(a.p * b.q, a.q * b.p);
const sign = (a: Q) => (a.p > 0n ? 1 : a.p < 0n ? -1 : 0);
const cmp = (a: Q, b: Q) => sign(sub(a, b));
const ZERO = q(0n);

/** A polynomial: its coefficients, lowest degree first, without trailing zeros. */
type Poly = Q[];

function trim(p: Poly): Poly {
  const r = p.slice();
  while (r.length && r[r.length - 1].p === 0n) r.pop();
  return r;
}

export function evaluate(p: Poly, x: Q): Q {
  let v = ZERO;
  for (let i = p.length - 1; i >= 0; i--) v = add(mul(v, x), p[i]);
  return v;
}

function derivative(p: Poly): Poly {
  return trim(p.slice(1).map((c, i) => mul(c, q(BigInt(i + 1)))));
}

/** Quotient and remainder of a by b. */
function divide(a: Poly, b: Poly): { quo: Poly; rem: Poly } {
  let rem = trim(a);
  const quo: Poly = new Array(Math.max(rem.length - b.length + 1, 0)).fill(ZERO);
  const lead = b[b.length - 1];
  while (rem.length >= b.length && rem.length) {
    const k = rem.length - b.length;
    const c = div(rem[rem.length - 1], lead);
    quo[k] = c;
    rem = trim(rem.map((r, i) => (i >= k && i - k < b.length ? sub(r, mul(c, b[i - k])) : r)));
  }
  return { quo: trim(quo), rem };
}

function polyGcd(a: Poly, b: Poly): Poly {
  let [x, y] = [trim(a), trim(b)];
  while (y.length) [x, y] = [y, divide(x, y).rem];
  return x;
}

/** The Sturm sequence of p: p, p′, then minus the successive remainders. */
function sturm(p: Poly): Poly[] {
  const seq: Poly[] = [p, derivative(p)];
  for (;;) {
    const r = divide(seq[seq.length - 2], seq[seq.length - 1]).rem;
    if (!r.length) return seq.filter((s) => s.length);
    seq.push(r.map((c) => q(-c.p, c.q)));
  }
}

/** Sign changes of the sequence at x (or at ±∞, given as 'inf' / '-inf'). */
function variations(seq: Poly[], x: Q | 'inf' | '-inf'): number {
  let count = 0;
  let last = 0;
  for (const s of seq) {
    let v: number;
    if (x === 'inf') v = sign(s[s.length - 1]);
    else if (x === '-inf') v = sign(s[s.length - 1]) * ((s.length - 1) % 2 === 0 ? 1 : -1);
    else v = sign(evaluate(s, x));
    if (v === 0) continue;
    if (last !== 0 && v !== last) count++;
    last = v;
  }
  return count;
}

export interface IsolatedRoot {
  /** The root lies in ]lo, hi], or is exactly `exact`. */
  lo: Q;
  hi: Q;
  exact: Q | null;
}

export interface RealRoots {
  /** Number of distinct real roots, by Sturm's theorem. */
  count: number;
  roots: IsolatedRoot[];
  /** Sign of the polynomial at a rational point. */
  signAt(x: Q): number;
  /** Cuts a root's interval until it is narrower than `width` (or the root is found exactly). */
  narrow(r: IsolatedRoot, width: Q): void;
  /** Cuts a root's interval until it no longer contains x (or x is the root). */
  separate(r: IsolatedRoot, x: Q): void;
  /** The root rounded to n significant digits, exactly; null if too many halvings were needed. */
  round(r: IsolatedRoot, digits: number): { value: Q; places: number } | null;
}

/** Isolates the real roots of the polynomial whose coefficients are given, highest degree first. */
export function realRoots(highestFirst: Q[]): RealRoots {
  const P = trim(highestFirst.slice().reverse());
  const S = P.length > 1 ? divide(P, polyGcd(P, derivative(P))).quo : P;
  const seq = sturm(S);
  const countIn = (a: Q, b: Q) => variations(seq, a) - variations(seq, b); // roots in ]a, b]
  const count = S.length > 1 ? variations(seq, '-inf') - variations(seq, 'inf') : 0;
  // Cauchy's bound: every root is in ]-M, M[.
  const lead = S[S.length - 1];
  let M = q(1n);
  for (const c of S.slice(0, -1)) {
    const r = div(c, lead);
    const absR = q(r.p < 0n ? -r.p : r.p, r.q);
    if (cmp(absR, M) > 0) M = absR;
  }
  M = add(M, q(1n));
  const roots: IsolatedRoot[] = [];
  const stack: [Q, Q][] = count ? [[q(-M.p, M.q), M]] : [];
  while (stack.length) {
    const [a, b] = stack.pop()!;
    const k = countIn(a, b);
    if (k === 0) continue;
    if (k === 1) {
      roots.push({ lo: a, hi: b, exact: sign(evaluate(S, b)) === 0 ? b : null });
      continue;
    }
    const m = div(add(a, b), q(2n));
    stack.push([m, b], [a, m]);
  }
  roots.sort((u, v) => cmp(u.lo, v.lo));
  const halve = (r: IsolatedRoot) => {
    const m = div(add(r.lo, r.hi), q(2n));
    if (sign(evaluate(S, m)) === 0) r.exact = m;
    else if (countIn(r.lo, m) === 1) r.hi = m;
    else r.lo = m;
  };
  return {
    count,
    roots,
    signAt: (x) => sign(evaluate(P, x)),
    narrow(r, width) {
      for (let i = 0; i < 400 && !r.exact && cmp(sub(r.hi, r.lo), width) >= 0; i++) halve(r);
    },
    separate(r, x) {
      for (let i = 0; i < 400 && !r.exact && cmp(r.lo, x) < 0 && cmp(x, r.hi) <= 0; i++) {
        if (sign(evaluate(S, x)) === 0) r.exact = x;
        else halve(r);
      }
    },
    round(r, digits) {
      for (let i = 0; i < 2000; i++) {
        if (r.exact) return roundSignificant(r.exact, digits);
        const a = roundSignificant(r.lo, digits);
        const b = roundSignificant(r.hi, digits);
        if (a.places === b.places && cmp(a.value, b.value) === 0) return a;
        // The rounding boundary between both values may be the root itself: tested exactly.
        if (a.places === b.places) {
          const boundary = div(add(a.value, b.value), q(2n));
          if (cmp(r.lo, boundary) < 0 && cmp(boundary, r.hi) <= 0 && sign(evaluate(S, boundary)) === 0) r.exact = boundary;
        }
        if (!r.exact) halve(r);
      }
      return null;
    },
  };
}

/** x rounded to n significant digits (half away from zero), and its number of decimals. */
export function roundSignificant(x: Q, digits: number): { value: Q; places: number } {
  if (x.p === 0n) return { value: ZERO, places: 0 };
  const abs = q(x.p < 0n ? -x.p : x.p, x.q);
  // e such that 10^e ≤ |x| < 10^(e+1)
  let e = abs.p / abs.q === 0n ? 0 : (abs.p / abs.q).toString().length - 1;
  if (abs.p / abs.q === 0n) {
    let t = abs;
    while (t.p / t.q === 0n) {
      t = mul(t, q(10n));
      e--;
    }
  }
  const places = digits - 1 - e;
  const scale = places >= 0 ? q(10n ** BigInt(places)) : q(1n, 10n ** BigInt(-places));
  const scaled = mul(abs, scale);
  // Half away from zero: ⌊scaled + 1/2⌋, for |x|.
  const twice = mul(scaled, q(2n));
  let k = (twice.p + twice.q) / (2n * twice.q);
  if (x.p < 0n) k = -k;
  return { value: div(q(k), scale), places: Math.max(places, 0) };
}
