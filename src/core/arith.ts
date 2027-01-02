/**
 * Integer arithmetic: primality, prime factorization, divisors, gcd, lcm,
 * Euclidean division. Exact, on bigint, without Giac.
 *
 * Primality: trial division for small numbers; above, the Miller–Rabin test
 * with the first 13 primes as bases, which is a proof below 3.3·10²⁴
 * (Sorenson and Webster, 2015) and only a strong presumption beyond.
 * Factorization: trial division, then Pollard's rho (Brent's variant),
 * within a time budget.
 */

import { S4MError } from './errors';

/** Below this bound, Miller–Rabin with the bases 2 to 41 is a proof. */
export const MR_PROOF_BOUND = 3317044064679887385961981n;
const MR_BASES = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n, 41n];
/** Trial division is used up to this number, and for factors up to it. */
const TRIAL_LIMIT = 10000n;

export const abs = (n: bigint): bigint => (n < 0n ? -n : n);

export function gcd(a: bigint, b: bigint): bigint {
  a = abs(a);
  b = abs(b);
  while (b) [a, b] = [b, a % b];
  return a;
}

export function lcm(a: bigint, b: bigint): bigint {
  if (a === 0n || b === 0n) return 0n;
  return abs(a / gcd(a, b) * b);
}

/** The Euclidean division a = n·q + r with 0 ≤ r < |n|. */
export function euclid(a: bigint, n: bigint): { q: bigint; r: bigint } {
  let r = a % n;
  if (r < 0n) r += abs(n);
  return { q: (a - r) / n, r };
}

function powMod(b: bigint, e: bigint, m: bigint): bigint {
  let r = 1n;
  b %= m;
  while (e > 0n) {
    if (e & 1n) r = (r * b) % m;
    b = (b * b) % m;
    e >>= 1n;
  }
  return r;
}

/** The integer square root: the largest s with s² ≤ n. */
export function isqrt(n: bigint): bigint {
  if (n < 2n) return n;
  let x = BigInt(Math.floor(Math.sqrt(Number(n))));
  while (x * x > n) x--;
  while ((x + 1n) * (x + 1n) <= n) x++;
  return x;
}

export type Primality =
  | { prime: true; how: string }
  | { prime: false; divisor: bigint; how: string }
  | { prime: 'probable'; how: string };

/** Whether n (≥ 2) is prime, and how it was decided. */
export function primality(n: bigint): Primality {
  if (n < 2n) throw new Error('primality: n ≥ 2 expected');
  const root = isqrt(n);
  if (n <= TRIAL_LIMIT * TRIAL_LIMIT) {
    for (let d = 2n; d <= root; d += d === 2n ? 1n : 2n) {
      if (n % d === 0n) return { prime: false, divisor: d, how: 'trial division' };
    }
    return { prime: true, how: root < 2n ? `its only positive divisors are 1 and ${n}` : `no divisor between 2 and ⌊√${n}⌋ = ${root}` };
  }
  for (let d = 2n; d <= TRIAL_LIMIT; d += d === 2n ? 1n : 2n) {
    if (n % d === 0n) return { prime: false, divisor: d, how: 'trial division' };
  }
  let d = n - 1n;
  let s = 0;
  while ((d & 1n) === 0n) {
    d >>= 1n;
    s++;
  }
  for (const a of MR_BASES) {
    let x = powMod(a, d, n);
    if (x === 1n || x === n - 1n) continue;
    let composite = true;
    for (let i = 1; i < s; i++) {
      x = (x * x) % n;
      if (x === n - 1n) {
        composite = false;
        break;
      }
    }
    if (composite) {
      const f = factorOut(n);
      return { prime: false, divisor: f ?? 0n, how: `Miller–Rabin test, base ${a}` };
    }
  }
  if (n < MR_PROOF_BOUND) return { prime: true, how: 'Miller–Rabin test with the bases 2 to 41, a proof below 3.3·10²⁴' };
  return { prime: 'probable', how: 'Miller–Rabin test with the bases 2 to 41: a probable prime, not proved above 3.3·10²⁴' };
}

/** A nontrivial factor of a composite n, by Pollard's rho (Brent); null if none found in time. */
function factorOut(n: bigint, deadline = Date.now() + 4000): bigint | null {
  if (n % 2n === 0n) return 2n;
  for (let c = 1n; c < 50n; c++) {
    let y = 2n, r = 1n, q = 1n, g = 1n, x = 2n, ys = 2n;
    const f = (v: bigint) => (v * v + c) % n;
    const m = 128n;
    while (g === 1n) {
      x = y;
      for (let i = 0n; i < r; i++) y = f(y);
      let k = 0n;
      while (k < r && g === 1n) {
        ys = y;
        for (let i = 0n; i < m && i < r - k; i++) {
          y = f(y);
          q = (q * abs(x - y)) % n;
        }
        g = gcd(q, n);
        k += m;
      }
      r *= 2n;
      if (Date.now() > deadline) return null;
    }
    if (g === n) {
      do {
        ys = f(ys);
        g = gcd(abs(x - ys), n);
      } while (g === 1n);
    }
    if (g !== n) return g;
  }
  return null;
}

export interface Factorization {
  /** Prime → exponent, in increasing order of the primes. */
  factors: [bigint, number][];
  /** The factors that are only probable primes. */
  probable: bigint[];
}

/** The decomposition of |n| ≥ 1 into prime factors. */
export function factorize(n: bigint): Factorization {
  n = abs(n);
  if (n === 0n) throw new Error('factorize: n ≠ 0 expected');
  const count = new Map<bigint, number>();
  const probable = new Set<bigint>();
  const add = (p: bigint) => count.set(p, (count.get(p) ?? 0) + 1);
  for (let d = 2n; d <= TRIAL_LIMIT && d * d <= n; d += d === 2n ? 1n : 2n) {
    while (n % d === 0n) {
      add(d);
      n /= d;
    }
  }
  const deadline = Date.now() + 8000;
  const split = (m: bigint): void => {
    if (m === 1n) return;
    if (m <= TRIAL_LIMIT * TRIAL_LIMIT && isqrt(m) < TRIAL_LIMIT) {
      // No factor ≤ TRIAL_LIMIT is left: m is prime.
      add(m);
      return;
    }
    const p = primality(m);
    if (p.prime === true) return void add(m);
    if (p.prime === 'probable') {
      add(m);
      probable.add(m);
      return;
    }
    const f = p.divisor > 1n && p.divisor < m ? p.divisor : factorOut(m, deadline);
    if (!f) throw new S4MError(`${m} is too large to be factored here (no factor found in the time allowed)`);
    split(f);
    split(m / f);
  };
  split(n);
  const factors = [...count.entries()].sort((a, b) => (a[0] < b[0] ? -1 : 1));
  return { factors, probable: [...probable] };
}

const SUPER: Record<string, string> = { '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴', '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹', '-': '⁻' };
export const superscript = (k: number): string => String(k).split('').map((c) => SUPER[c]).join('');

/** 2³·3²·5, with negative exponents for a denominator: 2²·3·5⁻¹·7⁻¹. */
export function showFactors(factors: [bigint, number][]): string {
  return factors.map(([p, k]) => (k === 1 ? `${p}` : `${p}${superscript(k)}`)).join('·');
}

/** The positive divisors of n ≠ 0, in increasing order. */
export function divisors(n: bigint): bigint[] {
  let list = [1n];
  for (const [p, k] of factorize(n).factors) {
    const next: bigint[] = [];
    for (const d of list) {
      let pk = 1n;
      for (let i = 0; i <= k; i++) {
        next.push(d * pk);
        pk *= p;
      }
    }
    list = next;
  }
  return list.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
}
