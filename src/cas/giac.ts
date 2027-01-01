/*
 * Computer algebra through Giac: translation between S4M terms and Giac
 * expressions, and factorisation over an explicit field. How Giac is loaded
 * is environment-specific (see giac-runtime.ts).
 */
import { fold, show, type Term } from '../core/terms';
import { parseStatement } from '../syntax/parse';
import { giac, type GiacEval } from './giac-runtime';

type Eval = GiacEval;

// ------------------------------------------------------------------ S4M ↔ Giac

/** S4M term → Giac expression. User names are prefixed so they never collide with Giac's (e, i, D…). */
export function toGiac(t: Term): string {
  switch (t.t) {
    case 'num': return t.q === 1n ? `${t.p}` : `(${t.p}/${t.q})`;
    case 'sym': return `s4m_${t.name}`;
    case 'op': {
      const a = t.args.map(toGiac);
      switch (t.op) {
        case 'add': return `(${a[0]}+${a[1]})`;
        case 'sub': return `(${a[0]}-${a[1]})`;
        case 'mul': return `(${a[0]}*${a[1]})`;
        case 'div': return `(${a[0]}/${a[1]})`;
        case 'neg': return `(-${a[0]})`;
        case 'pow': return `(${a[0]}^${a[1]})`;
        case 'pi': return 'pi';
        case 'euler': return 'exp(1)';
        case 'imag': return 'i';
        // √ and ln of a function with complex values (no condition of sign).
        case 'csqrt': return `sqrt(${a[0]})`;
        case 'cln': return `ln(${a[0]})`;
      }
      // arcsin, arccos, arctan are asin, acos, atan for Giac.
      if (t.op.startsWith('fn:arc')) return `a${t.op.slice(6)}(${a[0]})`;
      if (t.op.startsWith('fn:')) return `${t.op.slice(3)}(${a[0]})`;
    }
  }
  throw new Error(`Cannot be translated for Giac: ${show(t)}`);
}

/** Giac output → readable text with the user's names back. */
export function fromGiac(s: string): string {
  return s
    // This Giac build appends a decimal value to irrational results ("sqrt(2)=1.414…").
    // S4M stays exact: the decimal is only given on request, with approx().
    // For a complex result it is "a+b*i" ("…=-0.5-0.866025403784*i"): removed as well.
    .replace(/=[-+]?\d+(\.\d+)?(e[-+]?\d+)?([-+]\d+(\.\d+)?(e[-+]?\d+)?\*i)?$/, '')
    .replace(/=[-+]?\d+(\.\d+)?(e[-+]?\d+)?\*i$/, '')
    // Giac's imaginary unit i is written ⅈ: a user's own i is s4m_i, never touched here.
    .replace(/\bi\b/g, 'ⅈ')
    // Giac's e (exp(1)) is written ⅇ: a user's own e is s4m_e, never touched here.
    .replace(/\bexp\(1\)/g, 'ⅇ')
    .replace(/\be\b(?![+-]?\d)/g, 'ⅇ')
    .replace(/\ba(sin|cos|tan)\(/g, 'arc$1(')
    .replace(/s4m_/g, '')
    .replace(/abs\(([^()]+)\)/g, '|$1|')
    // √2 for a single token, √(π-3) otherwise: "√pi-3" would read as (√π) - 3.
    .replace(/sqrt\(([\w.]+)\)/g, '√$1')
    .replace(/sqrt\(/g, '√(')
    .replace(/\bpi\b/g, 'π')
    .replace(/\*/g, '·');
}

function variablesOf(t: Term, out = new Set<string>()): Set<string> {
  if (t.t === 'sym') out.add(t.name);
  if (t.t === 'op') t.args.forEach((a) => variablesOf(a, out));
  return out;
}

/**
 * A computed value as it is shown: exp(2) is written ⅇ^2, exp(x + 1) ⅇ^(x + 1).
 * For display only: inside the engine, exp stays a function (its enclosures, its domain).
 */
export function powersOfE(text: string): string {
  return text.replace(/\bexp\(([\w.√π]+)\)/g, 'ⅇ^$1').replace(/\bexp\(/g, 'ⅇ^(');
}

/** Exact simplified value of an expression (domains already checked by the engine). */
export async function evaluate(expr: Term): Promise<string> {
  const ev = await giac();
  const r = ev(`simplify(${toGiac(expr)})`);
  if (/error|Error|undef/.test(r)) throw new Error(`Giac: ${r}`);
  return fromGiac(r);
}

/**
 * True if Giac simplifies a − b to 0, i.e. a = b is an algebraic identity.
 * False means only "not shown to be 0", never a ≠ b.
 */
export async function differenceIsZero(a: Term, b: Term): Promise<boolean> {
  let cmd: string;
  try {
    cmd = `simplify((${toGiac(a)})-(${toGiac(b)}))`;
  } catch {
    return false; // not an algebraic expression (a set, a function…)
  }
  const ev = await giac();
  return fromGiac(ev(cmd)) === '0';
}

/** Decimal value of a closed expression, 10 significant digits. */
export async function approximate(expr: Term, digits = 10): Promise<string> {
  const ev = await giac();
  const r = ev(`evalf(${toGiac(expr)},${digits})`);
  if (/error|Error|undef/.test(r)) throw new Error(`Giac: ${r}`);
  return fromGiac(r);
}

/**
 * The decimal number closest to a closed real expression with `digits`
 * significant digits, as an exact rational, and its number of decimals.
 * It is computed with roundExact, so it is exact (π to 10 digits is exactly
 * 3141592654/10^9), and half-way cases round away from zero.
 */
export async function approximateExact(expr: Term, digits: number): Promise<{ value: Term; places: number }> {
  const ev = await giac();
  const g = toGiac(expr);
  if (fromGiac(ev(`simplify(${g})`)) === '0') return { value: { t: 'num', p: 0n, q: 1n }, places: 0 };
  // Order of magnitude: |x| = m·10^e with 1 ≤ m < 10.
  const e = decimalExponent(fromGiac(ev(`evalf(abs(${g}),30)`)));
  if (e === null) throw new Error(`approx: Giac could not evaluate ${show(expr)}`);
  const places = digits - 1 - e;
  if (places >= 0) return { value: await roundExact(expr, 'round', places), places };
  // Fewer digits than the integer part: round at the tens, hundreds…
  const unit = 10n ** BigInt(-places);
  const k = await roundExact({ t: 'op', op: 'div', args: [expr, { t: 'num', p: unit, q: 1n }] }, 'round', 0);
  return { value: { t: 'num', p: (k as { p: bigint }).p * unit, q: 1n }, places: 0 };
}

/**
 * The real part and the coefficient of the imaginary part of a closed
 * expression, computed exactly by Giac; null if the imaginary part is 0.
 */
async function complexParts(expr: Term): Promise<{ re: Term; im: Term } | null> {
  const ev = await giac();
  const g = toGiac(expr);
  if (fromGiac(ev(`simplify(im(${g}))`)) === '0') return null;
  const re = termFromGiac(ev(`simplify(re(${g}))`));
  const im = termFromGiac(ev(`simplify(im(${g}))`));
  if (!re || !im) throw new Error(`Giac could not separate the real and imaginary parts of ${show(expr)}`);
  return { re, im };
}

/** a + b·ⅈ from two decimal numbers, as written on paper: 1.414 - 3.142ⅈ, 2ⅈ, -ⅈ. */
function algebraicForm(re: Term, im: Term): Term {
  const isNum = (t: Term): t is Extract<Term, { t: 'num' }> => t.t === 'num';
  if (!isNum(im)) throw new Error('algebraicForm: a number is expected');
  if (im.p === 0n) return re; // round(√2 - ⅈ/3, 0) = 1
  const imag: Term = { t: 'op', op: 'imag', args: [] };
  const times = (b: Extract<Term, { t: 'num' }>): Term =>
    b.p === b.q ? imag : b.p === -b.q ? { t: 'op', op: 'neg', args: [imag] } : { t: 'op', op: 'mul', args: [b, imag] };
  if (isNum(re) && re.p === 0n) return times(im); // 3ⅈ, -0.1428571429ⅈ, -ⅈ
  const negative = im.p < 0n;
  return { t: 'op', op: negative ? 'sub' : 'add', args: [re, times(negative ? { ...im, p: -im.p } : im)] };
}

/**
 * a + b·ⅈ from two exact parts, as written on paper: 1 + 2ⅈ, -1/2 + ⅈ√3/2,
 * ⅈπ, 3 - ⅈ/2. The coefficient of b is put before ⅈ, its radical or constant
 * after it, its denominator last.
 */
export function exactAlgebraicForm(re: Term, im: Term): Term {
  type Num = Extract<Term, { t: 'num' }>;
  const isNum = (t: Term): t is Num => t.t === 'num';
  const imag: Term = { t: 'op', op: 'imag', args: [] };
  // b = (k/q)·r with k, q integers and r without a numeric factor (r null when b is a number).
  const split = (b: Term): { k: bigint; q: bigint; r: Term | null } => {
    if (isNum(b)) return { k: b.p, q: b.q, r: null };
    if (b.t === 'op' && b.op === 'neg') { const s = split(b.args[0]); return { ...s, k: -s.k }; }
    if (b.t === 'op' && b.op === 'div' && isNum(b.args[1]) && b.args[1].q === 1n) {
      const s = split(b.args[0]);
      return { ...s, q: s.q * b.args[1].p };
    }
    if (b.t === 'op' && b.op === 'mul' && isNum(b.args[0])) {
      const s = split(b.args[1]);
      return { k: s.k * b.args[0].p, q: s.q * b.args[0].q, r: s.r };
    }
    return { k: 1n, q: 1n, r: b };
  };
  const { k, q, r } = split(im);
  if (k === 0n) return re;
  const negative = (k < 0n) !== (q < 0n);
  const K = k < 0n ? -k : k;
  const Q = q < 0n ? -q : q;
  let t: Term = K === 1n ? imag : { t: 'op', op: 'mul', args: [{ t: 'num', p: K, q: 1n }, imag] };
  if (r) t = { t: 'op', op: 'mul', args: [t, r] };
  if (Q !== 1n) t = { t: 'op', op: 'div', args: [t, { t: 'num', p: Q, q: 1n }] };
  if (isNum(re) && re.p === 0n) return negative ? { t: 'op', op: 'neg', args: [t] } : t;
  return { t: 'op', op: negative ? 'sub' : 'add', args: [re, t] };
}

/** A closed complex number in its algebraic form a + b·ⅈ; the term itself if it is real, has objects or cannot be separated. */
export async function algebraicValue(t: Term): Promise<Term> {
  if (variablesOf(t).size) return t;
  try {
    const parts = await complexParts(t);
    return parts ? exactAlgebraicForm(parts.re, parts.im) : t;
  } catch {
    return t;
  }
}

/**
 * Decimal value of a closed expression with `digits` significant digits. A
 * complex number a + b·ⅈ has a and b approximated separately, each with
 * `digits` significant digits (a part equal to 0 is left out). The numbers
 * keep their number of decimals, for display.
 */
export async function approximateNumber(expr: Term, digits: number): Promise<Term> {
  const decimal = async (e: Term): Promise<Term> => {
    const { value, places } = await approximateExact(e, digits);
    return value.t === 'num' ? { ...value, decimals: places } : value;
  };
  const parts = await complexParts(expr);
  if (!parts) return decimal(expr);
  return algebraicForm(await decimal(parts.re), await decimal(parts.im));
}

/**
 * Rounding of a closed expression at the `places`-th decimal; a complex number
 * is rounded part by part (round only: floor and ceil need a real number).
 * The numbers keep their number of decimals, for display.
 */
export async function roundNumber(expr: Term, kind: Rounding, places: number): Promise<Term> {
  const parts = await complexParts(expr);
  if (!parts) return roundExact(expr, kind, places);
  if (kind !== 'round') throw new Error(`${kind} needs a real number (${show(expr)} is not)`);
  const decimal = async (e: Term): Promise<Term> => ({ ...(await roundExact(e, 'round', places)), decimals: places } as Term);
  return algebraicForm(await decimal(parts.re), await decimal(parts.im));
}

/** e such that the positive decimal s is m·10^e with 1 ≤ m < 10: "314.1" → 2, "0.0031" → -3, "1.2e-25" → -25. */
function decimalExponent(s: string): number | null {
  const m = /^(\d+)(?:\.(\d*))?(?:e([+-]?\d+))?$/.exec(s.trim());
  if (!m) return null;
  const int = m[1].replace(/^0+/, '');
  const frac = m[2] ?? '';
  const shift = Number(m[3] ?? '0');
  if (int) return int.length - 1 + shift;
  const lead = frac.search(/[1-9]/);
  return lead < 0 ? null : -(lead + 1) + shift;
}

export type Rounding = 'round' | 'floor' | 'ceil';

/**
 * Exact rounding of a closed real expression at the `places`-th decimal:
 * the result is the rational k / 10^places. round() rounds half away from
 * zero (2.5 → 3, -2.5 → -3).
 *
 * Giac's own floor() falls back on an approximate value for irrational
 * numbers and may then be wrong. So:
 *   1. if the scaled value simplifies to a rational, k is computed exactly;
 *   2. otherwise it is computed from a decimal value with far more digits
 *      than needed, and if that value is too close to a boundary for k to be
 *      certain, an error is raised rather than a possibly wrong answer.
 */
export async function roundExact(expr: Term, kind: Rounding, places: number): Promise<Term> {
  const ev = await giac();
  const g = toGiac(expr);
  if (fromGiac(ev(`simplify(im(${g}))`)) !== '0') throw new Error(`${kind} needs a real number (${show(expr)} is not)`);
  const scaled = `(${g})*10^${places}`;
  const denominator = 10n ** BigInt(places);

  const exact = /^(-?\d+)(?:\/(\d+))?$/.exec(fromGiac(ev(`simplify(${scaled})`)));
  if (exact) {
    const k = roundRational(BigInt(exact[1]), BigInt(exact[2] ?? '1'), kind);
    return { t: 'num', p: k, q: denominator };
  }

  // Irrational: enough digits to cover the integer part plus a wide safety margin.
  const magnitude = parseDecimal(fromGiac(ev(`evalf(abs(${scaled}),20)`)));
  const integerDigits = magnitude ? magnitude.int.toString().length : 1;
  const value = parseDecimal(fromGiac(ev(`evalf(${scaled},${integerDigits + 40})`)));
  if (!value) throw new Error(`${kind}: Giac could not evaluate ${show(expr)}`);
  const frac = value.frac.padEnd(30, '0').slice(0, 30);
  const ambiguous =
    kind === 'round'
      ? /^(49{29}|50{29})$/.test(frac)
      : /^(0{30}|9{30})$/.test(frac);
  if (ambiguous) {
    throw new Error(`${kind}: ${show(expr)} is too close to a rounding boundary to be rounded exactly`);
  }
  const fracIsZero = /^0+$/.test(frac);
  let k: bigint;
  if (kind === 'round') k = value.int + (frac >= '5' ? 1n : 0n); // on |x|: half away from zero
  else if (kind === 'floor') k = value.neg && !fracIsZero ? value.int + 1n : value.int;
  else k = !value.neg && !fracIsZero ? value.int + 1n : value.int;
  return { t: 'num', p: value.neg ? -k : k, q: denominator };
}

function roundRational(p: bigint, q: bigint, kind: Rounding): bigint {
  const floorDiv = (a: bigint, b: bigint) => (a >= 0n ? a / b : -((-a + b - 1n) / b));
  if (kind === 'floor') return floorDiv(p, q);
  if (kind === 'ceil') return -floorDiv(-p, q);
  const abs = p < 0n ? -p : p;
  const r = (2n * abs + q) / (2n * q); // floor(|x| + 1/2)
  return p < 0n ? -r : r;
}

/** "−1414.2135…", "1.23e+20" → sign, integer part and fractional digits of the absolute value. */
function parseDecimal(s: string): { neg: boolean; int: bigint; frac: string } | null {
  const m = /^(-)?(\d+)(?:\.(\d*))?(?:e([+-]?\d+))?$/.exec(s.trim());
  if (!m) return null;
  let digits = m[2] + (m[3] ?? '');
  let point = m[2].length + Number(m[4] ?? 0);
  if (point < 0) {
    digits = '0'.repeat(-point) + digits;
    point = 0;
  }
  if (point > digits.length) digits = digits.padEnd(point, '0');
  return { neg: m[1] === '-', int: BigInt(digits.slice(0, point) || '0'), frac: digits.slice(point) };
}

/** The square roots of a number in ℂ, for error messages ("in ℂ, ±2i"). */
export async function complexSquareRoots(value: Term): Promise<string> {
  const ev = await giac();
  return fromGiac(ev(`csolve(z^2=${toGiac(value)},z)`).replace(/^list\[|\]$/g, '')).replace(/,/g, ' and ');
}

/** Factorisation over ℚ, ℝ or ℂ — the field is always explicit. */
export async function factorOver(expr: Term, field: 'Q' | 'R' | 'C'): Promise<string> {
  const vars = [...variablesOf(expr)];
  if (!vars.length) throw new Error('factor: a polynomial is expected');
  const ev = await giac();
  // Several variables: over ℚ, Giac factors directly (x² - y² = (x - y)·(x + y)).
  // Over ℝ and ℂ, factoring needs the roots in one variable: not done for several.
  if (vars.length > 1) {
    if (field !== 'Q') throw new Error('factor: over ℝ or ℂ, a polynomial in a single variable is expected');
    const r = ev(`factor(${toGiac(expr)})`);
    if (/error|Error|undef/.test(r)) throw new Error(`Giac: ${r}`);
    return fromGiac(r);
  }
  const x = `s4m_${vars[0]}`;
  const p = toGiac(expr);
  const giacError = (r: string) => /error|Error|undef/.test(r);

  if (field === 'C') {
    const r = ev(`cfactor(${p})`);
    if (giacError(r)) throw new Error(`Giac: ${r}`);
    return fromGiac(r);
  }

  // Over ℚ: Giac's factors() returns [f1, m1, f2, m2, …] with irreducible fi ∈ ℚ[x].
  const list = ev(`factors(${p})`);
  if (giacError(list)) throw new Error(`Giac: ${list}`);
  const items = splitTopLevel(list.replace(/^\[|\]$/g, ''));
  const pairs: [string, number][] = [];
  for (let i = 0; i < items.length; i += 2) pairs.push([items[i], Number(items[i + 1])]);

  const parts: string[] = [];
  for (const [f, m] of pairs) {
    const pieces = field === 'Q' ? [f] : realFactors(ev, f, x);
    for (const piece of pieces) parts.push(m > 1 ? `(${piece})^${m}` : `(${piece})`);
  }
  // A constant factor is printed first, without parentheses.
  const out = parts.map((s) => (/^\(-?\d+\)$/.test(s) ? s.slice(1, -1) : s)).join('*');
  return fromGiac(out);
}

/** Splits one irreducible factor of ℚ[x] over ℝ: a linear factor per real root, then conjugate pairs. */
function realFactors(ev: Eval, f: string, x: string): string[] {
  const deg = Number(ev(`degree(${f},${x})`));
  if (!(deg >= 2)) return [f];
  const roots = splitTopLevel(ev(`csolve(${f}=0,${x})`).replace(/^list\[|\]$/g, ''));
  if (roots.length !== deg) return [f]; // Giac could not find exact roots: keep the factor
  const real = roots.filter((r) => ev(`im(${r})`) === '0');
  const complex = roots.filter((r) => ev(`im(${r})`) !== '0');
  const out = real.map((r) => ev(`${x}-(${r})`));
  const used = new Set<number>();
  complex.forEach((z, i) => {
    if (used.has(i)) return;
    const j = complex.findIndex((w, k) => k !== i && !used.has(k) && ev(`simplify((${w})-conj(${z}))`) === '0');
    if (j < 0) return;
    used.add(i).add(j);
    out.push(ev(`simplify(expand((${x}-(${z}))*(${x}-(${complex[j]}))))`));
  });
  return used.size === complex.length ? out : [f];
}

function splitTopLevel(s: string): string[] {
  const out: string[] = [];
  let depth = 0;
  let cur = '';
  for (const c of s) {
    if (c === '(' || c === '[') depth++;
    if (c === ')' || c === ']') depth--;
    if (c === ',' && depth === 0) {
      out.push(cur.trim());
      cur = '';
    } else cur += c;
  }
  if (cur.trim()) out.push(cur.trim());
  return out;
}


// ------------------------------------------------------------------ solving

/** A Giac result as an S4M term ("(-1-sqrt(17))/2" → (-1 - √17)/2), or null if it is not one. */
export function termFromGiac(s: string): Term | null {
  try {
    const st = parseStatement(fromGiac(s));
    return st.kind === 'eval' ? fold(st.expr) : null;
  } catch {
    return null;
  }
}

/** A decimal approximation or an implicit root (rootof): not an exact value. */
const INEXACT = /\d\.\d|\d[eE][-+]?\d|rootof|undef|error|Error/;

/**
 * A polynomial in x, expanded: its degree and coefficients (highest degree first).
 * Coefficients may contain other objects (a parametric equation). Null if Giac fails.
 */
export async function polynomialIn(expr: Term, x: string): Promise<{ expanded: Term; degree: number; coefficients: Term[] } | null> {
  const ev = await giac();
  const g = `expand(${toGiac(expr)})`;
  const expanded = termFromGiac(ev(g));
  const degree = Number(ev(`degree(${g},s4m_${x})`));
  const list = ev(`coeffs(${g},s4m_${x})`);
  if (!expanded || !Number.isInteger(degree) || INEXACT.test(list)) return null;
  const coefficients = splitTopLevel(list.replace(/^(poly1)?\[|\]$/g, '')).map(termFromGiac);
  if (coefficients.some((c) => c === null)) return null;
  return { expanded, degree, coefficients: coefficients as Term[] };
}

/**
 * The complex roots of a polynomial in x, exactly, each one once; null when
 * Giac cannot give them all exactly (degree 5 and more, in general).
 */
export async function exactRoots(expr: Term, x: string): Promise<Term[] | null> {
  const ev = await giac();
  const r = ev(`csolve(expand(${toGiac(expr)})=0,s4m_${x})`);
  if (INEXACT.test(r)) return null;
  const items = splitTopLevel(r.replace(/^(list)?\[|\]$/g, '')).filter((s) => s.trim());
  const roots = items.map((s) => termFromGiac(ev(`simplify(${s})`)));
  if (roots.some((t) => t === null)) return null;
  // A complex root in its algebraic form: -1/2 + ⅈ√3/2 rather than (ⅈ·√3 - 1)/2.
  return Promise.all((roots as Term[]).map(algebraicValue));
}

/**
 * Whether a closed complex number is shown not to be 0: its real part or the
 * coefficient of its imaginary part is a rational other than 0 (1 + ⅈ ≠ 0).
 */
export async function isNonZeroComplex(t: Term): Promise<boolean> {
  const imaginary = (u: Term): boolean => u.t === 'op' && (u.op === 'imag' || u.args.some(imaginary));
  if (variablesOf(t).size || !imaginary(t)) return false;
  try {
    const parts = await complexParts(t);
    return !!parts && [parts.re, parts.im].some((u) => u.t === 'num' && u.p !== 0n);
  } catch {
    return false;
  }
}

/** The derivative of an expression in x, simplified by Giac; null if Giac fails. */
export async function derivativeOf(expr: Term, x: string): Promise<Term | null> {
  const ev = await giac();
  try {
    // The shorter of the derivative as Giac gives it and simplified: cos(x)·x + sin(x), 2·|x|.
    const raw = termFromGiac(ev(`diff(${toGiac(expr)},s4m_${x})`));
    const simple = termFromGiac(ev(`simplify(diff(${toGiac(expr)},s4m_${x}))`));
    if (!raw) return simple;
    if (!simple) return raw;
    return show(simple).length < show(raw).length ? simple : raw;
  } catch {
    return null;
  }
}

/**
 * Giac's limit of an expression in x at a point (a closed term, or ±∞), from
 * one side (dir 1: from the right, -1: from the left; 0 for ±∞): a number,
 * '+inf', '-inf', or null (undefined, a bounded function, or a failure).
 */
export async function limitByGiac(expr: Term, x: string, point: Term | '+inf' | '-inf', dir: -1 | 0 | 1): Promise<Term | '+inf' | '-inf' | null> {
  const ev = await giac();
  try {
    const at = point === '+inf' ? '+infinity' : point === '-inf' ? '-infinity' : toGiac(point);
    const out = ev(dir === 0 ? `limit(${toGiac(expr)},s4m_${x},${at})` : `limit(${toGiac(expr)},s4m_${x},${at},${dir})`).trim();
    if (out === '+infinity') return '+inf';
    if (out === '-infinity') return '-inf';
    if (/infinity|undef|bounded_function|limit\(/.test(out)) return null;
    return termFromGiac(out);
  } catch {
    return null;
  }
}

/** The order of a as a root of the polynomial D in x (0 if D(a) ≠ 0), up to 32; null if Giac cannot tell. */
export async function rootOrder(D: Term, x: string, a: Term): Promise<number | null> {
  const ev = await giac();
  try {
    for (let k = 0; k <= 32; k++) {
      const v = fromGiac(ev(`simplify(subst(diff(${toGiac(D)},s4m_${x},${k}),s4m_${x}=${toGiac(a)}))`));
      if (v !== '0') return k;
    }
  } catch {
    return null;
  }
  return null;
}

/** Whether Giac shows that the imaginary part of a closed expression is 0. */
export async function isRealValue(t: Term): Promise<boolean> {
  const ev = await giac();
  return fromGiac(ev(`simplify(im(${toGiac(t)}))`)) === '0';
}

/** Giac's factored form over ℚ, as a term (for the justification of a solution). */
export async function factoredOverQ(expr: Term): Promise<Term | null> {
  const ev = await giac();
  return termFromGiac(ev(`factor(expand(${toGiac(expr)}))`));
}

/** Any expression factored by Giac: exp(x) + x·exp(x) → (x + 1)·exp(x); null if Giac fails. */
export async function factoredExpression(expr: Term): Promise<Term | null> {
  const ev = await giac();
  const r = ev(`factor(simplify(${toGiac(expr)}))`);
  if (/error|Error|undef/.test(r)) return null;
  return termFromGiac(r);
}

/** The expanded form of a polynomial, as a term (sum of monomials); null if Giac fails. */
export async function expandPolynomial(expr: Term): Promise<Term | null> {
  const ev = await giac();
  const r = ev(`expand(${toGiac(expr)})`);
  if (/error|Error|undef/.test(r)) return null;
  return termFromGiac(r);
}

/**
 * Where a polynomial with real coefficients takes real values, for x = a + ⅈb
 * in ℂ: the imaginary part Im(P(a + ⅈb)) is computed, then divided by a and b
 * as long as it vanishes with them. 'all' if it is 0, the parts ℝ (b = 0) and
 * ⅈℝ (a = 0) otherwise; null if other zeros remain (x³: three lines).
 */
export async function realValueLocus(expr: Term, x: string): Promise<{ real: boolean; imaginary: boolean } | 'all' | null> {
  const ev = await giac();
  const A = 's4m__re', B = 's4m__im';
  const g = toGiac(expr);
  const X = toGiac({ t: 'sym', name: x });
  let r = ev(`normal(evalc(im(subst(${g}, ${X} = ${A} + i*${B}))))`);
  if (fromGiac(r) === '0') return 'all';
  const vanishes = (v: string) => fromGiac(ev(`normal(subst(${r}, ${v} = 0))`)) === '0';
  let real = false, imaginary = false;
  for (let i = 0; i < 16 && vanishes(B); i++) { r = ev(`normal((${r})/${B})`); real = true; }
  for (let i = 0; i < 16 && vanishes(A); i++) { r = ev(`normal((${r})/${A})`); imaginary = true; }
  // What is left must be a nonzero constant: no other zeros.
  if (r.includes(A) || r.includes(B) || fromGiac(r) === '0') return null;
  return { real, imaginary };
}

/** The numerator of a rational expression, once on one fraction: 1/(n + 1) - 1/4 → 3 - n (up to a constant). */
export async function numeratorOf(expr: Term): Promise<Term | null> {
  const ev = await giac();
  return termFromGiac(ev(`numer(normal(${toGiac(expr)}))`));
}

/** A rational expression on one fraction: [numerator, denominator] (1/x - 42 → [1 - 42·x, x]). */
export async function fractionOf(expr: Term): Promise<[Term, Term] | null> {
  const ev = await giac();
  const g = `normal(${toGiac(expr)})`;
  const n = termFromGiac(ev(`numer(${g})`));
  const d = termFromGiac(ev(`denom(${g})`));
  return n && d ? [n, d] : null;
}
