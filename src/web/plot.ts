/*
 * Graphs of functions of one variable: the data the notebook draws.
 *
 * A graph is an illustration, not a proof: the curve is sampled with
 * floating-point numbers (fast, no Giac). What is exact comes from the table of
 * variations and is shown as such: where f is not defined the curve is cut, an
 * infinite limit gives a dashed vertical asymptote, a jump a full and a hollow
 * point, the extrema a point labelled with their exact values.
 */
import { enclose } from './intervals';
import type { Term } from './terms';

export interface GraphPoint {
  x: number;
  y: number;
  /** Full: a value reached; hollow: a limit not reached. */
  filled: boolean;
  label?: string;
  /** An inflection point: drawn apart. */
  inflection?: boolean;
}

export interface GraphData {
  /** Graph of f on [-π, π]: what is drawn. */
  heading: string;
  /** The function's name and variable, and its rule (the variable as { t: 'var' }), sampled where it is drawn. */
  name: string;
  x: string;
  rule: Term;
  /** The window first shown. */
  xmin: number;
  xmax: number;
  ymin: number;
  ymax: number;
  /** Where the curve is cut: f not defined there, or a jump. */
  breaks: number[];
  /** Vertical asymptotes, at the points where a limit is infinite. */
  asymptotes: number[];
  /** Horizontal and oblique asymptotes y = a·x + b, drawn from `from` towards the side of ±∞. */
  lines: { a: number; b: number; side: 1 | -1; from: number; label: string; below?: boolean }[];
  /** The equations written along the vertical asymptotes. */
  verticalLabels: { x: number; label: string }[];
  /** Points of the table (one period for a periodic f: repeated where drawn). */
  points: GraphPoint[];
  period: number | null;
  /** Ticks on the x-axis in multiples of π/2 (a periodic or trigonometric function). */
  piTicks: boolean;
  /** Several curves (graph(f, g, …)): the name in the legend, the other curves, their intersection points. */
  legend?: string;
  others?: GraphData[];
  intersections?: GraphPoint[];
}

/** The value of a closed number, as a float (from its exact enclosure); NaN if it cannot be enclosed. */
export function floatOf(t: Term): number {
  if (t.t === 'num') return Number(t.p) / Number(t.q);
  const e = enclose(t);
  if (!e) return NaN;
  return (Number(e.lo.p) / Number(e.lo.q) + Number(e.hi.p) / Number(e.hi.q)) / 2;
}

/** The rule at a float: NaN where it is not defined (a pole, √ of a negative number…). */
export function evalAt(t: Term, x: string, v: number): number {
  const ev = (u: Term): number => {
    switch (u.t) {
      case 'num': return Number(u.p) / Number(u.q);
      case 'var': case 'sym': return u.name === x ? v : NaN;
      case 'op': break;
      default: return NaN;
    }
    const a = u.args.map((w) => (w.t === 'op' && (w.op === 'piece' || w.op === 'otherwise') ? NaN : ev(w)));
    switch (u.op) {
      case 'add': return a[0] + a[1];
      case 'sub': return a[0] - a[1];
      case 'mul': case 'jmul': return a[0] * a[1];
      case 'div': return a[1] === 0 ? NaN : a[0] / a[1];
      case 'neg': return -a[0];
      case 'pow': {
        const r = Math.pow(a[0], a[1]);
        // A negative number to the power 1/3: the real cube root, as in ℝ.
        if (Number.isNaN(r) && a[0] < 0 && u.args[1].t === 'num' && u.args[1].q % 2n === 1n) return (u.args[1].p % 2n === 0n ? 1 : -1) * Math.pow(-a[0], a[1]);
        return r;
      }
      case 'pi': return Math.PI;
      case 'euler': return Math.E;
      case 'fn:sin': return Math.sin(a[0]);
      case 'fn:cos': return Math.cos(a[0]);
      case 'fn:tan': return Math.abs(Math.cos(a[0])) < 1e-12 ? NaN : Math.tan(a[0]);
      case 'fn:exp': return Math.exp(a[0]);
      case 'fn:ln': return a[0] > 0 ? Math.log(a[0]) : NaN;
      case 'fn:sqrt': return a[0] >= 0 ? Math.sqrt(a[0]) : NaN;
      case 'fn:abs': return Math.abs(a[0]);
      case 'fn:arcsin': return a[0] >= -1 && a[0] <= 1 ? Math.asin(a[0]) : NaN;
      case 'fn:arccos': return a[0] >= -1 && a[0] <= 1 ? Math.acos(a[0]) : NaN;
      case 'fn:arctan': return Math.atan(a[0]);
      case 'fn:floor': return Math.floor(a[0]);
      case 'fn:ceil': return Math.ceil(a[0]);
      case 'pieces': {
        // The first piece whose condition holds (otherwise: the last one).
        for (const p of u.args) {
          if (p.t !== 'op') continue;
          const [rule, c] = p.args;
          if (c.t === 'op' && c.op === 'otherwise') return ev(rule);
          if (holds(c)) return ev(rule);
        }
        return NaN;
      }
    }
    return NaN;
  };
  const holds = (c: Term): boolean => {
    if (c.t !== 'op') return false;
    const [l, r] = c.args;
    switch (c.op) {
      case 'lt': return ev(l) < ev(r);
      case 'le': return ev(l) <= ev(r);
      case 'gt': return ev(l) > ev(r);
      case 'ge': return ev(l) >= ev(r);
      case 'eq': return Math.abs(ev(l) - ev(r)) < 1e-12;
      case 'neq': return Math.abs(ev(l) - ev(r)) >= 1e-12;
      case 'and': return holds(l) && holds(r);
      case 'or': return holds(l) || holds(r);
      case 'not': return !holds(l);
      case 'in': return inSet(ev(l), r);
      case 'notin': return !inSet(ev(l), r);
    }
    return false;
  };
  const inSet = (w: number, S: Term): boolean => {
    if (S.t === 'set') return S.name === 'R' || (S.name === 'Z' && Number.isInteger(w)) || (S.name === 'N' && Number.isInteger(w) && w >= 0);
    if (S.t !== 'op') return false;
    const end = (e: Term) => (e.t === 'op' && e.op === 'inf' ? Infinity : e.t === 'op' && e.op === 'neg' && e.args[0].t === 'op' && e.args[0].op === 'inf' ? -Infinity : ev(e));
    switch (S.op) {
      case 'icc': return w >= end(S.args[0]) && w <= end(S.args[1]);
      case 'ico': return w >= end(S.args[0]) && w < end(S.args[1]);
      case 'ioc': return w > end(S.args[0]) && w <= end(S.args[1]);
      case 'ioo': return w > end(S.args[0]) && w < end(S.args[1]);
      case 'finite': return S.args.some((e) => Math.abs(ev(e) - w) < 1e-12);
      case 'union': return inSet(w, S.args[0]) || inSet(w, S.args[1]);
      case 'inter': return inSet(w, S.args[0]) && inSet(w, S.args[1]);
      case 'setminus': return inSet(w, S.args[0]) && !inSet(w, S.args[1]);
    }
    return false;
  };
  const r = ev(t);
  return Number.isFinite(r) ? r : NaN;
}

/** Whether a rule uses sin, cos or tan (π on the x-axis then). */
export function isTrigonometric(t: Term): boolean {
  return t.t === 'op' && (['fn:sin', 'fn:cos', 'fn:tan'].includes(t.op) || t.args.some(isTrigonometric));
}

/** A y-window from the values that matter and the samples, poles left out (quantiles), with a margin. */
export function yWindow(important: number[], samples: number[]): [number, number] {
  const ys = samples.filter(Number.isFinite).sort((a, b) => a - b);
  const keep = important.filter(Number.isFinite);
  let lo: number, hi: number;
  if (ys.length) {
    const at = (p: number) => ys[Math.min(ys.length - 1, Math.max(0, Math.round(p * (ys.length - 1))))];
    lo = at(0.03);
    hi = at(0.97);
    // A curve that runs away (10·exp(-3x) on [-5, 5] reaches 3·10⁷): the window is
    // kept around the bulk of the values, the median ± 10 times their median deviation.
    const median = at(0.5);
    const deviations = ys.map((y) => Math.abs(y - median)).sort((a, b) => a - b);
    const mad = deviations[Math.floor(deviations.length / 2)];
    if (mad > 0) {
      lo = Math.max(lo, median - 10 * mad);
      hi = Math.min(hi, median + 10 * mad);
    }
  } else {
    lo = -1;
    hi = 1;
  }
  for (const v of keep) { lo = Math.min(lo, v); hi = Math.max(hi, v); }
  if (hi - lo < 1e-9) { lo -= 1; hi += 1; }
  const pad = (hi - lo) * 0.12;
  return [lo - pad, hi + pad];
}

/** The values and their copies v + kT inside [xmin, xmax] (the values themselves when there is no period). */
export function periodicCopies(values: number[], period: number | null, xmin: number, xmax: number): number[] {
  if (!period) return values;
  const out: number[] = [];
  for (const v of values) {
    for (let k = Math.ceil((xmin - v) / period); v + k * period <= xmax + 1e-9; k++) out.push(v + k * period);
  }
  return out;
}

/**
 * The curve on [xmin, xmax], n samples, as polylines: cut at the breaks and
 * where the rule has no value. Values far from the others are kept (the
 * drawing clips them).
 */
export function sampleCurves(rule: Term, x: string, xmin: number, xmax: number, breaks: number[], n = 800): [number, number][][] {
  const sorted = [...breaks].sort((p, q) => p - q);
  const curves: [number, number][][] = [];
  let current: [number, number][] = [];
  let prev = -Infinity;
  for (let k = 0; k <= n; k++) {
    const t = xmin + ((xmax - xmin) * k) / n;
    const at = sorted.some((w) => Math.abs(w - t) < 1e-9 * Math.max(1, Math.abs(w)));
    const crossed = at || sorted.some((w) => w > prev && w < t);
    if (crossed && current.length) { curves.push(current); current = []; }
    prev = t;
    if (at) continue;
    const y = evalAt(rule, x, t);
    if (Number.isNaN(y)) { if (current.length) curves.push(current); current = []; continue; }
    current.push([t, y]);
  }
  if (current.length) curves.push(current);
  return curves;
}
