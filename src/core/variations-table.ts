/*
 * The table of variations as data, and as text for the console.
 *
 *   x      | -∞          -1          1          +∞
 *   ∂f(x)  |       +      0     −    0     +
 *          |              3                    +∞
 *   f      |       ↗             ↘        ↗
 *          | -∞                       -1
 *
 * The row of f has three lines: each value sits at the height where the
 * arrows put it (top after ↗ or before ↘, bottom otherwise). ‖ marks a point
 * where f (or ∂f) is not defined; a zone where f is not defined is written so.
 */

import type { GraphData } from './plot';

/** A value in the row of f, and where it sits. */
export interface Cell { text: string; pos: 'top' | 'middle' | 'bottom' }

/** A point of the row of x. */
export interface Column {
  label: string;
  /** In the row of ∂f: 0, ‖ (∂f not defined there), or nothing. */
  derivative: '' | '0' | '‖';
  /** f not defined at the point: a double bar, a limit on each side. */
  excluded: boolean;
  value?: Cell;
  left?: Cell;
  right?: Cell;
}

/** Between two points: the sign of ∂f and the direction of f, or a zone where f is not defined. */
export interface Span { sign: '+' | '−' | '0' | ''; arrow: 'up' | 'down' | 'flat' | 'undefined' | 'outside' }

export interface VariationTable {
  /** What is studied: f, its restriction or its extension. */
  heading: string;
  x: string;
  /** The names in the first column: ∂f(x) and f. */
  derivativeName: string;
  name: string;
  columns: Column[];
  spans: Span[];
  /** Local and global extrema, one sentence each. */
  extrema: string[];
  /** The justification, as a proof tree. */
  justification: string;
  /** Its graph, drawn folded under it in the notebook. */
  graph?: GraphData;
  /** Text around the table, when it is part of a longer answer (about f, all). */
  before?: string[];
  after?: string[];
}

const ARROW: Record<Span['arrow'], string> = { up: '↗', down: '↘', flat: '→', undefined: '', outside: '' };
const width = (s: string) => [...s].length;
const pad = (s: string, n: number) => s + ' '.repeat(Math.max(0, n - width(s)));
const center = (s: string, n: number) => {
  const left = Math.floor((n - width(s)) / 2);
  return ' '.repeat(Math.max(0, left)) + s + ' '.repeat(Math.max(0, n - width(s) - left));
};

/** The table as text: five lines, columns aligned. */
export function tableText(t: VariationTable): string {
  const head = [t.x, `${t.derivativeName}(${t.x})`, '', t.name, ''];
  const headWidth = Math.max(...head.map(width)) + 1;
  // A column: the point's texts on each line; a span: the sign and the arrow.
  const lines: string[][] = [[], [], [], [], []];
  t.columns.forEach((c, i) => {
    const POS: Cell['pos'][] = ['top', 'middle', 'bottom'];
    let cells: string[];
    if (c.excluded || c.left || c.right) {
      // Two sides around a bar (‖ where f is not defined, | where it jumps), the bars aligned.
      const bar = c.excluded ? '‖' : '|';
      const sideText = (s: Cell | undefined, pos: Cell['pos']) => (s?.pos === pos ? s.text : '');
      const side = Math.max(...POS.flatMap((p) => [sideText(c.left, p), sideText(c.right, p)]).map(width), 0);
      const row = (p: Cell['pos']) => {
        const l = sideText(c.left, p);
        const r = sideText(c.right, p);
        const mid = !c.excluded && c.value?.pos === p ? c.value.text : bar;
        return `${' '.repeat(side - width(l))}${l} ${mid} ${pad(r, side)}`;
      };
      const rows = POS.map(row);
      const w = Math.max(...rows.map(width), width(c.label));
      cells = [center(c.label, w), center(c.derivative, w), ...rows.map((r) => center(r, w))];
    } else {
      const at = (pos: Cell['pos']) => (c.value?.pos === pos ? c.value.text : '');
      cells = [c.label, c.derivative, at('top'), at('middle'), at('bottom')];
      const w = Math.max(...cells.map(width), 1);
      cells = cells.map((s) => center(s, w));
    }
    cells.forEach((s, k) => lines[k].push(s));
    const span = t.spans[i];
    if (!span) return;
    const zone = span.arrow === 'undefined' ? 'not defined' : span.arrow === 'outside' ? 'not in the set' : '';
    const sw = Math.max(5, width(zone) + 2);
    lines[0].push(' '.repeat(sw));
    lines[1].push(center(zone ? '' : span.sign, sw));
    lines[2].push(' '.repeat(sw));
    lines[3].push(center(zone || ARROW[span.arrow], sw));
    lines[4].push(' '.repeat(sw));
  });
  return lines.map((cells, k) => `${pad(head[k], headWidth)}| ${cells.join(' ')}`.trimEnd()).join('\n');
}

/**
 * A table of signs: the row of x, a row per factor, then the row of the whole
 * expression. In a row, each point gets 0 (the factor vanishes), ‖ (not
 * defined) or nothing, and each interval a sign.
 */
export interface SignRow {
  label: string;
  /** At each point: '0', '‖' or ''. */
  at: string[];
  /** On each interval: '+', '−', or '' (outside the set, or where nothing is defined). */
  on: string[];
}

export interface SignTable {
  heading: string;
  x: string;
  points: string[];
  /** Each interval: defined, or a zone where the expression is not defined, or outside the set. */
  zones: ('defined' | 'undefined' | 'outside')[];
  rows: SignRow[];
  /** The sign as a sentence, and the justification. */
  sentence: string;
  justification: string;
}

/** The table of signs as text, its columns aligned. */
export function signTableText(t: SignTable): string {
  const head = [t.x, ...t.rows.map((r) => r.label)];
  const headWidth = Math.max(...head.map(width)) + 1;
  const lines: string[][] = head.map(() => []);
  t.points.forEach((p, i) => {
    const cells = [p, ...t.rows.map((r) => r.at[i])];
    const w = Math.max(...cells.map(width), 1);
    cells.forEach((s, k) => lines[k].push(center(s, w)));
    if (i >= t.zones.length) return;
    const zone = t.zones[i] === 'undefined' ? 'not defined' : t.zones[i] === 'outside' ? 'not in the set' : '';
    const sw = Math.max(5, width(zone) + 2);
    lines[0].push(' '.repeat(sw));
    t.rows.forEach((r, k) => lines[k + 1].push(center(zone ? (k === t.rows.length - 1 ? zone : '') : r.on[i], sw)));
  });
  return lines.map((cells, k) => `${pad(head[k], headWidth)}| ${cells.join(' ')}`.trimEnd()).join('\n');
}
