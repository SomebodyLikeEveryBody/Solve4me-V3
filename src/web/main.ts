/*
 * Solve4Me notebook: cells of S4M statements, run by a kernel in a worker.
 *
 * Execution model, as in Jupyter: cells run in the order you run them and
 * the kernel keeps the state between cells. "Run all" restarts the kernel
 * and runs every cell from top to bottom.
 *
 * Two modes, as in Jupyter:
 *   edit mode     the caret is in a cell's text (click the text, or Enter)
 *   command mode  the cell itself is selected (click beside the text, or
 *                 Escape): ↑/↓ select the cell above/below, Delete removes it,
 *                 A/B insert a cell above/below, Ctrl+↑/↓ move it,
 *                 Ctrl+C copies the whole cell (statements and results)
 *
 * Cells are also moved by dragging their left margin (the [n]: prompt).
 */
import './style.css';
import { EXAMPLE_NOTEBOOK } from './example';
import { Kernel, KernelTimeout, type KernelStatus } from './kernel';
import type { StatementResult } from './protocol';
import type { SignTable, Cell as TableCell, Column, Span, VariationTable } from '../core/variations-table';
import { evalAt, periodicCopies, sampleCurves, type GraphData } from '../core/plot';

const STORAGE_KEY = 's4m.notebook';
const TIMEOUT_MS = Number(new URLSearchParams(location.search).get('timeout')) || 15000;
/** Tooltips of the symbols that are not obvious. */
const SYMBOL_NAMES: Record<string, string> = { 'ⅇ': "Euler's number", 'ⅈ': 'imaginary unit', '𝒫': 'power set', '𝓕_A': 'set of maps', 'ƒ': 'function defined by a rule: ƒ(x ↦ …)', '↦': 'maps to', '∂': 'derivative: ∂f, ∂(x^2), ∂_x(x·y)', '⁺': 'from the right: lim(g, x → 0⁺)', '⁻': 'from the left: lim(g, x → 0⁻)' };
const SYMBOLS = ['∈', '∉', '⊆', '⊊', '∀', '∧', '∨', '¬', '⇒', '≤', '≥', '≠', '→', 'ℕ', 'ℤ', 'ℚ', 'ℝ', 'ℂ', 'π', 'ⅇ', 'ⅈ', '∞', '𝒫', '𝓕_A', 'ƒ', '↦', '∂', '⁺', '⁻', '×', '⟦', '⟧', '∘', 'ℵ₀', 'ℵ₁', '𝔠'];

interface Cell {
  el: HTMLElement;
  input: HTMLTextAreaElement;
  output: HTMLElement;
  counter: HTMLElement;
  /** Results of the last run, and the source they came from: for copying. */
  results: StatementResult[];
  ranSource: string;
}

const cellsEl = document.getElementById('cells')!;
const statusEl = document.getElementById('kernel-status')!;
const cells: Cell[] = [];
let lastFocused: HTMLTextAreaElement | null = null;
let selected: Cell | null = null;

const STATUS_TEXT: Record<KernelStatus, string> = {
  starting: 'Kernel starting…',
  idle: 'Kernel idle',
  busy: 'Running…',
  'loading-giac': 'Loading Giac…',
};
const kernel = new Kernel(TIMEOUT_MS, (s) => {
  statusEl.textContent = STATUS_TEXT[s];
  statusEl.dataset.status = s;
});

// ------------------------------------------------------------------ cells

function createCell(source = '', at = cells.length): Cell {
  const el = document.createElement('div');
  el.className = 'cell';
  el.tabIndex = 0; // focusable: this is what makes command mode possible
  el.innerHTML = `
    <div class="counter" draggable="true" title="Drag to move the cell">[ ]:</div>
    <div class="body">
      <textarea spellcheck="false" autocomplete="off" rows="1"
        placeholder="S4M statements, one per line — Shift+Enter to run"></textarea>
      <div class="output"></div>
    </div>
    <div class="tools">
      <button data-act="run" title="Run (Ctrl+Enter)">▶</button>
      <button data-act="up" title="Move up (Ctrl+↑)">↑</button>
      <button data-act="down" title="Move down (Ctrl+↓)">↓</button>
      <button data-act="add" title="Insert a cell below (B)">+</button>
      <button data-act="delete" title="Delete (Delete)">✕</button>
      <button data-act="copy" title="Copy the cell: statements and results, with their numbers">⧉</button>
    </div>`;
  const cell: Cell = {
    el,
    input: el.querySelector('textarea')!,
    output: el.querySelector('.output')!,
    counter: el.querySelector('.counter')!,
    results: [],
    ranSource: '',
  };
  cell.input.value = source;
  cell.input.addEventListener('input', () => {
    autosize(cell.input);
    save();
  });
  cell.input.addEventListener('focus', () => {
    lastFocused = cell.input;
    markSelected(cell, 'edit');
  });
  cell.input.addEventListener('keydown', (e) => onKey(e, cell));
  // A click anywhere in the cell except its text and its buttons selects the cell (command mode).
  el.addEventListener('mousedown', (e) => {
    const target = e.target as HTMLElement;
    if (target.closest('textarea, button')) return;
    // The default action must stay on the drag handle (it starts a drag) and on
    // the results (it selects their text, to copy a part of it).
    if (!target.closest('.counter, .output')) e.preventDefault(); // otherwise the browser would move the focus elsewhere
    selectCell(cell);
  });
  el.addEventListener('keydown', (e) => {
    if (e.target === el) onCommandKey(e, cell);
  });
  const handle = el.querySelector<HTMLElement>('.counter')!;
  handle.addEventListener('dragstart', (e) => startDrag(e, cell));
  handle.addEventListener('dragend', endDrag);
  el.querySelector('.tools')!.addEventListener('click', (e) => {
    const act = (e.target as HTMLElement).dataset.act;
    if (act) onTool(act, cell);
  });
  cells.splice(at, 0, cell);
  cellsEl.insertBefore(el, cellsEl.children[at] ?? null);
  requestAnimationFrame(() => autosize(cell.input));
  return cell;
}

function removeCell(cell: Cell): void {
  const i = cells.indexOf(cell);
  const wasSelected = selected === cell;
  cells.splice(i, 1);
  cell.el.remove();
  if (selected === cell) selected = null;
  if (cells.length === 0) createCell();
  // Like Jupyter: the selection moves to the cell that took its place (or the new last one).
  if (wasSelected) selectCell(cells[Math.min(i, cells.length - 1)]);
  save();
}

function moveCell(cell: Cell, delta: number): void {
  const i = cells.indexOf(cell);
  const j = i + delta;
  if (j < 0 || j >= cells.length) return;
  moveTo(cell, delta < 0 ? j : j + 1);
}

/** Moves a cell so that it comes just before the cell now at position `before` (cells.length: at the end). */
function moveTo(cell: Cell, before: number): void {
  const i = cells.indexOf(cell);
  if (before === i || before === i + 1) return; // already there
  const anchor = cells[before]?.el ?? null;
  // Moving an element in the page drops its focus: restore it afterwards.
  const focus = document.activeElement;
  cells.splice(i, 1);
  cells.splice(before > i ? before - 1 : before, 0, cell);
  cellsEl.insertBefore(cell.el, anchor);
  if (focus instanceof HTMLElement && cell.el.contains(focus)) focus.focus({ preventScroll: true });
  cell.el.scrollIntoView({ block: 'nearest' });
  save();
}

// ------------------------------------------------------------------ drag and drop

let dragged: Cell | null = null;
const dropLine = document.createElement('div');
dropLine.className = 'drop-line';

function startDrag(e: DragEvent, cell: Cell): void {
  dragged = cell;
  e.dataTransfer!.effectAllowed = 'move';
  e.dataTransfer!.setData('text/plain', ''); // required by Firefox to start a drag
  e.dataTransfer!.setDragImage(cell.el, 20, 20);
  cell.el.classList.add('dragging');
}

function endDrag(): void {
  dragged?.el.classList.remove('dragging');
  dragged = null;
  dropLine.remove();
}

/** Where a drop at height y would put the cell: before the first cell whose middle is below y. */
function dropIndex(y: number): number {
  const i = cells.findIndex((c) => {
    const r = c.el.getBoundingClientRect();
    return y < r.top + r.height / 2;
  });
  return i < 0 ? cells.length : i;
}

// Listened on the whole page: a drop below the last cell puts the cell at the end.
document.addEventListener('dragover', (e) => {
  if (!dragged) return;
  e.preventDefault(); // allows the drop
  e.dataTransfer!.dropEffect = 'move';
  const i = dropIndex(e.clientY);
  // The blue line shows where the cell will land.
  cellsEl.insertBefore(dropLine, cells[i]?.el ?? null);
});

document.addEventListener('drop', (e) => {
  if (!dragged) return;
  e.preventDefault();
  const cell = dragged;
  endDrag();
  moveTo(cell, dropIndex(e.clientY));
  selectCell(cell);
});

function autosize(t: HTMLTextAreaElement): void {
  t.style.height = 'auto';
  t.style.height = `${t.scrollHeight}px`;
}

// ------------------------------------------------------------------ selection (command mode)

function markSelected(cell: Cell, mode: 'command' | 'edit'): void {
  if (selected && selected !== cell) selected.el.classList.remove('selected', 'editing');
  selected = cell;
  cell.el.classList.add('selected');
  cell.el.classList.toggle('editing', mode === 'edit');
}

/** Command mode: the cell is focused, not its text. */
function selectCell(cell: Cell): void {
  markSelected(cell, 'command');
  cell.el.focus({ preventScroll: true });
  cell.el.scrollIntoView({ block: 'nearest' });
}

function onCommandKey(e: KeyboardEvent, cell: Cell): void {
  const i = cells.indexOf(cell);
  // Ctrl+C on a selected cell copies all of it, like its ⧉ button,
  // unless some text of its results is selected: then that text is copied, as usual.
  if ((e.key === 'c' || e.key === 'C') && (e.ctrlKey || e.metaKey) && !e.altKey && !e.shiftKey) {
    if (String(window.getSelection() ?? '')) return;
    e.preventDefault();
    onTool('copy', cell);
    return;
  }
  switch (e.key) {
    case 'ArrowUp':
      e.preventDefault();
      if (e.ctrlKey || e.metaKey) moveCell(cell, -1);
      else if (i > 0) selectCell(cells[i - 1]);
      break;
    case 'ArrowDown':
      e.preventDefault();
      if (e.ctrlKey || e.metaKey) moveCell(cell, 1);
      else if (i < cells.length - 1) selectCell(cells[i + 1]);
      break;
    case 'Delete':
      e.preventDefault();
      removeCell(cell);
      break;
    case 'a':
    case 'A':
    case 'b':
    case 'B':
      if (e.ctrlKey || e.metaKey || e.altKey) return;
      e.preventDefault();
      // As in Jupyter: the new cell is selected, Enter to type in it.
      selectCell(createCell('', i + (e.key.toLowerCase() === 'b' ? 1 : 0)));
      save();
      break;
    case 'Enter':
      e.preventDefault();
      if (!runShortcut(e, cell, 'command')) focusCell(cell); // plain Enter: back to edit mode
      break;
  }
}

function focusCell(cell: Cell): void {
  cell.input.focus();
  cell.input.setSelectionRange(cell.input.value.length, cell.input.value.length);
}

// ------------------------------------------------------------------ running

// One cell runs at a time; the others wait their turn, shown with an hourglass (⏳), as in Jupyter.
let queue: Promise<void> = Promise.resolve();

/** Runs the cell after the ones already waiting. */
function enqueue(cell: Cell): Promise<void> {
  cell.el.dataset.state = 'queued';
  cell.counter.textContent = '[⏳]:';
  cell.counter.title = 'Waiting for the cells before it to run';
  queue = queue.then(() => runCell(cell)).catch(() => undefined);
  return queue;
}

/** While a cell runs, its prompt shows a spinner. */
function showRunning(cell: Cell): void {
  const spinner = document.createElement('span');
  spinner.className = 'spinner';
  spinner.setAttribute('aria-label', 'running');
  cell.counter.replaceChildren('[', spinner, ']:');
  cell.counter.title = 'Running';
}

async function runCell(cell: Cell): Promise<void> {
  cell.el.dataset.state = 'running';
  showRunning(cell);
  cell.output.replaceChildren();
  cell.results = [];
  let results: StatementResult[];
  const source = cell.input.value;
  try {
    results = await kernel.run(source.split('\n'));
  } catch (e) {
    cell.counter.textContent = '[ ]:';
    cell.counter.title = 'Drag to move the cell';
    cell.el.dataset.state = 'error';
    appendBlock(cell, 0, e instanceof KernelTimeout ? e.message : `Kernel error: ${(e as Error).message}`, 'error');
    return;
  }
  // The cell's prompt shows the numbers of its statements: [4] or [4-7].
  const numbers = results.map((r) => r.n).filter((n) => n > 0);
  cell.counter.title = 'Drag to move the cell';
  cell.counter.textContent = !numbers.length ? '[ ]:'
    : numbers.length === 1 ? `[${numbers[0]}]:` : `[${numbers[0]}-${numbers[numbers.length - 1]}]:`;
  cell.results = results;
  cell.ranSource = source;
  let ok = true;
  for (const r of results) {
    const copy = () => formatStatement(r);
    if (r.error) {
      ok = false;
      appendBlock(cell, r.n, `${r.line}\n${r.error}`, 'error', copy);
    } else if (r.graph) {
      appendBlock(cell, r.n, '', 'plain variations', copy, graphBlock(r.output, r.graph));
    } else if (r.signTable) {
      appendBlock(cell, r.n, '', 'plain variations', copy, signsView(r.signTable));
    } else if (r.table) {
      appendBlock(cell, r.n, '', 'plain variations', copy, variationsView(r.table));
    } else {
      // A statement with no output still shows its number, since messages may refer to it.
      appendBlock(cell, r.n, r.output || r.line, r.output ? answerClass(r.output) : 'echo', copy);
    }
  }
  cell.el.dataset.state = ok ? 'done' : 'error';
}

function answerClass(output: string): string {
  const first = output.split(/[\s,—]/)[0];
  const classes: Record<string, string> = {
    True: 'true', False: 'false', Independent: 'independent', Unknown: 'unknown',
    // Echo of a declaration or hypothesis: a discreet confirmation, not an answer.
    Let: 'echo', Assume: 'echo',
  };
  return classes[first] ?? 'plain';
}

/**
 * One result, with the statement number messages refer to ("statement 4") in front of it,
 * and a copy button shown on hover. `copy` gives the text to copy (by default, the result).
 */
function appendBlock(cell: Cell, n: number, text: string, kind: string, copy: () => string = () => text, content?: HTMLElement): void {
  const row = document.createElement('div');
  row.className = 'result-row';
  const no = document.createElement('span');
  no.className = 'statement-no';
  no.textContent = n > 0 ? String(n) : '';
  if (n > 0) no.title = `statement ${n}`;
  const pre = document.createElement(content ? 'div' : 'pre');
  pre.className = `result ${kind}`;
  if (content) pre.append(content);
  else pre.textContent = text;
  const button = document.createElement('button');
  button.className = 'copy';
  button.textContent = '⧉';
  button.title = 'Copy this statement and its result';
  button.addEventListener('click', () => void copyText(copy(), button));
  row.append(no, pre, button);
  cell.output.append(row);
}

// ------------------------------------------------------------------ tables of variations

const SVG = 'http://www.w3.org/2000/svg';

/** The table of variations as an HTML table: arrows drawn, values at their heights, the justification folded. */
function variationsView(t: VariationTable): HTMLElement {
  const box = document.createElement('div');
  const el = <K extends keyof HTMLElementTagNameMap>(tag: K, cls?: string, text?: string): HTMLElementTagNameMap[K] => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined) e.textContent = text;
    return e;
  };
  if (t.before?.length) box.append(el('pre', 'vt-text', t.before.join('\n')));
  if (t.heading) box.append(el('div', 'vt-heading', t.heading));
  const table = el('table', 'vt');
  const rows = [el('tr', 'vt-x'), el('tr', 'vt-d'), el('tr', 'vt-f')];
  rows[0].append(el('th', '', t.x));
  rows[1].append(el('th', '', `${t.derivativeName}(${t.x})`));
  rows[2].append(el('th', '', t.name));
  const slots = (c: Column): HTMLElement => {
    // Three heights; around a bar (‖ not defined, | a jump) the sides of the point.
    const grid = el('div', `vt-slots${c.excluded || c.left || c.right ? ' sides' : ''}`);
    for (const pos of ['top', 'middle', 'bottom'] as TableCell['pos'][]) {
      const at = (s?: TableCell) => (s?.pos === pos ? s.text : '');
      if (c.excluded || c.left || c.right) {
        grid.append(el('span', 'vt-left', at(c.left)));
        grid.append(el('span', c.excluded ? 'vt-bar excluded' : 'vt-bar', c.excluded ? '' : at(c.value)));
        grid.append(el('span', 'vt-right', at(c.right)));
      } else {
        grid.append(el('span', '', at(c.value)));
      }
    }
    return grid;
  };
  const arrow = (s: Span): HTMLElement | SVGElement => {
    if (s.arrow === 'undefined' || s.arrow === 'outside') return el('span', 'vt-zone', s.arrow === 'undefined' ? 'not defined' : 'not in the set');
    const svg = document.createElementNS(SVG, 'svg');
    svg.setAttribute('viewBox', '0 0 48 44');
    svg.setAttribute('class', 'vt-arrow');
    const [x1, y1, x2, y2] = s.arrow === 'up' ? [4, 40, 42, 6] : s.arrow === 'down' ? [4, 4, 42, 38] : [4, 22, 42, 22];
    const line = document.createElementNS(SVG, 'line');
    Object.entries({ x1, y1, x2, y2 }).forEach(([k, v]) => line.setAttribute(k, String(v)));
    // The head: two short strokes back from the tip.
    const a = Math.atan2(y2 - y1, x2 - x1);
    const head = document.createElementNS(SVG, 'polyline');
    const p = (da: number) => `${x2 - 7 * Math.cos(a + da)},${y2 - 7 * Math.sin(a + da)}`;
    head.setAttribute('points', `${p(0.45)} ${x2},${y2} ${p(-0.45)}`);
    svg.append(line, head);
    return svg;
  };
  t.columns.forEach((c, i) => {
    const point = (r: number, content: Node | string) => {
      const td = el('td', `vt-point${c.excluded ? ' excluded' : ''}`);
      td.append(content);
      rows[r].append(td);
    };
    point(0, c.label);
    point(1, c.derivative === '‖' ? el('span', 'vt-bar excluded') : c.derivative);
    point(2, slots(c));
    const s = t.spans[i];
    if (!s) return;
    const zone = s.arrow === 'undefined' || s.arrow === 'outside';
    const span = (r: number, content: Node | string) => {
      const td = el('td', `vt-span${zone ? ' zone' : ''}`);
      td.append(content);
      rows[r].append(td);
    };
    span(0, '');
    span(1, zone ? '' : s.sign);
    span(2, arrow(s));
  });
  table.append(...rows);
  const scroll = el('div', 'vt-scroll');
  scroll.append(table);
  box.append(scroll);
  for (const line of t.extrema) box.append(el('div', 'vt-extrema', line));
  if (t.after?.length) box.append(el('pre', 'vt-text', t.after.join('\n')));
  if (t.graph) {
    const graph = el('details', 'vt-why');
    graph.append(el('summary', '', 'Graph'), graphWithHint(t.graph));
    box.append(graph);
  }
  const details = el('details', 'vt-why');
  details.append(el('summary', '', 'Justification'), el('pre', '', t.justification));
  box.append(details);
  return box;
}

// ------------------------------------------------------------------ tables of signs

/** The table of signs as an HTML table: a row per factor, then the expression; 0 and ‖ at the points. */
function signsView(t: SignTable): HTMLElement {
  const box = document.createElement('div');
  const el = <K extends keyof HTMLElementTagNameMap>(tag: K, cls?: string, text?: string): HTMLElementTagNameMap[K] => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined) e.textContent = text;
    return e;
  };
  box.append(el('div', 'vt-heading', t.heading));
  const table = el('table', 'vt st');
  const head = el('tr', 'vt-x');
  head.append(el('th', '', t.x));
  t.points.forEach((p, i) => {
    head.append(el('td', 'vt-point', p));
    if (i < t.zones.length) head.append(el('td', `vt-span${t.zones[i] !== 'defined' ? ' zone' : ''}`));
  });
  table.append(head);
  t.rows.forEach((r, k) => {
    const tr = el('tr', k === t.rows.length - 1 ? 'st-whole' : 'st-factor');
    tr.append(el('th', '', r.label));
    t.points.forEach((_, i) => {
      const td = el('td', 'vt-point');
      td.append(r.at[i] === '‖' ? el('span', 'vt-bar excluded') : r.at[i]);
      tr.append(td);
      if (i >= t.zones.length) return;
      const zone = t.zones[i] !== 'defined';
      const span = el('td', `vt-span${zone ? ' zone' : ''}`);
      if (zone && k === t.rows.length - 1) span.append(el('span', 'vt-zone', t.zones[i] === 'undefined' ? 'not defined' : 'not in the set'));
      else if (!zone) span.textContent = r.on[i];
      tr.append(span);
    });
    table.append(tr);
  });
  const scroll = el('div', 'vt-scroll');
  scroll.append(table);
  box.append(scroll);
  if (t.sentence) box.append(el('div', 'vt-extrema', t.sentence));
  const details = el('details', 'vt-why');
  details.append(el('summary', '', 'Justification'), el('pre', '', t.justification));
  box.append(details);
  return box;
}

// ------------------------------------------------------------------ graphs

function graphBlock(text: string, g: GraphData): HTMLElement {
  const box = document.createElement('div');
  const lines = text.split('\n');
  const pre = (t: string) => {
    const e = document.createElement('pre');
    e.className = 'graph-text';
    e.textContent = t;
    return e;
  };
  if (lines[0].startsWith(g.heading)) {
    // graph f, g: the heading, the graph, then what the console says below it (intersection points, justifications).
    const head = document.createElement('div');
    head.className = 'vt-heading';
    head.textContent = g.heading;
    box.append(head, graphWithHint(g));
    const rest = lines.slice(1).join('\n').trim();
    if (rest) box.append(pre(rest));
  } else {
    // about f, all: its lines, then the graph in place of "Graph: … drawn in the notebook".
    box.append(pre(lines.filter((l) => !/^Graph: .*drawn in the notebook$/.test(l)).join('\n')), graphWithHint(g));
  }
  return box;
}

/** The graph, how to move in it, and a button to see it full screen (from the window shown). */
function graphWithHint(g: GraphData): HTMLElement {
  const box = document.createElement('div');
  box.className = 'graph-box';
  const hint = document.createElement('div');
  hint.className = 'graph-hint';
  hint.textContent = 'Wheel: zoom (Shift or on the x-axis: horizontal only; Ctrl or on the y-axis: vertical only) · drag: move · double-click: first view · ◇ inflection point';
  const svg = graphView(g);
  const button = document.createElement('button');
  button.className = 'graph-full';
  button.textContent = '⛶';
  button.title = 'Full screen (Esc to come back)';
  button.addEventListener('click', () => openFullScreen(g, views.get(svg)));
  box.append(svg, button, hint);
  return box;
}

/** The graph over the whole page, from the window it had; × or Esc closes it. */
function openFullScreen(g: GraphData, from?: GraphWindow): void {
  const overlay = document.createElement('div');
  overlay.className = 'graph-overlay';
  const head = document.createElement('div');
  head.className = 'graph-overlay-head';
  head.textContent = g.heading;
  const close = document.createElement('button');
  close.className = 'graph-close';
  close.textContent = '×';
  close.title = 'Close (Esc)';
  // The drawing takes the shape of the screen, so that nothing is stretched.
  const W = 1000;
  const H = Math.max(400, Math.round((W * (window.innerHeight - 90)) / Math.max(1, window.innerWidth - 40)));
  const svg = graphView(g, { W, H, from });
  svg.classList.add('graph-large');
  const hint = document.createElement('div');
  hint.className = 'graph-hint';
  hint.textContent = 'Wheel: zoom (Shift or on the x-axis: horizontal only; Ctrl or on the y-axis: vertical only) · drag: move · double-click: first view · ◇ inflection point · Esc: close';
  overlay.append(head, close, svg, hint);
  const shut = () => {
    overlay.remove();
    document.removeEventListener('keydown', onKey, true);
  };
  const onKey = (e: KeyboardEvent) => {
    if (e.key !== 'Escape') return;
    e.preventDefault();
    e.stopPropagation(); // Esc here closes the graph, nothing else in the notebook
    shut();
  };
  close.addEventListener('click', shut);
  document.addEventListener('keydown', onKey, true);
  document.body.append(overlay);
  close.focus();
}

/** A step for about 6 ticks: 1, 2 or 5 times a power of ten (or of π/2). */
function tickStep(span: number): number {
  const raw = span / 6;
  const p = Math.pow(10, Math.floor(Math.log10(raw)));
  const m = raw / p;
  return (m < 1.5 ? 1 : m < 3.5 ? 2 : m < 7.5 ? 5 : 10) * p;
}

const SUPERSCRIPT: Record<string, string> = { '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴', '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹', '-': '⁻' };

/** A number for a tick or the hover: 2·10⁶, 1.5·10⁻⁴ when it is very large or very small. */
function compact(v: number, digits = 6): string {
  if (v === 0) return '0';
  const a = Math.abs(v);
  if (a >= 1e5 || a < 1e-3) {
    const k = Math.floor(Math.log10(a));
    const m = Math.round((v / Math.pow(10, k)) * 1000) / 1000;
    return `${m === 1 ? '' : m === -1 ? '-' : `${m}·`}10${String(k).split('').map((c) => SUPERSCRIPT[c]).join('')}`;
  }
  return String(Math.round(v * Math.pow(10, digits)) / Math.pow(10, digits));
}

function tickLabel(v: number, pi: boolean): string {
  if (pi) {
    const k = Math.round(v / (Math.PI / 2)); // in halves of π
    if (k === 0) return '0';
    if (k % 2 === 0) { const n = k / 2; return n === 1 ? 'π' : n === -1 ? '-π' : `${n}π`; }
    return k === 1 ? 'π/2' : k === -1 ? '-π/2' : `${k}π/2`;
  }
  return compact(v);
}

/**
 * The graph as an SVG: axes and ticks, the curve clipped to the frame,
 * asymptotes, points and labels. Interactive: the wheel zooms around the
 * pointer, dragging moves the window, a double-click comes back to the first
 * one; hovering shows the point of the curve with its coordinates. The curve is
 * sampled again for each window (plot.ts), so it stays smooth.
 */
interface GraphWindow { xmin: number; xmax: number; ymin: number; ymax: number }
/** The window each graph shows now (for the full screen to start from it). */
const views = new WeakMap<SVGElement, GraphWindow>();

function graphView(g: GraphData, size: { W: number; H: number; from?: GraphWindow } = { W: 560, H: 340 }): SVGElement {
  const { W, H } = size;
  const R = 16, Tm = 14, B = 28;
  // The left margin fits the longest label of the y-axis (computed for each window).
  let L = 44;
  const view: GraphWindow = { xmin: g.xmin, xmax: g.xmax, ymin: g.ymin, ymax: g.ymax };
  // Started from another window (full screen): the same x, and y widened to the new shape around its middle.
  if (size.from) {
    const f = size.from;
    Object.assign(view, f);
    const ratio = ((H - Tm - B) / (W - L - R)) / ((340 - Tm - B) / (560 - L - R));
    const mid = (f.ymin + f.ymax) / 2, half = ((f.ymax - f.ymin) / 2) * ratio;
    Object.assign(view, { ymin: mid - half, ymax: mid + half });
  }
  const sx = (x: number) => L + ((x - view.xmin) / (view.xmax - view.xmin)) * (W - L - R);
  const sy = (y: number) => Tm + ((view.ymax - y) / (view.ymax - view.ymin)) * (H - Tm - B);
  const ix = (px: number) => view.xmin + ((px - L) / (W - L - R)) * (view.xmax - view.xmin);
  const iy = (py: number) => view.ymax - ((py - Tm) / (H - Tm - B)) * (view.ymax - view.ymin);
  const svg = document.createElementNS(SVG, 'svg');
  svg.setAttribute('viewBox', `0 0 ${W} ${H}`);
  svg.setAttribute('class', 'graph');
  views.set(svg, view);
  const id = `clip${Math.random().toString(36).slice(2)}`;
  const make = (parent: Element, tag: string, attrs: Record<string, string | number>, text?: string) => {
    const e = document.createElementNS(SVG, tag);
    for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, String(v));
    if (text !== undefined) e.textContent = text;
    parent.append(e);
    return e;
  };
  const defs = make(svg, 'defs', {});
  const clip = make(defs, 'clipPath', { id });
  const clipRect = make(clip, 'rect', { x: L, y: Tm, width: W - L - R, height: H - Tm - B });
  const layer = make(svg, 'g', {});
  const curves = [g, ...(g.others ?? [])];
  const hover = make(svg, 'g', { class: 'graph-hover' });
  const yTicks = () => {
    const yStep = tickStep(view.ymax - view.ymin);
    const out: number[] = [];
    for (let v = Math.ceil(view.ymin / yStep) * yStep; v <= view.ymax + 1e-9; v += yStep) out.push(Math.abs(v) < yStep * 1e-9 ? 0 : v);
    return out;
  };
  const draw = () => {
    layer.replaceChildren();
    const ys = yTicks();
    L = Math.max(36, 12 + 6.3 * Math.max(...ys.map((v) => tickLabel(v, false).length)));
    clipRect.setAttribute('x', String(L));
    clipRect.setAttribute('width', String(W - L - R));
    make(layer, 'rect', { x: L, y: Tm, width: W - L - R, height: H - Tm - B, class: 'graph-frame' });
    const xStep = g.piTicks ? (Math.PI / 2) * Math.max(1, Math.round(tickStep(view.xmax - view.xmin) / (Math.PI / 2))) : tickStep(view.xmax - view.xmin);
    for (let v = Math.ceil(view.xmin / xStep) * xStep; v <= view.xmax + 1e-9; v += xStep) {
      make(layer, 'line', { x1: sx(v), y1: Tm, x2: sx(v), y2: H - B, class: 'graph-grid' });
      make(layer, 'text', { x: sx(v), y: H - B + 16, class: 'graph-tick', 'text-anchor': 'middle' }, tickLabel(v, g.piTicks && xStep >= Math.PI / 2 - 1e-9));
    }
    for (const v of ys) {
      make(layer, 'line', { x1: L, y1: sy(v), x2: W - R, y2: sy(v), class: 'graph-grid' });
      make(layer, 'text', { x: L - 6, y: sy(v) + 4, class: 'graph-tick', 'text-anchor': 'end' }, tickLabel(v, false));
    }
    if (view.ymin <= 0 && view.ymax >= 0) make(layer, 'line', { x1: L, y1: sy(0), x2: W - R, y2: sy(0), class: 'graph-axis' });
    if (view.xmin <= 0 && view.xmax >= 0) make(layer, 'line', { x1: sx(0), y1: Tm, x2: sx(0), y2: H - B, class: 'graph-axis' });
    const inside = (x: number) => x >= view.xmin - 1e-9 && x <= view.xmax + 1e-9;
    const label = (x: number, y: number, text: string) => {
      // The label goes outwards, away from the middle of the window, but not out of it near an edge.
      const u = (x - view.xmin) / (view.xmax - view.xmin);
      const right = u > 0.7 || (u < 0.5 - 1e-9 && u >= 0.3);
      make(layer, 'text', { x: sx(x) + (right ? -6 : 6), y: sy(y) - 7, class: 'graph-label', 'text-anchor': right ? 'end' : 'start' }, text);
    };
    const drawCurve = (c: GraphData, k: number) => {
      for (const a of periodicCopies(c.asymptotes, c.period, view.xmin, view.xmax)) {
        if (inside(a)) make(layer, 'line', { x1: sx(a), y1: Tm, x2: sx(a), y2: H - B, class: 'graph-asymptote' });
      }
      // Their equations: along the verticals (near the top), at the end of the others.
      for (const v of c.verticalLabels ?? []) {
        if (inside(v.x) && v.label) make(layer, 'text', { x: sx(v.x) + 4, y: Tm + 12, class: 'graph-asymptote-label' }, v.label);
      }
      for (const l of c.lines ?? []) {
        const x1 = l.side > 0 ? Math.max(l.from, view.xmin) : view.xmin;
        const x2 = l.side > 0 ? view.xmax : Math.min(l.from, view.xmax);
        if (x2 <= x1) continue;
        const y = (x: number) => l.a * x + l.b;
        make(layer, 'line', { x1: sx(x1), y1: sy(y(x1)), x2: sx(x2), y2: sy(y(x2)), class: 'graph-asymptote', 'clip-path': `url(#${id})` });
        // The label at the end towards ±∞, inside the frame.
        const xl = l.side > 0 ? x2 - (x2 - x1) * 0.02 : x1 + (x2 - x1) * 0.02;
        const yl = Math.min(view.ymax - (view.ymax - view.ymin) * 0.04, Math.max(view.ymin + (view.ymax - view.ymin) * 0.06, y(xl)));
        // On the side away from the curve (below the line when the curve is above it).
        make(layer, 'text', { x: sx(xl), y: sy(yl) + (l.below ? 13 : -6), class: 'graph-asymptote-label', 'text-anchor': l.side > 0 ? 'end' : 'start' }, l.label);
      }
      // Far values brought near the frame: the clipping does the rest, without huge coordinates.
      const far = (view.ymax - view.ymin) * 20;
      const yClamp = (y: number) => Math.max(view.ymin - far, Math.min(view.ymax + far, y));
      for (const curve of c.discrete ? [] : sampleCurves(c.rule, c.x, view.xmin, view.xmax, periodicCopies(c.breaks, c.period, view.xmin, view.xmax))) {
        if (curve.length < 2) continue;
        make(layer, 'polyline', { points: curve.map(([x, y]) => `${sx(x).toFixed(2)},${sy(yClamp(y)).toFixed(2)}`).join(' '), class: `graph-curve c${k}`, 'clip-path': `url(#${id})` });
      }
      for (const p of c.points) {
        for (const x of periodicCopies([p.x], c.period, view.xmin, view.xmax)) {
          if (!inside(x) || p.y < view.ymin || p.y > view.ymax) continue;
          if (p.inflection) {
            // An inflection point: a small diamond.
            const [cx, cy] = [sx(x), sy(p.y)];
            make(layer, 'polygon', { points: `${cx},${cy - 4.5} ${cx + 4.5},${cy} ${cx},${cy + 4.5} ${cx - 4.5},${cy}`, class: `graph-point inflection c${k}` });
          } else make(layer, 'circle', { cx: sx(x), cy: sy(p.y), r: 3.2, class: `graph-point${p.filled ? '' : ' hollow'} c${k}` });
          if (p.label && Math.abs(x - p.x) < 1e-9) label(x, p.y, p.label);
        }
      }
    };
    curves.forEach((c, k) => drawCurve(c, k));
    // Intersection points, and the legend.
    for (const p of g.intersections ?? []) {
      if (!inside(p.x) || p.y < view.ymin || p.y > view.ymax) continue;
      make(layer, 'circle', { cx: sx(p.x), cy: sy(p.y), r: 3.6, class: 'graph-point meet' });
      if (p.label) label(p.x, p.y, p.label);
    }
    if (curves.length > 1) {
      const wide = Math.max(...curves.map((c) => (c.legend ?? c.name).length));
      make(layer, 'rect', { x: L + 4, y: Tm + 3, width: 36 + 6.6 * wide, height: 15 * curves.length + 4, rx: 3, class: 'graph-legend-box' });
      curves.forEach((c, k) => {
        const y = Tm + 14 + 15 * k;
        make(layer, 'line', { x1: L + 10, y1: y - 4, x2: L + 28, y2: y - 4, class: `graph-curve c${k}` });
        make(layer, 'text', { x: L + 33, y, class: 'graph-legend' }, c.legend ?? c.name);
      });
    }
  };
  draw();
  // The pointer in the drawing's coordinates.
  const at = (e: MouseEvent) => {
    const r = svg.getBoundingClientRect();
    return { px: ((e.clientX - r.left) / r.width) * W, py: ((e.clientY - r.top) / r.height) * H };
  };
  const fmt = (v: number) => compact(v, 4);
  const showHover = (px: number) => {
    hover.replaceChildren();
    if (px < L || px > W - R) return;
    const x = ix(px);
    const seen = curves.filter((c) => !c.discrete).map((c) => ({ c, k: curves.indexOf(c), y: evalAt(c.rule, c.x, x) })).filter((u) => Number.isFinite(u.y) && u.y >= view.ymin && u.y <= view.ymax);
    if (!seen.length) return;
    make(hover, 'line', { x1: sx(x), y1: Tm, x2: sx(x), y2: H - B, class: 'graph-cursor' });
    // One line of text per curve, from the top of the highest point, on the side where it fits in the frame.
    const texts = seen.map((u, i) => (i === 0 ? `${u.c.x} = ${fmt(x)}, ` : '') + `${u.c.name}(${u.c.x}) = ${fmt(u.y)}`);
    const right = sx(x) + 8 + 6.4 * Math.max(...texts.map((t) => t.length)) < W - R;
    const top = Math.max(Tm + 12, Math.min(...seen.map((u) => sy(u.y))) - 8 - 14 * (seen.length - 1));
    seen.forEach((u, i) => {
      make(hover, 'circle', { cx: sx(x), cy: sy(u.y), r: 3.5, class: `graph-point c${u.k}` });
      make(hover, 'text', { x: sx(x) + (right ? 8 : -8), y: top + 14 * i, class: `graph-label${curves.length > 1 ? ` c${u.k}` : ''}`, 'text-anchor': right ? 'start' : 'end' }, texts[i]);
    });
  };
  let drag: { px: number; py: number; view: typeof view } | null = null;
  svg.addEventListener('mousemove', (e) => {
    const { px, py } = at(e);
    if (drag) {
      const dx = ((px - drag.px) / (W - L - R)) * (drag.view.xmax - drag.view.xmin);
      const dy = ((py - drag.py) / (H - Tm - B)) * (drag.view.ymax - drag.view.ymin);
      Object.assign(view, { xmin: drag.view.xmin - dx, xmax: drag.view.xmax - dx, ymin: drag.view.ymin + dy, ymax: drag.view.ymax + dy });
      draw();
      hover.replaceChildren();
      return;
    }
    showHover(px);
  });
  svg.addEventListener('mouseleave', () => { hover.replaceChildren(); drag = null; });
  svg.addEventListener('mousedown', (e) => {
    e.preventDefault();
    const { px, py } = at(e);
    drag = { px, py, view: { ...view } };
  });
  window.addEventListener('mouseup', () => { drag = null; });
  svg.addEventListener('wheel', (e) => {
    e.preventDefault();
    const { px, py } = at(e);
    const [cx, cy] = [ix(px), iy(py)];
    // Shift + wheel gives a horizontal delta in some browsers: either one.
    const delta = e.deltaY || e.deltaX;
    const k = Math.exp(Math.sign(delta) * 0.15); // out (k > 1) or in
    // Which directions: Shift or the x-axis (under the frame) horizontally; Ctrl, Alt or the
    // y-axis (left of the frame) vertically; otherwise both. Ctrl + wheel no longer zooms the page here.
    const onXAxis = py > H - B;
    const onYAxis = px < L;
    const horizontal = !(e.ctrlKey || e.altKey || onYAxis) || e.shiftKey || onXAxis;
    const vertical = !(e.shiftKey || onXAxis) || e.ctrlKey || e.altKey || onYAxis;
    if (horizontal) Object.assign(view, { xmin: cx - (cx - view.xmin) * k, xmax: cx + (view.xmax - cx) * k });
    if (vertical) Object.assign(view, { ymin: cy - (cy - view.ymin) * k, ymax: cy + (view.ymax - cy) * k });
    draw();
    showHover(px);
  }, { passive: false });
  const first = { ...view };
  svg.addEventListener('dblclick', () => {
    Object.assign(view, size.from ? first : { xmin: g.xmin, xmax: g.xmax, ymin: g.ymin, ymax: g.ymax });
    draw();
  });
  return svg;
}

// ------------------------------------------------------------------ copying

/**
 * A statement and its result, as copied:
 *   [4] why d = g
 *       True
 *       d = g   [Antisymmetry of ≤: …]
 */
function formatStatement(r: StatementResult): string {
  const head = `[${r.n > 0 ? r.n : ' '}] `;
  const indent = ' '.repeat(head.length);
  const body = r.error ?? r.output;
  const lines = [`${head}${r.line.trim()}`];
  if (body) lines.push(...body.split('\n').map((l) => `${indent}${l}`));
  return lines.join('\n');
}

/** The whole cell as it ran: every statement with its number and result, comments and blank lines kept. */
function formatCell(cell: Cell): string {
  if (!cell.ranSource) return cell.input.value; // never run: the source alone
  const out: string[] = [];
  let k = 0;
  for (const line of cell.ranSource.split('\n')) {
    const r = cell.results[k];
    if (r && r.line === line) {
      out.push(formatStatement(r));
      k++;
    } else {
      out.push(line); // a comment or a blank line
    }
  }
  // A kernel failure: no statement results, the message is the only output.
  if (!cell.results.length && cell.output.textContent) out.push(cell.output.textContent);
  return out.join('\n').replace(/\s+$/, '');
}

/** Copies to the clipboard, and shows ✓ on the button for a moment. */
async function copyText(text: string, button: HTMLElement): Promise<void> {
  let ok = false;
  try {
    await navigator.clipboard.writeText(text);
    ok = true;
  } catch {
    // Some browsers refuse the clipboard API on file:// pages: the older way still works.
    const area = document.createElement('textarea');
    area.value = text;
    area.style.position = 'fixed';
    area.style.opacity = '0';
    document.body.append(area);
    area.select();
    ok = document.execCommand('copy');
    area.remove();
  }
  const before = button.textContent;
  button.textContent = ok ? '✓' : '✗';
  button.title = ok ? 'Copied' : 'Copy failed';
  setTimeout(() => {
    button.textContent = before;
    button.title = button.classList.contains('copy') ? 'Copy this statement and its result' : 'Copy the cell: statements and results, with their numbers';
  }, 1000);
}

async function runAll(): Promise<void> {
  restartKernel();
  // Unlike Jupyter, keep going after a failing cell: a failed statement is
  // atomic and leaves the context untouched, so the next cells are unaffected.
  const all = [...cells];
  for (const cell of all) {
    cell.el.dataset.state = 'queued';
    cell.counter.textContent = '[⏳]:';
  }
  for (const cell of all) await enqueue(cell);
}

function restartKernel(): void {
  kernel.restart();
  for (const c of cells) {
    c.counter.textContent = '[ ]:';
    delete c.el.dataset.state;
  }
}

function clearOutputs(): void {
  for (const c of cells) {
    c.output.replaceChildren();
    c.counter.textContent = '[ ]:';
    delete c.el.dataset.state;
  }
}

// ------------------------------------------------------------------ keyboard and tools

function onKey(e: KeyboardEvent, cell: Cell): void {
  if (e.key === 'Escape') {
    e.preventDefault();
    selectCell(cell); // leave edit mode, keep the cell selected
    return;
  }
  if (e.key !== 'Enter') return;
  if (runShortcut(e, cell, 'edit')) e.preventDefault(); // plain Enter: a new line in the text
}

/**
 * Running shortcuts, the same in command and edit mode (as in Jupyter):
 *   Ctrl+Enter   run the cell, stay where you are
 *   Shift+Enter  run the cell, go to the next one, in the same mode (a new cell is created at the end)
 *   Alt+Enter    run the cell, insert a cell below and type in it
 * Returns false for a plain Enter, which the caller handles.
 */
function runShortcut(e: KeyboardEvent, cell: Cell, mode: 'command' | 'edit'): boolean {
  if (e.shiftKey) {
    enqueue(cell);
    const next = cells[cells.indexOf(cell) + 1];
    if (!next) focusCell(createCell());
    else if (mode === 'edit') focusCell(next);
    else selectCell(next);
    save();
    return true;
  }
  if (e.ctrlKey || e.metaKey) {
    enqueue(cell);
    return true; // the focus does not move
  }
  if (e.altKey) {
    enqueue(cell);
    focusCell(createCell('', cells.indexOf(cell) + 1));
    save();
    return true;
  }
  return false;
}

function onTool(act: string, cell: Cell): void {
  switch (act) {
    case 'run': enqueue(cell); break;
    case 'up': moveCell(cell, -1); break;
    case 'down': moveCell(cell, 1); break;
    case 'add': focusCell(createCell('', cells.indexOf(cell) + 1)); save(); break;
    case 'delete': removeCell(cell); break;
    case 'copy': {
      const button = cell.el.querySelector<HTMLElement>('.tools [data-act="copy"]')!;
      void copyText(formatCell(cell), button);
      break;
    }
  }
}

function insertSymbol(sym: string): void {
  const t = lastFocused ?? cells[cells.length - 1].input;
  const start = t.selectionStart;
  t.value = t.value.slice(0, start) + sym + t.value.slice(t.selectionEnd);
  t.focus();
  t.setSelectionRange(start + sym.length, start + sym.length);
  t.dispatchEvent(new Event('input'));
}

// ------------------------------------------------------------------ files

function sources(): string[] {
  return cells.map((c) => c.input.value);
}

function save(): void {
  try {
    localStorage.setItem(STORAGE_KEY, JSON.stringify(sources()));
  } catch {
    /* storage unavailable: autosave is a convenience only */
  }
}

function loadStored(): string[] | null {
  try {
    const v: unknown = JSON.parse(localStorage.getItem(STORAGE_KEY) ?? 'null');
    return Array.isArray(v) && v.length > 0 && v.every((s) => typeof s === 'string') ? v : null;
  } catch {
    return null;
  }
}

function setNotebook(srcs: string[]): void {
  cells.splice(0).forEach((c) => c.el.remove());
  (srcs.length ? srcs : ['']).forEach((s) => createCell(s));
  restartKernel();
  for (const c of cells) c.output.replaceChildren();
  save();
}

function download(): void {
  const data = JSON.stringify({ format: 'solve4me-notebook', version: 1, cells: sources() }, null, 2);
  const a = document.createElement('a');
  a.href = URL.createObjectURL(new Blob([data], { type: 'application/json' }));
  a.download = 'notebook.s4m.json';
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 1000);
}

function open(): void {
  const input = document.createElement('input');
  input.type = 'file';
  input.accept = '.json,application/json';
  input.addEventListener('change', async () => {
    const file = input.files?.[0];
    if (!file) return;
    try {
      const data = JSON.parse(await file.text());
      if (data.format !== 'solve4me-notebook' || !Array.isArray(data.cells)) throw new Error('not a Solve4Me notebook');
      setNotebook(data.cells.map(String));
    } catch (e) {
      statusEl.textContent = `Cannot open file: ${(e as Error).message}`;
    }
  });
  input.click();
}

// ------------------------------------------------------------------ wiring

/** The "New cell" button: below the selected cell, or at the end; ready to type in. */
function newCell(): void {
  const at = selected ? cells.indexOf(selected) + 1 : cells.length;
  focusCell(createCell('', at));
  save();
}

const actions: Record<string, () => void> = {
  'new-cell': newCell,
  'run-all': () => void runAll(),
  restart: restartKernel,
  clear: clearOutputs,
  new: () => setNotebook(['']),
  open,
  save: download,
  example: () => setNotebook([...EXAMPLE_NOTEBOOK]),
  help: () => document.getElementById('help')!.toggleAttribute('hidden'),
};
document.querySelector('header')!.addEventListener('click', (e) => {
  const act = (e.target as HTMLElement).dataset.act;
  if (act) actions[act]?.();
});

// Light or dark theme: set before the first paint by index.html, switched here and remembered.
const themeButton = document.getElementById('theme')!;
function showTheme(): void {
  const dark = document.documentElement.dataset.theme === 'dark';
  themeButton.textContent = dark ? '☀' : '☾';
  themeButton.title = dark ? 'Switch to the light theme' : 'Switch to the dark theme';
}
themeButton.addEventListener('mousedown', (e) => e.preventDefault()); // keep the focus where it is
themeButton.addEventListener('click', () => {
  const next = document.documentElement.dataset.theme === 'dark' ? 'light' : 'dark';
  document.documentElement.dataset.theme = next;
  try {
    localStorage.setItem('s4m-theme', next);
  } catch {
    // Storage unavailable (some file:// settings): the choice lasts for this page only.
  }
  showTheme();
});
showTheme();

const palette = document.getElementById('palette')!;
for (const s of SYMBOLS) {
  const b = document.createElement('button');
  b.textContent = s;
  b.title = `Insert ${s}${SYMBOL_NAMES[s] ? ` (${SYMBOL_NAMES[s]})` : ''}`;
  b.addEventListener('mousedown', (e) => e.preventDefault()); // keep the caret in the cell
  b.addEventListener('click', () => insertSymbol(s));
  palette.append(b);
}

window.addEventListener('keydown', (e) => {
  if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 's') {
    e.preventDefault();
    download();
  }
});

(loadStored() ?? EXAMPLE_NOTEBOOK).forEach((s) => createCell(s));
// The first cell is selected (command mode), ready for the arrows, Enter to type, Ctrl+Enter to run.
if (cells.length) selectCell(cells[0]);
