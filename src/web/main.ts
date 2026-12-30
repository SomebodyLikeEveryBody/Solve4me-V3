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

const STORAGE_KEY = 's4m.notebook';
const TIMEOUT_MS = Number(new URLSearchParams(location.search).get('timeout')) || 15000;
/** Tooltips of the symbols that are not obvious. */
const SYMBOL_NAMES: Record<string, string> = { 'ⅇ': "Euler's number", 'ⅈ': 'imaginary unit', '𝒫': 'power set', '𝓕_A': 'set of maps', 'ƒ': 'function defined by a rule: ƒ(x ↦ …)', '↦': 'maps to', '∂': 'derivative: ∂f, ∂(x^2), ∂_x(x·y)', '⁺': 'from the right: lim(g, x → 0⁺)', '⁻': 'from the left: lim(g, x → 0⁻)' };
const SYMBOLS = ['∈', '∉', '⊆', '⊊', '∀', '∧', '∨', '¬', '⇒', '≤', '≥', '≠', '→', 'ℕ', 'ℤ', 'ℚ', 'ℝ', 'ℂ', 'π', 'ⅇ', 'ⅈ', '∞', '𝒫', '𝓕_A', 'ƒ', '↦', '∂', '⁺', '⁻'];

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
function appendBlock(cell: Cell, n: number, text: string, kind: string, copy: () => string = () => text): void {
  const row = document.createElement('div');
  row.className = 'result-row';
  const no = document.createElement('span');
  no.className = 'statement-no';
  no.textContent = n > 0 ? String(n) : '';
  if (n > 0) no.title = `statement ${n}`;
  const pre = document.createElement('pre');
  pre.className = `result ${kind}`;
  pre.textContent = text;
  const button = document.createElement('button');
  button.className = 'copy';
  button.textContent = '⧉';
  button.title = 'Copy this statement and its result';
  button.addEventListener('click', () => void copyText(copy(), button));
  row.append(no, pre, button);
  cell.output.append(row);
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
