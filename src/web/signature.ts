/**
 * The signature tooltip of a cell: inside the brackets of a known command
 * (tangent(f, a)), or after a command written as a statement (variations f),
 * the forms of the command are shown above the line, the argument being typed
 * in bold, each argument with its description. After f( for a function of the
 * notebook, what the kernel says it is.
 *
 * The first part (findCall, argumentAt) works on text only, and is tested
 * without a page.
 */

import { type EditorState, StateEffect, StateField } from '@codemirror/state';
import { EditorView, keymap, showTooltip, type Tooltip } from '@codemirror/view';
import { COMMANDS, SYMBOLS, type CommandEntry, type CommandForm } from '../syntax/catalogue';
import type { Describe } from './complete';

// ------------------------------------------------------------------ finding the call

export interface Call {
  /** The name before the bracket, or the command that starts the statement. */
  name: string;
  /** Where the arguments start (after the bracket or the name), in the text. */
  start: number;
  /** The arguments typed so far, up to the cursor. */
  typed: string;
  /** Written as a statement (variations f), without brackets. */
  statement: boolean;
}

const OPEN = '([{⟦';
const CLOSE = ')]}⟧';
const STATEMENTS = ['variations', 'signs', 'asymptotes', 'graph', 'solve', 'nsolve'];

/** The innermost call around the cursor (pos, in the line), or the statement the line starts with. */
export function findCall(line: string, pos: number): Call | null {
  let depth = 0;
  for (let i = pos - 1; i >= 0; i--) {
    const c = line[i];
    if (CLOSE.includes(c)) depth++;
    else if (OPEN.includes(c)) {
      if (depth > 0) {
        depth--;
        continue;
      }
      if (c !== '(') continue; // inside {…} or […]: look further out
      const name = line.slice(0, i).match(/(?:[\p{L}\p{N}_]+|[∂√])$/u);
      if (name) return { name: name[0], start: i + 1, typed: line.slice(i + 1, pos), statement: false };
    }
  }
  const st = line.match(/^\s*([a-z]+)\s+/);
  if (st && STATEMENTS.includes(st[1]) && pos >= st[0].length) return { name: st[1], start: st[0].length, typed: line.slice(st[0].length, pos), statement: true };
  return null;
}

/** The command a name stands for: its own name, an alias (deriv), or a symbol (ƒ, 𝒫, ∂, √). */
export function commandNamed(name: string): CommandEntry | null {
  const direct = COMMANDS.find((k) => k.name === name || (k.aliases ?? []).includes(name));
  if (direct) return direct;
  const symbol = SYMBOLS.find((s) => s.glyph === name);
  if (!symbol) return null;
  const by = symbol.command ?? symbol.aliases.find((a) => COMMANDS.some((k) => k.name === a));
  return by ? COMMANDS.find((k) => k.name === by) ?? null : null;
}

// ------------------------------------------------------------------ the arguments of a form

interface Slot {
  name: string;
  about: string;
  /** Where the name is in the signature. */
  at: number;
  /** What introduces it: ',' or a word (on, for, over, within) or an arrow (→, ↦). */
  intro: string;
  /** g, … : it can be repeated. */
  repeated: boolean;
  /** Written in [ ]: it can be left out. */
  optional: boolean;
}

const ARROWS: Record<string, string> = { '->': '→', '|->': '↦' };

/** The arguments of a form, in order, with what introduces each one. */
export function slotsOf(form: CommandForm, command: string): Slot[] {
  const sig = form.signature;
  let from = sig.indexOf(command) + command.length;
  const slots: Slot[] = [];
  for (const a of form.args) {
    const re = new RegExp(`(?<![A-Za-z])${a.name}(?![A-Za-z])`, 'g');
    re.lastIndex = from;
    const m = re.exec(sig);
    if (!m) continue;
    const between = sig.slice(from, m.index).replace(/[[\]()]/g, ' ').trim();
    const word = between.match(/(on|for|over|within|→|↦|->|\|->)\s*$/);
    const intro = word ? (ARROWS[word[1]] ?? word[1]) : between.includes(',') ? ',' : '';
    const after = sig.slice(m.index + a.name.length);
    const before = sig.slice(0, m.index);
    const optional = (before.match(/\[/g) ?? []).length > (before.match(/\]/g) ?? []).length;
    slots.push({ name: a.name, about: a.about, at: m.index, intro, repeated: /^\s*,\s*…/.test(after), optional });
    from = m.index + a.name.length;
  }
  return slots;
}

/** The introducers written at the top level of the arguments typed so far, in order. */
function introducers(typed: string): string[] {
  const found: string[] = [];
  let depth = 0;
  for (let i = 0; i < typed.length; i++) {
    const c = typed[i];
    if (OPEN.includes(c)) depth++;
    else if (CLOSE.includes(c)) depth--;
    if (depth !== 0) continue;
    const rest = typed.slice(i);
    const m = rest.match(/^(,|→|↦|\|->|->|(?:on|for|over|within)(?![A-Za-z]))/);
    if (m && (m[1] === ',' || /^[^A-Za-z]/.test(m[1]) || !/[A-Za-z]/.test(typed[i - 1] ?? ' '))) {
      found.push(ARROWS[m[1]] ?? m[1]);
      i += m[1].length - 1;
    }
  }
  return found;
}

/** Which argument of the form the cursor is in; -1 if the form does not fit what is typed. */
export function argumentAt(slots: Slot[], typed: string): number {
  if (slots.length === 0) return -1;
  let current = 0;
  for (const intro of introducers(typed)) {
    // ", on I": the comma, then the word of the same argument.
    if (intro !== ',' && slots[current].intro === intro) continue;
    let next = slots.findIndex((s, i) => i > current && s.intro === intro);
    if (next < 0 && intro === ',') {
      if (slots[current].repeated) continue; // f, g, h: still the repeated argument
      // The comma before an optional argument opened by a word: variations(f, on I).
      next = slots.findIndex((s, i) => i > current && !['→', '↦', ''].includes(s.intro));
    }
    // Only arguments that can be left out may be skipped.
    if (next < 0 || slots.slice(current + 1, next).some((s) => !s.optional)) return -1;
    current = next;
  }
  return current;
}

// ------------------------------------------------------------------ the tooltip

/** Functions of the notebook, as the kernel described them: name → detail. */
const notebookFunctions = new Map<string, string>();
const refresh = StateEffect.define<null>();
const hide = StateEffect.define<number | null>();

/** The call whose tooltip was hidden with Escape (its start), until the cursor leaves it. */
const hidden = StateField.define<number | null>({
  create: () => null,
  update(value, tr) {
    for (const e of tr.effects) if (e.is(hide)) return e.value;
    if (value === null) return null;
    const call = callAt(tr.state);
    return call && call.start === value ? value : null;
  },
});

function callAt(state: EditorState): (Call & { lineFrom: number }) | null {
  const { head, empty } = state.selection.main;
  if (!empty) return null;
  const line = state.doc.lineAt(head);
  const call = findCall(line.text, head - line.from);
  return call ? { ...call, lineFrom: line.from } : null;
}

const escape = (s: string) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

function render(call: Call): HTMLElement | null {
  const box = document.createElement('div');
  box.className = 'cm-s4m-signature';
  const command = commandNamed(call.name);
  if (!command) {
    const detail = notebookFunctions.get(call.name);
    if (!detail) return null;
    box.innerHTML = `<div class="sig-form"><b>${escape(call.name)}</b> : ${escape(detail.replace(/^function: /, ''))}</div>`;
    return box;
  }
  const forms = command.forms.filter((f) => f.signature.startsWith(`${command.name}${call.statement ? ' ' : '('}`));
  if (!forms.length) return null;
  const fitted = forms.map((f) => {
    const slots = slotsOf(f, command.name);
    return { f, slots, current: argumentAt(slots, call.typed) };
  });
  const best = fitted.find((x) => x.current >= 0) ?? fitted[0];
  for (const x of fitted) {
    const line = document.createElement('div');
    line.className = `sig-form${x.current < 0 ? ' sig-unfit' : ''}`;
    let html = '';
    let i = 0;
    x.slots.forEach((s, k) => {
      html += escape(x.f.signature.slice(i, s.at));
      html += k === x.current ? `<b class="sig-current">${escape(s.name)}</b>` : `<span class="sig-arg">${escape(s.name)}</span>`;
      i = s.at + s.name.length;
    });
    line.innerHTML = html + escape(x.f.signature.slice(i));
    box.append(line);
  }
  // Each argument of the form that fits, with its description; the current one in bold.
  const args = document.createElement('div');
  args.className = 'sig-args';
  best.slots.forEach((s, k) => {
    const row = document.createElement('div');
    row.className = k === best.current ? 'sig-about sig-current' : 'sig-about';
    row.innerHTML = `<span class="sig-name">${escape(s.name)}</span> ${escape(s.about)}`;
    args.append(row);
  });
  box.append(args);
  return box;
}

export function signatureHelp(describe: Describe) {
  let asked = '';
  const field = StateField.define<readonly Tooltip[]>({
    create: () => [],
    update(_value, tr) {
      const call = callAt(tr.state);
      if (!call || tr.state.field(hidden) === call.start) return [];
      if (!commandNamed(call.name) && !notebookFunctions.has(call.name)) {
        // A name the catalogue does not know: perhaps a function of the notebook (asked once per name).
        if (asked !== call.name) {
          asked = call.name;
          void describe().then((d) => {
            for (const o of d?.objects ?? []) if (o.kind === 'function') notebookFunctions.set(o.name, o.detail);
            for (const view of views) view.dispatch({ effects: refresh.of(null) });
          });
        }
        return [];
      }
      const dom = render(call);
      if (!dom) return [];
      return [{ pos: call.lineFrom + call.start, above: true, arrow: false, create: () => ({ dom }) }];
    },
    provide: (f) => showTooltip.computeN([f], (state) => state.field(f)),
  });
  const views = new Set<EditorView>();
  return [
    hidden,
    field,
    EditorView.updateListener.of((u) => {
      views.add(u.view);
      if (u.docChanged) asked = '';
    }),
    keymap.of([
      {
        key: 'Ctrl-Shift-Space',
        run: (view) => {
          view.dispatch({ effects: hide.of(null) });
          return true;
        },
      },
    ]),
  ];
}

/** Whether the tooltip shows (Escape hides it before leaving the cell). */
export function signatureShown(view: EditorView): boolean {
  return !!view.dom.querySelector('.cm-s4m-signature');
}

/** Escape: hides the tooltip of the current call. */
export function hideSignature(view: EditorView): void {
  const call = callAt(view.state);
  view.dispatch({ effects: hide.of(call ? call.start : null) });
}
