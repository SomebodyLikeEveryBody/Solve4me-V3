/**
 * The input of a notebook cell: a CodeMirror 6 editor, with the S4M
 * highlighting and the lines that do not parse underlined.
 */

import { EditorState, type Extension, RangeSetBuilder, StateEffect, StateField } from '@codemirror/state';
import { completionStatus } from '@codemirror/autocomplete';
import { hideSignature, signatureShown } from './signature';
import { Decoration, type DecorationSet, EditorView, keymap, placeholder, tooltips, ViewPlugin, type ViewUpdate } from '@codemirror/view';
import { defaultKeymap, history, historyKeymap, insertNewline, redo } from '@codemirror/commands';
import { HighlightStyle, StreamLanguage, syntaxHighlighting, bracketMatching } from '@codemirror/language';
import { tags } from '@lezer/highlight';
import { syntaxError } from '../syntax/parse';
import { COMMANDS, PROPERTIES, SYMBOLS, WORDS } from '../syntax/catalogue';

// ------------------------------------------------------------------ highlighting

// The words of the statements, the connectives and the properties; the constants and the sets
// written in ASCII (RR, pi): all from the catalogue.
const isWord = (w: string) => /^[A-Za-z][A-Za-z0-9]*$/.test(w);
const CONSTANT_CATEGORIES = new Set(['number sets', 'constants', 'cardinals']);
const KEYWORDS = new Set([
  ...WORDS.map((w) => w.word),
  ...PROPERTIES.flatMap((p) => [...p.name.split(/[\s-]/), ...(p.aliases ?? [])]),
  ...SYMBOLS.filter((s) => !CONSTANT_CATEGORIES.has(s.category)).flatMap((s) => s.aliases.filter(isWord)),
  // Commands that are statements too (solve P, variations f): a keyword when written without brackets.
  ...COMMANDS.filter((k) => k.forms.some((f) => f.signature.startsWith(`${k.name} `))).map((k) => k.name),
]);
const CONSTANTS = new Set(SYMBOLS.filter((s) => CONSTANT_CATEGORIES.has(s.category)).flatMap((s) => s.aliases.filter(isWord)));
const SETS = /^[ℝℤℕℚℂ∅𝒫𝓕𝔠ℵ]/u;
const CONSTANT_GLYPHS = /^[πⅇⅈ∞]/u;
const OPERATORS = /^[∈∉⊆⊊⊂⊄∀∃∧∨¬⇒⇔≤≥≠<>=→↦∘×∩∪∖∣+\-*/^·|∂ƒ⁺⁻]/u;

const s4m = StreamLanguage.define<null>({
  name: 's4m',
  startState: () => null,
  token(stream) {
    if (stream.eatSpace()) return null;
    if (stream.match('#')) {
      stream.skipToEnd();
      return 'comment';
    }
    if (stream.match(/^\d+(\.\d+)?/)) return 'number';
    const word = stream.match(/^[A-Za-z_][A-Za-z0-9_']*/) as RegExpMatchArray | null;
    if (word) {
      if (KEYWORDS.has(word[0])) return 'keyword';
      if (CONSTANTS.has(word[0])) return 'atom';
      if (stream.peek() === '(') return 'variableName.function';
      return 'variableName';
    }
    if (stream.match(SETS) || stream.match(CONSTANT_GLYPHS)) return 'atom';
    if (stream.match(OPERATORS)) return 'operator';
    if (stream.match(/^[()[\]{}⟦⟧]/u)) return 'bracket';
    stream.next();
    return null;
  },
  languageData: { commentTokens: { line: '#' } },
});

const highlight = HighlightStyle.define([
  { tag: tags.keyword, color: 'var(--accent)' },
  { tag: tags.number, color: 'var(--independent)' },
  { tag: tags.atom, color: 'var(--true)' },
  { tag: tags.comment, color: 'var(--muted)', fontStyle: 'italic' },
  { tag: tags.operator, color: 'var(--ink)' },
  { tag: tags.function(tags.variableName), color: 'var(--ink)', fontWeight: '600' },
]);

// ------------------------------------------------------------------ lines that do not parse

const setErrors = StateEffect.define<DecorationSet>();
const errors = StateField.define<DecorationSet>({
  create: () => Decoration.none,
  update(value, tr) {
    for (const e of tr.effects) if (e.is(setErrors)) return e.value;
    return value.map(tr.changes);
  },
  provide: (f) => EditorView.decorations.from(f),
});

/** Each line parsed after a pause in the typing; the part that does not parse, underlined. */
const checker = ViewPlugin.fromClass(
  class {
    private timer: ReturnType<typeof setTimeout> | undefined;
    constructor(private view: EditorView) {
      this.schedule(0);
    }
    update(u: ViewUpdate) {
      if (u.docChanged) this.schedule(600);
      else if (u.focusChanged || u.selectionSet) this.schedule(0);
    }
    schedule(ms: number) {
      clearTimeout(this.timer);
      this.timer = setTimeout(() => this.check(), ms);
    }
    check() {
      const { state } = this.view;
      const cursorLine = this.view.hasFocus ? state.doc.lineAt(state.selection.main.head).number : -1;
      const builder = new RangeSetBuilder<Decoration>();
      for (let n = 1; n <= state.doc.lines; n++) {
        const line = state.doc.line(n);
        if (!line.text.trim()) continue;
        const e = syntaxError(line.text);
        // A line being typed is incomplete until it is finished: not underlined.
        if (!e || (e.incomplete && n === cursorLine)) continue;
        // Incomplete: the last character written is underlined (there is nothing after it).
        const end = line.from + line.text.trimEnd().length;
        const from = e.incomplete ? end - 1 : Math.min(line.from + e.from, end - 1);
        builder.add(Math.max(from, line.from), e.incomplete ? end : line.to, Decoration.mark({ class: 'cm-s4m-error', attributes: { title: e.message } }));
      }
      this.view.dispatch({ effects: setErrors.of(builder.finish()) });
    }
    destroy() {
      clearTimeout(this.timer);
    }
  },
);

// ------------------------------------------------------------------ the editor

/**
 * The tooltips (completion, its descriptions, the signatures) in the colors of the page, light or
 * dark, with rounded corners: as an editor theme, which takes precedence over CodeMirror's own.
 */
const tooltipTheme = EditorView.theme({
  '.cm-tooltip': {
    backgroundColor: 'var(--surface)',
    color: 'var(--ink)',
    border: '1px solid var(--line)',
    borderRadius: '8px',
    boxShadow: '0 4px 14px rgba(0, 0, 0, 0.18)',
    overflow: 'hidden',
  },
  '.cm-tooltip-autocomplete > ul > li[aria-selected]': { backgroundColor: 'var(--accent)', color: 'var(--surface)' },
});

export interface EditorHooks {
  /** The text changed. */
  change(): void;
  /** The editor got the focus. */
  focus(): void;
  /** A key, before the editor: the handler calls preventDefault on what it takes. */
  key(e: KeyboardEvent): void;
}

export class CellEditor {
  readonly view: EditorView;

  constructor(parent: HTMLElement, doc: string, hooks: EditorHooks, more: Extension[] = []) {
    this.view = new EditorView({
      parent,
      state: EditorState.create({
        doc,
        extensions: [
          EditorView.domEventHandlers({
            keydown: (e, view) => {
              // The list of completions open: its keys are its own (Shift+Enter still runs the cell).
              const plain = !e.shiftKey && !e.ctrlKey && !e.altKey && !e.metaKey;
              if (completionStatus(view.state) === 'active' && plain && ['Escape', 'Enter', 'Tab', 'ArrowUp', 'ArrowDown', 'PageUp', 'PageDown'].includes(e.key)) return false;
              // The signature tooltip shown: Escape hides it first (a second Escape leaves the cell).
              if (plain && e.key === 'Escape' && signatureShown(view)) {
                hideSignature(view);
                return true;
              }
              hooks.key(e);
              return e.defaultPrevented;
            },
            focus: () => hooks.focus(),
          }),
          ...more,
          // Tooltips (completion, signature) stay below the sticky header of the page: above the line when
          // there is room under the header, below it otherwise.
          tooltips({
            tooltipSpace: () => ({ top: document.querySelector('header')?.getBoundingClientRect().bottom ?? 0, left: 0, bottom: innerHeight, right: innerWidth }),
          }),
          tooltipTheme,
          history(),
          // Enter: a new line, without indentation (statements are one per line).
          // Redo: Ctrl+Y, and Ctrl+Shift+Z on every system (CodeMirror binds it on Linux and macOS only).
          keymap.of([{ key: 'Enter', run: insertNewline }, { key: 'Mod-Shift-z', run: redo, preventDefault: true }, ...historyKeymap, ...defaultKeymap]),
          s4m,
          syntaxHighlighting(highlight),
          bracketMatching(),
          errors,
          checker,
          placeholder('S4M statements, one per line — Shift+Enter to run'),
          EditorView.lineWrapping,
          EditorView.contentAttributes.of({ spellcheck: 'false', autocorrect: 'off', autocapitalize: 'off' }),
          EditorView.updateListener.of((u) => {
            if (u.docChanged) hooks.change();
          }),
        ],
      }),
    });
  }

  get value(): string {
    return this.view.state.doc.toString();
  }

  set value(text: string) {
    this.view.dispatch({ changes: { from: 0, to: this.view.state.doc.length, insert: text } });
  }

  get dom(): HTMLElement {
    return this.view.dom;
  }

  /** The focus, the cursor at the end of the text. */
  focusEnd(): void {
    this.view.focus();
    const end = this.view.state.doc.length;
    this.view.dispatch({ selection: { anchor: end }, scrollIntoView: true });
  }

  /** Text typed at the cursor (in place of the selection), the focus back in the editor. */
  insert(text: string): void {
    const { from, to } = this.view.state.selection.main;
    this.view.dispatch({ changes: { from, to, insert: text }, selection: { anchor: from + text.length }, userEvent: 'input' });
    this.view.focus();
  }
}
