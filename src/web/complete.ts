/**
 * Completion in a cell, asked for with Ctrl+Space (or Ctrl+.): symbols, words,
 * commands and properties from the catalogue, and the objects of the notebook.
 *
 * The word before the cursor is the search; with nothing before the cursor,
 * everything is listed by category. After "is", only the properties of the
 * kind of object written before it (asked of the kernel); after a property of
 * a function, on / at / above / below; after "over", ℚ ℝ ℂ; after "Let x ∈",
 * the sets.
 */

import { autocompletion, closeCompletion, acceptCompletion, moveCompletionSelection, startCompletion, type Completion, type CompletionContext, type CompletionResult } from '@codemirror/autocomplete';
import { keymap } from '@codemirror/view';
import { Prec } from '@codemirror/state';
import { COMMANDS, PROPERTIES, SYMBOLS, WORDS, type ObjectKind, type PropertyEntry } from '../syntax/catalogue';
import type { Described } from './protocol';

/** Asks the kernel what it knows (null if it does not answer in time). */
export type Describe = (expr?: string) => Promise<Described | null>;

// ------------------------------------------------------------------ entries

interface Entry {
  /** What the list shows, and what is inserted unless `insert` says otherwise. */
  label: string;
  insert: string;
  /** Searched, in this order of importance: aliases (what is typed), names, description. */
  aliases: string[];
  names: string[];
  description: string;
  detail: string;
  section: string;
  type: string;
}

const ascii = (a: string) => /^[\x20-\x7e]+$/.test(a);

const SYMBOL_ENTRIES: Entry[] = SYMBOLS.map((s) => ({
  label: s.glyph,
  insert: s.glyph,
  aliases: s.aliases,
  names: s.name.split(/[\s:,]+/),
  description: s.name,
  detail: s.aliases.filter(ascii).join(', '),
  section: s.category,
  type: 'constant',
}));

const WORD_ENTRIES: Entry[] = WORDS.filter((w) => !['Why'].includes(w.word)).map((w) => ({
  label: w.word,
  insert: w.word,
  aliases: [w.word],
  names: [],
  description: w.description,
  detail: '',
  section: 'keywords',
  type: 'keyword',
}));

const COMMAND_ENTRIES: Entry[] = COMMANDS.flatMap((k) =>
  [k.name, ...(k.aliases ?? [])].map((name) => ({
    label: name,
    // The forms without brackets (variations f) are inserted with them: variations(.
    insert: `${name}(`,
    aliases: [name],
    names: [],
    description: k.description,
    detail: k.forms[0].signature,
    section: k.category,
    type: 'function',
  })),
);

const propertyEntry = (p: PropertyEntry): Entry => ({
  label: p.name,
  insert: p.name,
  aliases: [p.name, ...p.name.split(/\s/), ...(p.aliases ?? [])],
  names: [],
  description: p.description,
  detail: p.signature,
  section: `properties of ${p.kinds.map((k) => (k === 'function' ? 'functions' : k === 'set' ? 'sets' : k === 'relation' ? 'relations' : 'numbers')).join(' and ')}`,
  type: 'property',
});

const word = (label: string, description: string, section = 'keywords'): Entry => ({ label, insert: label, aliases: [label], names: [], description, detail: '', section, type: 'keyword' });
const symbolEntry = (glyph: string) => SYMBOL_ENTRIES.find((e) => e.label === glyph)!;

// The sections of the whole list, in the order of the catalogue.
const SECTION_ORDER = ['this notebook', 'keywords', ...new Set([...SYMBOLS.map((s) => s.category), ...COMMANDS.map((k) => k.category)])];
const sections = new Map<string, { name: string; rank: number }>();
function sectionOf(name: string): { name: string; rank: number } {
  if (!sections.has(name)) sections.set(name, { name, rank: SECTION_ORDER.includes(name) ? SECTION_ORDER.indexOf(name) : SECTION_ORDER.length });
  return sections.get(name)!;
}

// ------------------------------------------------------------------ search

/** Entries used lately come first: remembered in the browser when it allows it. */
const RECENT_KEY = 's4m-completion-recent';
let recent: string[] = [];
try {
  recent = JSON.parse(localStorage.getItem(RECENT_KEY) ?? '[]');
} catch {
  recent = [];
}
function remember(label: string): void {
  recent = [label, ...recent.filter((r) => r !== label)].slice(0, 30);
  try {
    localStorage.setItem(RECENT_KEY, JSON.stringify(recent));
  } catch {
    /* no storage: the order is kept for this page only */
  }
}

/** How well an entry matches what was typed; 0 for no match. */
function score(e: Entry, typed: string): number {
  if (!typed) return 1;
  const t = typed.toLowerCase();
  let best = 0;
  for (const a of e.aliases) {
    const x = a.toLowerCase();
    if (x === t) best = Math.max(best, 120);
    else if (x.startsWith(t)) best = Math.max(best, 100 - Math.min(x.length - t.length, 20));
  }
  if (e.label.toLowerCase().startsWith(t)) best = Math.max(best, 90);
  for (const n of e.names) if (n.toLowerCase().startsWith(t)) best = Math.max(best, 60);
  if (!best && t.length >= 3 && e.description.toLowerCase().includes(t)) best = 30;
  return best;
}

function options(entries: Entry[], typed: string): Completion[] {
  const scored = entries.map((e, i) => ({ e, i, s: score(e, typed) })).filter((x) => x.s > 0);
  const lately = (e: Entry) => {
    const r = recent.indexOf(e.label);
    return r < 0 ? 0 : 15 - Math.min(r, 14);
  };
  return scored
    .sort((a, b) => b.s + lately(b.e) - (a.s + lately(a.e)) || a.i - b.i)
    .map(({ e, s }, rank) => ({
      label: e.label,
      detail: e.detail,
      info: e.description,
      type: e.type,
      // The whole list by category when nothing is typed; ranked by the match otherwise.
      section: typed ? undefined : sectionOf(e.section),
      boost: typed ? Math.max(-99, 99 - rank) : undefined,
      apply: (view, _c, from, to) => {
        remember(e.label);
        view.dispatch({ changes: { from, to, insert: e.insert }, selection: { anchor: from + e.insert.length }, userEvent: 'input.complete' });
      },
    }));
}

// ------------------------------------------------------------------ context

const FUNCTION_GROUPS: Record<string, string[]> = { monotone: ['on'], sign: ['on'], convexity: ['on'], regularity: ['on', 'at'], bounded: ['above', 'below', 'on'] };

/** The expression written before "is": after why, Assume…, and after the last ∧, ∨, ⇒, ( or , at the top level. */
function subjectOf(text: string): string {
  let t = text.replace(/^\s*(why|Why|Assume|Let\s+\w+\s*:=)\s+/, '');
  let depth = 0;
  let start = 0;
  for (let i = 0; i < t.length; i++) {
    const c = t[i];
    if ('([{⟦'.includes(c)) depth++;
    else if (')]}⟧'.includes(c)) depth--;
    if (depth === 0 && ('∧∨⇒'.includes(c) || /^(and|or|=>)\b/.test(t.slice(i)) && /\s/.test(t[i - 1] ?? ' '))) start = i + (t.slice(i).match(/^(and|or|=>|.)/)![0].length);
    if (depth < 0) {
      depth = 0;
      start = i + 1;
    }
  }
  t = t.slice(start);
  return t.trim();
}

export function completion(describe: Describe) {
  async function source(context: CompletionContext): Promise<CompletionResult | null> {
    const line = context.state.doc.lineAt(context.pos);
    const typedMatch = context.matchBefore(/[A-Za-z_][A-Za-z0-9_]*$|[-<>=!|[\]\\*]+$/);
    const from = typedMatch ? typedMatch.from : context.pos;
    const typed = typedMatch ? typedMatch.text : '';
    const before = line.text.slice(0, from - line.from);
    const result = (entries: Entry[]): CompletionResult => ({ from, options: options(entries, typed), filter: false });

    // After "is" (and "is strictly"): the properties of the object before it.
    const is = before.match(/^(.*?)\s+is\s+(strictly\s+)?$/);
    if (is) {
      const d = await describe(subjectOf(is[1]));
      const kind = d?.kind ?? null;
      const strictly = !!is[2];
      let props = PROPERTIES.filter((p) => !kind || p.kinds.includes(kind as ObjectKind));
      if (strictly) props = props.filter((p) => p.group === 'monotone');
      const entries = props.map(propertyEntry);
      if (!strictly && (!kind || kind === 'function')) entries.push(word('strictly', 'f is strictly increasing on I'));
      return result(entries);
    }

    // After a property of a function: on, at, above, below.
    const after = before.match(/\bis\s+(?:strictly\s+)?([a-z]+)\s+$/);
    const property = after && PROPERTIES.find((p) => p.name === after[1] && FUNCTION_GROUPS[p.group]);
    if (property) {
      const words: Record<string, string> = { on: 'on an interval: f is … on I', at: 'at a point: f is … at a', above: 'f is bounded above', below: 'f is bounded below' };
      return result(FUNCTION_GROUPS[property.group].map((w) => word(w, words[w])));
    }

    // factor(P) over ℚ, ℝ or ℂ.
    if (/\bover\s+$/.test(before)) return result(['ℚ', 'ℝ', 'ℂ'].map(symbolEntry));

    // Let x ∈ …: the sets.
    if (/^\s*Let\s+[^:=]*(∈|\bin)\s*$/.test(before)) {
      const d = await describe();
      const sets = SYMBOL_ENTRIES.filter((e) => e.section === 'number sets' || ['∅', '𝒫', '⟦', '𝓕', '𝓕_A'].includes(e.label));
      const objects = (d?.objects ?? []).filter((o) => o.kind === 'set').map((o) => objectEntry(o.name, o.detail));
      return result([...sets, ...objects]);
    }

    // Anything else: symbols, words, commands, and the objects of the notebook.
    const d = await describe();
    const objects = (d?.objects ?? []).map((o) => objectEntry(o.name, o.detail));
    return result([...objects, ...SYMBOL_ENTRIES, ...WORD_ENTRIES, ...COMMAND_ENTRIES]);
  }

  return [
    autocompletion({ override: [source], activateOnTyping: false, defaultKeymap: false, icons: false, maxRenderedOptions: 200 }),
    Prec.highest(
      keymap.of([
        { key: 'Ctrl-Space', run: startCompletion },
        { key: 'Ctrl-.', run: startCompletion },
        { key: 'ArrowDown', run: moveCompletionSelection(true) },
        { key: 'ArrowUp', run: moveCompletionSelection(false) },
        { key: 'PageDown', run: moveCompletionSelection(true, 'page') },
        { key: 'PageUp', run: moveCompletionSelection(false, 'page') },
        { key: 'Enter', run: acceptCompletion },
        { key: 'Tab', run: acceptCompletion },
        { key: 'Escape', run: closeCompletion },
      ]),
    ),
  ];
}

function objectEntry(name: string, detail: string): Entry {
  return { label: name, insert: name, aliases: [name], names: [], description: detail, detail, section: 'this notebook', type: 'variable' };
}
