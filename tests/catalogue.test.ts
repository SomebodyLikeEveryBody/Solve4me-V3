/**
 * The catalogue (src/syntax/catalogue.json) against the grammar (src/syntax/s4m.peggy):
 *   1. every symbol, word, property and command of the catalogue parses, in each of its forms,
 *      and each alias of a symbol gives the same statement as the symbol;
 *   2. every property of relations parses to its operation (the engine reads the same list);
 *   3. every word and every symbol written in the grammar is in the catalogue: a word cannot be
 *      added to the language without it.
 */

import { readFileSync } from 'node:fs';
import { parseStatement } from '../src/syntax/parse';
import { COMMANDS, PROPERTIES, SYMBOLS, WORDS, propertyOp } from '../src/syntax/catalogue';

let passed = 0;
const failures: string[] = [];
function check(ok: boolean, what: string): void {
  if (ok) passed++;
  else failures.push(what);
}

const json = (v: unknown) => JSON.stringify(v, (_, x) => (typeof x === 'bigint' ? x.toString() : x));
function parses(line: string): unknown | null {
  try {
    return parseStatement(line);
  } catch {
    return null;
  }
}

// ------------------------------------------------------------------ 1. the catalogue parses

for (const s of SYMBOLS) {
  check(s.example.includes(s.glyph), `symbol ${s.glyph}: its example "${s.example}" does not use it`);
  const reference = parses(s.example);
  check(reference !== null, `symbol ${s.glyph}: its example "${s.example}" does not parse`);
  for (const a of s.aliases) {
    const line = s.example.split(s.glyph).join(a);
    const other = parses(line);
    check(other !== null && json(other) === json(reference), `symbol ${s.glyph}: "${line}" (${a}) does not give the same statement as "${s.example}"`);
  }
}

for (const w of WORDS) {
  if (!w.example) continue;
  check(new RegExp(`(^|[^A-Za-z])${w.word}([^A-Za-z]|$)`).test(w.example), `word ${w.word}: its example "${w.example}" does not use it`);
  check(parses(w.example) !== null, `word ${w.word}: its example "${w.example}" does not parse`);
}

for (const p of PROPERTIES) {
  const st = parses(p.example) as { prop?: { op?: string } } | null;
  check(st !== null, `property ${p.name}: its example "${p.example}" does not parse`);
  check(p.example.includes(p.name), `property ${p.name}: its example "${p.example}" does not use it`);
  // 2. A property of relations is read by its operation: the grammar must give that one.
  if (p.kinds.includes('relation')) {
    check(st?.prop?.op === propertyOp(p), `property ${p.name}: "${p.example}" gives ${st?.prop?.op}, not ${propertyOp(p)}`);
    for (const a of p.aliases ?? []) check(parses(`R is ${a}`) !== null, `property ${p.name}: its alias ${a} does not parse`);
  }
}

for (const k of COMMANDS) {
  for (const f of k.forms) {
    // A signature with optional parts ([, on I]) or "…" is not a statement: its example is.
    const plain = !/[[\]…|]/.test(f.signature.replace(/\|->/g, ''));
    const line = f.example ?? f.signature;
    check(plain || !!f.example, `command ${k.name}: "${f.signature}" has optional parts and no example`);
    check(parses(line) !== null, `command ${k.name}: "${line}" does not parse`);
    for (const a of f.args) check(f.signature.includes(a.name), `command ${k.name}: "${f.signature}" has no argument ${a.name}`);
  }
  for (const a of k.aliases ?? []) {
    const f = k.forms[0];
    const line = (f.example ?? f.signature).split(k.name).join(a);
    check(parses(line) !== null, `command ${k.name}: its alias ${a} does not parse ("${line}")`);
  }
}

// ------------------------------------------------------------------ 3. the grammar's words and symbols are in the catalogue

/** The literals of the grammar rules: "…" outside the initializer, the actions and the comments. */
function grammarLiterals(source: string): string[] {
  const text = source.replace(/^\{\{[\s\S]*?\n\}\}/m, '');
  const literals: string[] = [];
  let i = 0;
  const skipString = (quote: string) => {
    i++;
    while (i < text.length && text[i] !== quote) i += text[i] === '\\' ? 2 : 1;
    i++;
  };
  while (i < text.length) {
    const c = text[i];
    if (c === '/' && text[i + 1] === '/') {
      while (i < text.length && text[i] !== '\n') i++;
    } else if (c === '"') {
      const start = i;
      skipString('"');
      literals.push(JSON.parse(text.slice(start, i)));
    } else if (c === "'") {
      skipString("'");
    } else if (c === '[') {
      // A character class: [^"]
      i++;
      while (i < text.length && text[i] !== ']') i += text[i] === '\\' ? 2 : 1;
      i++;
    } else if (c === '{') {
      // An action: JavaScript, skipped to its closing brace.
      let depth = 0;
      do {
        const d = text[i];
        if (d === '"' || d === "'" || d === '`') {
          skipString(d);
          continue;
        }
        if (d === '/' && text[i + 1] === '/') {
          while (i < text.length && text[i] !== '\n') i++;
          continue;
        }
        if (d === '{') depth++;
        if (d === '}') depth--;
        i++;
      } while (depth > 0 && i < text.length);
    } else i++;
  }
  return literals;
}

const known = new Set<string>();
for (const s of SYMBOLS) [s.glyph, ...s.aliases].forEach((x) => known.add(x));
for (const w of WORDS) known.add(w.word);
for (const p of PROPERTIES) [p.name, ...p.name.split(/\s/), ...(p.aliases ?? [])].forEach((x) => known.add(x));
for (const k of COMMANDS) [k.name, ...(k.aliases ?? [])].forEach((x) => known.add(x));

const literals = grammarLiterals(readFileSync('src/syntax/s4m.peggy', 'utf8'));
check(literals.length > 100, `only ${literals.length} literals found in the grammar: the scan is broken`);
for (const l of new Set(literals)) {
  const word = /^[A-Za-z][A-Za-z-]+$/.test(l);
  const glyph = /[^\x00-\x7f]/.test(l);
  if (word || glyph) check(known.has(l), `the grammar has "${l}", which is not in the catalogue`);
}

// ------------------------------------------------------------------ report

for (const f of failures) console.log(`  ✗ ${f}`);
console.log(`catalogue: ${passed}/${passed + failures.length} checks passed`);
process.exit(failures.length ? 1 : 0);
