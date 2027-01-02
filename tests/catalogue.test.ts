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
import { newEngine } from '../src/core/setup';
import { argumentAt, commandNamed, findCall, slotsOf } from '../src/web/signature';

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

// ------------------------------------------------------------------ 4. the signature tooltip: which call, which argument

for (const s of SYMBOLS) if (s.command) check(COMMANDS.some((k) => k.name === s.command), `symbol ${s.glyph}: no command ${s.command}`);

/** The call at the ‸ of a line, and the argument of each of its forms: "tangent: 1" or "lim: 1, -1". */
function at(marked: string): string {
  const pos = marked.indexOf('‸');
  const line = marked.slice(0, pos) + marked.slice(pos + 1);
  const call = findCall(line, pos);
  if (!call) return 'none';
  const k = commandNamed(call.name);
  if (!k) return `${call.name}: ?`;
  const forms = k.forms.filter((f) => f.signature.startsWith(`${k.name}${call.statement ? ' ' : '('}`));
  return `${k.name}: ${forms.map((f) => argumentAt(slotsOf(f, k.name), call.typed)).join(', ')}`;
}
const cases: [string, string][] = [
  ['tangent(‸', 'tangent: 0'],
  ['tangent(f, ‸', 'tangent: 1'],
  ['tangent(fn(x |-> ‸sin(x)), 0)', 'fn: 1, -1, 1, -1, -1'],
  ['tangent(fn(x |-> sin(‸x)), 0)', 'sin: 0'],
  ['tangent(fn(x |-> sin(x)), ‸0)', 'tangent: 1'],
  ['tangent(f, a)‸', 'none'],
  ['lim(g, x → ‸', 'lim: 2, -1'],
  ['lim(g, ‸', 'lim: 1, 1'],
  ['lim(f, +∞‸', 'lim: 1, 1'],
  ['variations(f, on ‸', 'variations: 1'],
  ['variations f on ‸', 'variations: 1'],
  ['variations ‸', 'variations: 0'],
  ['graph(f, g, h‸', 'graph: 1'],
  ['graph f, g on ‸', 'graph: 2'],
  ['solve x^2 = 2 for ‸', 'solve: 1'],
  ['nsolve(x^5 - x - 1 = 0, ‸', 'nsolve: 2'],
  ['derivative(x^3, x, ‸', 'derivative: 2'],
  ['round(π, ‸', 'round: 1'],
  ['Rel(ℝ → ℝ, {(1, ‸4)})', 'Rel: 2, -1, -1'],
  ['Rel(ℝ → ℝ, ‸', 'Rel: 2, -1, -1'],
  ['Rel(ℝ, {(1, 4), (2, 3)}‸)', 'Rel: -1, 1, -1'],
  ['fn(RR -> RR, x |-> ‸', 'fn: -1, 3, -1, -1, -1'],
  ['fn(x |-> 1/x within RR -> ‸', 'fn: -1, -1, 3, -1, -1'],
  ['fn(RR -> RR, ‸', 'fn: -1, 2, -1, 2, -1'],
  ['ƒ(‸', 'fn: 0, 0, 0, 0, 0'],
  ['𝒫(‸', 'Pow: 0'],
  ['∂(‸', 'derivative: 0'],
  ['gcd(12, 18, ‸', 'gcd: 1'],
  ['f(‸', 'f: ?'],
  ['x + 1‸', 'none'],
  ['card({x ∈ ℝ | x > 0}‸)', 'card: 0'],
];
for (const [marked, expected] of cases) {
  const got = at(marked);
  check(got === expected, `signature at "${marked}": ${got}, not ${expected}`);
}

// ------------------------------------------------------------------ 5. what the kernel tells the completion

async function describeChecks(): Promise<void> {
  const engine = newEngine();
  for (const line of ['Let f := fn(x |-> x^2)', 'Let S := {1, 2}', 'Let R := Rel(RR, {(1, 4)})', 'Let n ∈ ZZ', 'Let A ⊆ ℝ']) await engine.run(line);
  const d = await engine.describe();
  const kinds = Object.fromEntries(d.objects.map((o) => [o.name, o.kind]));
  check(kinds.f === 'function' && kinds.S === 'set' && kinds.R === 'relation' && kinds.n === 'number' && kinds.A === 'set', `describe: the kinds of the objects are ${JSON.stringify(kinds)}`);
  const expect: [string, string | null][] = [['f', 'function'], ['Rel(RR, {(1, 4)})', 'relation'], ['fn(x |-> x^3)', 'function'], ['S ∪ {3}', 'set'], ['2n + 1', 'number'], ['zz', null], ['(1 +', null]];
  for (const [expr, kind] of expect) check((await engine.describe(expr)).kind === kind, `describe("${expr}"): ${(await engine.describe(expr)).kind}, not ${kind}`);
  check(engine.executed === 5, 'describe runs nothing');
}

// ------------------------------------------------------------------ report

void describeChecks().then(() => {
  for (const f of failures) console.log(`  ✗ ${f}`);
  console.log(`catalogue: ${passed}/${passed + failures.length} checks passed`);
  process.exit(failures.length ? 1 : 0);
});
