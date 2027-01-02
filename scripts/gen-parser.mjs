// Generates src/syntax/parser.generated.js from s4m.peggy, its %%…%% marks
// filled from the catalogue (src/syntax/catalogue.json), the single source of
// the vocabulary:
//   %%reserved%%          the reserved words, as the items of a JS array
//   %%sym ∈%%             ("∈" / "in" !IdentChar): the symbol and its aliases
//   %%props monotone%%    ("increasing" / …): the properties of a group
//   %%commands builtin%%  ("sqrt" / …): the names of the commands of a group
//   %%aliases builtin%%   ("asin" / …): their other names
import { readFileSync, writeFileSync } from 'node:fs';
import peggy from 'peggy';

const catalogue = JSON.parse(readFileSync('src/syntax/catalogue.json', 'utf8'));
const isWord = (s) => /^[A-Za-z][A-Za-z0-9]*$/.test(s);
const literal = (s) => JSON.stringify(s);
const choice = (items) => `(${items.join(' / ')})`;

export function reservedWords(c = catalogue) {
  const words = new Set();
  for (const w of c.words) if (w.reserved) words.add(w.word);
  for (const s of c.symbols) if (s.reserved) for (const a of s.aliases) if (isWord(a)) words.add(a);
  for (const k of c.commands) if (k.reserved) for (const n of [k.name, ...(k.aliases ?? [])]) words.add(n);
  for (const p of c.properties) if (p.reserved) words.add(p.name);
  return [...words];
}

function fill(grammar) {
  return grammar.replace(/%%(\w+)(?: ([^%]+))?%%/g, (mark, kind, arg) => {
    if (kind === 'reserved') return reservedWords().map((w) => `'${w}'`).join(', ');
    if (kind === 'sym') {
      const s = catalogue.symbols.find((x) => x.glyph === arg);
      if (!s) throw new Error(`${mark}: no symbol ${arg} in the catalogue`);
      // Longest aliases first: "subseteq" before "subset".
      const aliases = [...s.aliases].sort((a, b) => b.length - a.length);
      const alt = (a) => literal(a) + (s.guards?.[a] ? ` ${s.guards[a]}` : isWord(a) ? ' !IdentChar' : '');
      return choice([literal(s.glyph), ...aliases.map(alt)]);
    }
    if (kind === 'props') {
      const names = catalogue.properties.filter((p) => p.group === arg).map((p) => literal(p.name));
      if (!names.length) throw new Error(`${mark}: no property of the group ${arg}`);
      return choice(names);
    }
    if (kind === 'commands' || kind === 'aliases') {
      const group = catalogue.commands.filter((k) => k.group === arg);
      const names = kind === 'commands' ? group.map((k) => k.name) : group.flatMap((k) => k.aliases ?? []);
      if (!names.length) throw new Error(`${mark}: no ${kind} in the group ${arg}`);
      return choice(names.map(literal));
    }
    throw new Error(`${mark}: unknown mark`);
  });
}

const grammar = fill(readFileSync('src/syntax/s4m.peggy', 'utf8'));
const src = peggy.generate(grammar, { output: 'source', format: 'es', grammarSource: 's4m.peggy' });
writeFileSync('src/syntax/parser.generated.js', '// @ts-nocheck\n// GENERATED from s4m.peggy and catalogue.json: do not edit.\n' + src);
