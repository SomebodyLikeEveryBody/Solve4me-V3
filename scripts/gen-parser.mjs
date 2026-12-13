import { readFileSync, writeFileSync } from 'node:fs';
import peggy from 'peggy';
const src = peggy.generate(readFileSync('src/syntax/s4m.peggy', 'utf8'), { output: 'source', format: 'es', grammarSource: 's4m.peggy' });
writeFileSync('src/syntax/parser.generated.js', '// @ts-nocheck\n// GENERATED from s4m.peggy: do not edit.\n' + src);
