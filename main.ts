/*
 * S4M console.
 *   node dist/s4m.cjs            interactive console
 *   node dist/s4m.cjs file.s4m   runs a script, line by line
 */
import { readFileSync } from 'node:fs';
import { createInterface } from 'node:readline';
import { Engine, S4MError } from '../core/engine';
import { newEngine } from '../core/setup';
import { S4MSyntaxError } from '../syntax/parse';

async function runLine(engine: Engine, line: string): Promise<string> {
  try {
    return await engine.run(line);
  } catch (e) {
    if (e instanceof S4MError || e instanceof S4MSyntaxError) return `Erreur : ${e.message}`;
    throw e;
  }
}

async function main(): Promise<void> {
  const engine = newEngine();
  const file = process.argv[2];
  if (file) {
    for (const line of readFileSync(file, 'utf8').split('\n')) {
      if (!line.trim()) continue;
      const out = await runLine(engine, line);
      console.log(`s4m> ${line}`);
      if (out) console.log(out.replace(/^/gm, '     '));
    }
    return;
  }
  console.log('Solve4Me — prototype. Ctrl+D pour quitter.');
  const rl = createInterface({ input: process.stdin, output: process.stdout, prompt: 's4m> ' });
  rl.prompt();
  for await (const line of rl) {
    const out = await runLine(engine, line);
    if (out) console.log(out);
    rl.prompt();
  }
}

void main();
