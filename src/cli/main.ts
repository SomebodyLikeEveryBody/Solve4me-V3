/*
 * S4M console.
 *   node dist/s4m.cjs            interactive console
 *   node dist/s4m.cjs file.s4m   runs a script, line by line
 */
import { readFileSync } from 'node:fs';
import { createInterface } from 'node:readline';
import { Engine, S4MError } from '../core/engine';
import { useNodeGiac } from '../cas/giac-node';
import { newEngine } from '../core/setup';
import { S4MSyntaxError } from '../syntax/parse';

async function runLine(engine: Engine, line: string, lineNumber?: number): Promise<string> {
  try {
    return await engine.run(line, lineNumber);
  } catch (e) {
    if (e instanceof S4MError || e instanceof S4MSyntaxError) return `Error: ${e.message}`;
    throw e;
  }
}

async function main(): Promise<void> {
  useNodeGiac();
  const engine = newEngine();
  const file = process.argv[2];
  if (file) {
    // Messages refer to the lines of the file.
    engine.references = 'line';
    const lines = readFileSync(file, 'utf8').split('\n');
    for (const [i, line] of lines.entries()) {
      if (!line.trim()) continue;
      const out = await runLine(engine, line, i + 1);
      console.log(`${String(i + 1).padStart(4)}| ${line}`);
      if (out) console.log(out.replace(/^/gm, '      '));
    }
    return;
  }
  console.log('Solve4Me — prototype. Ctrl+D to quit.');
  // Messages refer to statements by number; the prompt shows the next one.
  const rl = createInterface({ input: process.stdin, output: process.stdout });
  const prompt = (): void => {
    rl.setPrompt(`[${engine.executed + 1}] s4m> `);
    rl.prompt();
  };
  prompt();
  for await (const line of rl) {
    const out = await runLine(engine, line);
    if (out) console.log(out);
    prompt();
  }
}

void main();
