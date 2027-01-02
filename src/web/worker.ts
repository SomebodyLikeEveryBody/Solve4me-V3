/*
 * The kernel: the S4M engine running in a Web Worker.
 *
 * Bundled separately and embedded into the page as a string; the page starts
 * it from a Blob URL, which is allowed under file:// (new Worker('file.js')
 * is not). A computation that takes too long can then be stopped by
 * terminating the worker, without freezing the page.
 *
 * Giac is only requested from the page the first time it is needed.
 */
import { setGiacProvider, startGiac } from '../cas/giac-runtime';
import { S4MError } from '../core/engine';
import { newEngine } from '../core/setup';
import { S4MSyntaxError } from '../syntax/parse';
import type { FromKernel, StatementResult, ToKernel } from './protocol';

const scope = self as unknown as {
  postMessage(m: FromKernel): void;
  onmessage: ((e: MessageEvent<ToKernel>) => void) | null;
};

let giacData: ((d: { loader: string; wasm: ArrayBuffer }) => void) | null = null;
let giacFailure: ((reason: string) => void) | null = null;

setGiacProvider(async () => {
  const { loader, wasm } = await new Promise<{ loader: string; wasm: ArrayBuffer }>((resolve, reject) => {
    giacData = resolve;
    giacFailure = (reason) => reject(new Error(reason));
    scope.postMessage({ type: 'need-giac' });
  });
  // Indirect eval runs the loader in the worker's global scope, like a <script>.
  return startGiac(new Uint8Array(wasm), () => (0, eval)(loader));
});

const engine = newEngine();

async function run(lines: string[]): Promise<StatementResult[]> {
  const results: StatementResult[] = [];
  for (const line of lines) {
    if (!line.trim()) continue;
    const before = engine.executed;
    try {
      const output = await engine.run(line);
      if (engine.executed > before) results.push({ n: engine.executed, line, output, error: null, ...(engine.lastTable ? { table: engine.lastTable } : {}), ...(engine.lastGraph ? { graph: engine.lastGraph } : {}), ...(engine.lastSigns ? { signTable: engine.lastSigns } : {}) }); // not a comment
    } catch (e) {
      const known = e instanceof S4MError || e instanceof S4MSyntaxError;
      // A syntax error is not counted as a statement: no number.
      const n = engine.executed > before ? engine.executed : 0;
      results.push({ n, line, output: '', error: known ? (e as Error).message : `Internal error: ${String(e)}` });
      break; // like a script: stop the cell at the first error
    }
  }
  return results;
}

scope.onmessage = async (e) => {
  const m = e.data;
  switch (m.type) {
    case 'run':
      scope.postMessage({ type: 'result', id: m.id, results: await run(m.lines) });
      break;
    case 'giac-data':
      giacData?.({ loader: m.loader, wasm: m.wasm });
      break;
    case 'giac-unavailable':
      giacFailure?.(m.reason);
      break;
    case 'describe': {
      const d = await engine.describe(m.expr).catch(() => ({ objects: [], kind: null }));
      scope.postMessage({ type: 'described', id: m.id, ...d });
      break;
    }
  }
};

scope.postMessage({ type: 'ready' });
