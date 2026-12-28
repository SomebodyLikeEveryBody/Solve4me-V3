/*
 * Giac provider for Node (console and tests): reads both pieces from
 * dist/giac/, next to the bundled console.
 */
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { join } from 'node:path';
import { setGiacProvider, startGiac } from './giac-runtime';

export function giacDir(): string {
  return process.env.S4M_GIAC_DIR ?? join(__dirname, 'giac');
}

export function useNodeGiac(): void {
  setGiacProvider(() =>
    startGiac(readFileSync(join(giacDir(), 'giac.wasm')), () => {
      createRequire(__filename)(join(giacDir(), 'giac.cjs'));
    }),
  );
}
