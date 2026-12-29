// Builds dist/giac/ from the untouched npm package @basthon/xcas-wasm.
//
// The package's loader is adapted on the fly, so upgrading Giac is just a
// version bump in package.json. Every patch must match exactly once: if the
// upstream file changes, the build stops with a clear message instead of
// producing a silently broken Giac.
import { build } from 'esbuild';
import { copyFileSync, mkdirSync, readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { dirname, join } from 'node:path';

const require = createRequire(import.meta.url);
const pkgDir = dirname(require.resolve('@basthon/xcas-wasm/package.json'));
const pkg = JSON.parse(readFileSync(join(pkgDir, 'package.json'), 'utf8'));
const outDir = 'dist/giac';

const PATCHES = [
  {
    why: 'let the host pass the Module object (wasm binary, callbacks) from outside',
    from: 'var Module = typeof Module !== "undefined" ? Module : {};',
    to: 'var Module = globalThis.__giacModule || {};',
  },
  {
    why: 'no URL resolution: the binary is passed in directly (needed for file://)',
    from: 'var wasmBinaryFile = new URL("./giac.wasm", import.meta.url).href;',
    to: 'var wasmBinaryFile = "giac.wasm";',
  },
  {
    why: 'keep the print callbacks the host passes: Giac writes internal warnings (e.g. "pi: reserved word") that are not results',
    from: 'Module["print"] = (...args) => console.log(...args);\nModule["printErr"] = (...args) => console.error(...args);',
    to: 'Module["print"] ??= (...args) => console.log(...args);\nModule["printErr"] ??= (...args) => console.error(...args);',
  },
];

export async function prepareGiac() {
  let source = readFileSync(join(pkgDir, 'src/index.js'), 'utf8');
  for (const p of PATCHES) {
    const count = source.split(p.from).length - 1;
    if (count !== 1) {
      throw new Error(
        `Giac patch failed (${pkg.name}@${pkg.version}): expected exactly one occurrence, found ${count}.\n` +
        `  purpose: ${p.why}\n  looking for: ${p.from}\n` +
        'The upstream package has changed: update scripts/prepare-giac.mjs.',
      );
    }
    source = source.replace(p.from, () => p.to);
  }

  mkdirSync(outDir, { recursive: true });
  // ES module → classic script, loadable by require() under Node and by a Blob URL in a worker.
  await build({
    stdin: { contents: source, loader: 'js', sourcefile: 'giac-loader.js' },
    format: 'iife',
    platform: 'neutral',
    target: 'es2020',
    outfile: join(outDir, 'giac.cjs'),
    logLevel: 'error',
  });
  copyFileSync(join(pkgDir, 'src/giac.wasm'), join(outDir, 'giac.wasm'));
  copyFileSync(join(pkgDir, 'LICENSE'), join(outDir, 'LICENSE'));
  return pkg.version;
}

if (import.meta.url === `file://${process.argv[1]}`) {
  console.log(`Giac ${await prepareGiac()} prepared in ${outDir}`);
}
