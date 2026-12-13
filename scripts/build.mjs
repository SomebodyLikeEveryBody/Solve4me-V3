// Builds the console (dist/s4m.cjs) and, with --test, runs the scenarios.
import { build } from 'esbuild';
import { execFileSync, spawnSync } from 'node:child_process';

execFileSync(process.execPath, ['scripts/gen-parser.mjs'], { stdio: 'inherit' });

const common = {
  bundle: true,
  platform: 'node',
  format: 'cjs',
  target: 'es2020',
  loader: { '.s4m': 'text' },
  logLevel: 'warning',
};

await build({ ...common, entryPoints: ['src/cli/main.ts'], outfile: 'dist/s4m.cjs' });

if (process.argv.includes('--test')) {
  await build({ ...common, entryPoints: ['tests/scenarios.test.ts'], outfile: 'dist/scenarios.test.cjs' });
  const r = spawnSync(process.execPath, ['dist/scenarios.test.cjs'], { stdio: 'inherit' });
  process.exit(r.status ?? 1);
}
