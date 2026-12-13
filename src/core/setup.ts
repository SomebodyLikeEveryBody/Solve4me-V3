import { Engine } from './engine';
// @ts-ignore: bundled as text by esbuild
import THEOREMS from '../../theorems/base.s4m';

/** A new engine with the standard theorem base loaded. */
export function newEngine(): Engine {
  const e = new Engine();
  e.loadTheorems(THEOREMS as string);
  return e;
}
