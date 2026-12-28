/** Messages between the notebook page and the kernel (the engine running in a worker). */

export interface StatementResult {
  /** Statement number, the one messages refer to ("statement 4"). */
  n: number;
  line: string;
  output: string;
  error: string | null;
}

/** Page → kernel */
export type ToKernel =
  | { type: 'run'; id: number; lines: string[] }
  | { type: 'giac-data'; loader: string; wasm: ArrayBuffer }
  | { type: 'giac-unavailable'; reason: string };

/** Kernel → page */
export type FromKernel =
  | { type: 'ready' }
  | { type: 'result'; id: number; results: StatementResult[] }
  | { type: 'need-giac' };
