/** Messages between the notebook page and the kernel (the engine running in a worker). */
import type { SignTable, VariationTable } from '../core/variations-table';
import type { GraphData } from '../core/plot';

export interface StatementResult {
  /** Statement number, the one messages refer to ("statement 4"). */
  n: number;
  line: string;
  output: string;
  error: string | null;
  /** A table of variations, drawn as a table (the output has it as text too). */
  table?: VariationTable;
  /** A table of signs, asked for with `signs`. */
  signTable?: SignTable;
  /** A graph asked for with `graph f`. */
  graph?: GraphData;
}

/** Page → kernel */
export type ToKernel =
  | { type: 'run'; id: number; lines: string[] }
  | { type: 'giac-data'; loader: string; wasm: ArrayBuffer }
  | { type: 'giac-unavailable'; reason: string }
  /** For the completion: the objects declared, and the kind of an expression (nothing is run). */
  | { type: 'describe'; id: number; expr?: string };

/** What the kernel knows, for the completion of the notebook. */
export interface Described {
  objects: { name: string; detail: string; kind: Described['kind'] }[];
  kind: 'function' | 'set' | 'relation' | 'number' | null;
}

/** Kernel → page */
export type FromKernel =
  | { type: 'ready' }
  | { type: 'result'; id: number; results: StatementResult[] }
  | { type: 'need-giac' }
  | ({ type: 'described'; id: number } & Described);
