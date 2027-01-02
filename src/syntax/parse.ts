import { fold, type Term } from '../core/terms';
// @ts-ignore: generated JS
import { parse as peggyParse, SyntaxError as PeggySyntaxError } from './parser.generated.js';

export type Statement =
  | { kind: 'empty' }
  | { kind: 'let-def'; name: string; value: Term }
  | { kind: 'let-tuple'; names: string[]; value: Term }
  | { kind: 'let-sort'; name: string; sort: string }
  | { kind: 'let-in'; names: string[]; rel: 'in' | 'subseteq' | 'subsetneq'; set: Term; cond: Term | null }
  | { kind: 'assume'; prop: Term }
  | { kind: 'solve'; prop: Term; unknown: string | null }
  | { kind: 'nsolve'; prop: Term; unknown: string | null; digits: Term | null }
  | { kind: 'theorem'; name: string; title: string | null; forward: boolean; vars: string[]; body: Term }
  | { kind: 'unset'; name: string }
  | { kind: 'about'; name: string; all: boolean; expr?: Term }
  | { kind: 'why'; prop: Term }
  | { kind: 'factor'; expr: Term; field: 'Q' | 'R' | 'C' | 'N' | 'Z' }
  | { kind: 'eval'; expr: Term }
  | { kind: 'query'; prop: Term };

export class S4MSyntaxError extends Error {}

function foldAll(st: Statement): Statement {
  const f = (t: Term | null) => (t ? fold(t) : t);
  switch (st.kind) {
    case 'let-def': case 'let-tuple': return { ...st, value: fold(st.value) };
    case 'let-in': return { ...st, set: fold(st.set), cond: f(st.cond) };
    case 'assume': case 'why': case 'query': case 'solve': return { ...st, prop: fold(st.prop) };
    case 'nsolve': return { ...st, prop: fold(st.prop), digits: st.digits ? fold(st.digits) : null };
    case 'theorem': return { ...st, body: fold(st.body) };
    case 'factor': case 'eval': return { ...st, expr: fold(st.expr) };
    default: return st;
  }
}

export function parseStatement(line: string): Statement {
  try {
    return foldAll(peggyParse(line) as Statement);
  } catch (e) {
    if (e instanceof PeggySyntaxError) {
      const col = (e as { location: { start: { column: number } } }).location.start.column;
      // A message written by the grammar itself (error(…)): more precise than the generic one.
      if (!(e as { expected?: unknown }).expected) throw new S4MSyntaxError(`${(e as Error).message} (column ${col})`);
      const rest = line.slice(col - 1, col + 20);
      if (!rest.trim()) throw new S4MSyntaxError(`Incomplete statement (column ${col}): something is missing at the end`);
      throw new S4MSyntaxError(`Unrecognized syntax (column ${col}): "${rest}"`);
    }
    throw e;
  }
}

/**
 * Where a line stops parsing: the offset (from 0) and the message, or null if
 * it parses. For the notebook editor, which underlines it.
 */
export function syntaxError(line: string): { from: number; message: string; incomplete: boolean } | null {
  try {
    peggyParse(line);
    return null;
  } catch (e) {
    if (!(e instanceof PeggySyntaxError)) return null;
    const from = (e as { location: { start: { offset: number } } }).location.start.offset;
    try {
      parseStatement(line);
    } catch (m) {
      return { from, message: (m as Error).message, incomplete: !line.slice(from).trim() };
    }
    return null;
  }
}
