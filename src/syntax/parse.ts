import { fold, type Term } from '../core/terms';
// @ts-ignore: generated JS
import { parse as peggyParse, SyntaxError as PeggySyntaxError } from './parser.generated.js';

export type Statement =
  | { kind: 'empty' }
  | { kind: 'let-def'; name: string; value: Term }
  | { kind: 'let-sort'; name: string; sort: string }
  | { kind: 'let-in'; names: string[]; set: Term; cond: Term | null }
  | { kind: 'assume'; prop: Term }
  | { kind: 'theorem'; name: string; forward: boolean; vars: string[]; body: Term }
  | { kind: 'unset'; name: string }
  | { kind: 'why'; prop: Term }
  | { kind: 'factor'; expr: Term; field: 'Q' | 'R' | 'C' | 'N' | 'Z' }
  | { kind: 'eval'; expr: Term }
  | { kind: 'query'; prop: Term };

export class S4MSyntaxError extends Error {}

function foldAll(st: Statement): Statement {
  const f = (t: Term | null) => (t ? fold(t) : t);
  switch (st.kind) {
    case 'let-def': return { ...st, value: fold(st.value) };
    case 'let-in': return { ...st, set: fold(st.set), cond: f(st.cond) };
    case 'assume': case 'why': case 'query': return { ...st, prop: fold(st.prop) };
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
      throw new S4MSyntaxError(`Unrecognized syntax (column ${col}): "${line.slice(col - 1, col + 20)}"`);
    }
    throw e;
  }
}
