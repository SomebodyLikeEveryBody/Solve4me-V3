/**
 * The vocabulary of S4M, typed: symbols, words, properties, commands. The data
 * is catalogue.json, the single source read by the grammar generator
 * (scripts/gen-parser.mjs), the engine, the notebook editor and its palette.
 */

import data from './catalogue.json';

export interface SymbolEntry {
  glyph: string;
  /** Other ways to write it, ASCII most of the time: "in" for ∈. */
  aliases: string[];
  name: string;
  category: string;
  /** A statement that uses it (each alias must give the same statement). */
  example: string;
  palette: boolean;
  reserved: boolean;
  /** Grammar lookaheads for some aliases ("|" is not "||"). */
  guards?: Record<string, string>;
  /** The command it is written for, when it is not one of its aliases: ∂ for derivative, √ for sqrt. */
  command?: string;
}

export interface WordEntry {
  word: string;
  category: string;
  description: string;
  reserved: boolean;
  example?: string;
}

export type ObjectKind = 'function' | 'set' | 'relation' | 'number';

export interface PropertyEntry {
  /** As written after "is": "increasing", "left-total", "an equivalence". */
  name: string;
  kinds: ObjectKind[];
  group: string;
  signature: string;
  example: string;
  description: string;
  reserved: boolean;
  /** The operation of the parsed statement, when it is not "is:" + name. */
  op?: string;
  aliases?: string[];
}

export interface CommandForm {
  signature: string;
  args: { name: string; about: string }[];
  example?: string;
}

export interface CommandEntry {
  name: string;
  category: string;
  description: string;
  forms: CommandForm[];
  reserved: boolean;
  aliases?: string[];
  group?: string;
}

export const SYMBOLS = data.symbols as SymbolEntry[];
export const WORDS = data.words as WordEntry[];
export const PROPERTIES = data.properties as PropertyEntry[];
export const COMMANDS = data.commands as CommandEntry[];

/** The operation a property gives once parsed: is:symmetric, is:lefttotal. */
export const propertyOp = (p: PropertyEntry): string => p.op ?? `is:${p.name}`;

/** The properties of a kind of object. */
export const propertiesOf = (kind: ObjectKind): PropertyEntry[] => PROPERTIES.filter((p) => p.kinds.includes(kind));
