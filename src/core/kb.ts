/*
 * Knowledge base: declared objects, known facts (each with its proof),
 * user hypotheses and theorems. Cloned before every statement so a failed
 * statement leaves the context exactly as it was (atomicity).
 */
import type { Term } from './terms';

/** How a fact is known. The proof tree is what `why` prints. */
export interface Proof {
  prop: Term;
  kind: 'hyp' | 'thm' | 'admitted' | 'decider' | 'absurd';
  label: string;
  children: Proof[];
}

export interface Fact {
  prop: Term;
  proof: Proof;
}

export interface Theorem {
  name: string;
  premises: Term[];
  conclusion: Term;
  /** Cheap, terminating rule: applied as soon as facts arrive. */
  forward: boolean;
  /** Added by the user, not proved: flagged in every proof that uses it. */
  admitted: boolean;
}

export interface SymbolInfo {
  name: string;
  kind: 'generic' | 'defined';
  sort: string | null;
  value: Term | null;
  line: number;
}

export class KB {
  facts = new Map<string, Fact>();
  symbols = new Map<string, SymbolInfo>();
  theorems: Theorem[] = [];
  /** User hypotheses (memberships, "such that", Assume), used to look for examples. */
  hyps: { prop: Term; line: number }[] = [];

  clone(): KB {
    const k = new KB();
    k.facts = new Map(this.facts);
    k.symbols = new Map(this.symbols);
    k.theorems = [...this.theorems];
    k.hyps = [...this.hyps];
    return k;
  }

  restore(from: KB): void {
    this.facts = from.facts;
    this.symbols = from.symbols;
    this.theorems = from.theorems;
    this.hyps = from.hyps;
  }
}
