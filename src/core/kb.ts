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
  /** For a hypothesis: the statement number (or script line) that stated it. */
  at?: number;
  /** For a theorem step: the theorem's statement, shown as the reason ("x ∈ A ∖ B ⇒ x ∉ B"). */
  rule?: string;
  /** Text shown instead of the proposition, e.g. "d = 3.142" rather than "d = 1571/500". */
  text?: string;
}

/**
 * How the user's statements are referred to in messages:
 * - 'statement': by execution number, shown next to each result (notebook, console);
 * - 'line': by line of the script file.
 */
export type RefStyle = 'statement' | 'line';

/** "statement 4", "statements 1, 3 and 4", "line 4", "lines 1 and 4". */
export function formatRefs(style: RefStyle, ns: number[]): string {
  if (ns.length === 1) return `${style} ${ns[0]}`;
  return `${style}s ${ns.slice(0, -1).join(', ')} and ${ns[ns.length - 1]}`;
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
  /** Name in words, shown in proofs: "Set difference, right side". */
  title: string;
  /** As written, without the quantifiers: "x ∈ A ∖ B ⇒ x ∉ B". */
  statement: string;
}

export interface SymbolInfo {
  name: string;
  kind: 'generic' | 'defined';
  sort: string | null;
  value: Term | null;
  /** Declaration order, to know which objects depend on which. */
  order: number;
  /** Where it was declared, as shown to the user. */
  at: number;
  /** For an object defined by a rounding (d := approx(π)): its value as a decimal, 3.141592654. */
  shownAs?: string;
  /** A component of a tuple declared in a set of tuples (p_1 for Let p ∈ ℝ²): named by the engine. */
  component?: boolean;
  /** For a function defined by a rule (f := ƒ(…)): the set of the elements that have an image, D_f; null if not computed. */
  domain?: Term | null;
  /** Its image, Im_f = f(D_f); null if not computed. */
  image?: Term | null;
}

export class KB {
  facts = new Map<string, Fact>();
  symbols = new Map<string, SymbolInfo>();
  theorems: Theorem[] = [];
  /** User hypotheses (memberships, "such that", Assume), used to look for examples. */
  hyps: { prop: Term; at: number; written?: Term }[] = [];
  refStyle: RefStyle = 'statement';

  clone(): KB {
    const k = new KB();
    k.facts = new Map(this.facts);
    k.symbols = new Map(this.symbols);
    k.theorems = [...this.theorems];
    k.hyps = [...this.hyps];
    k.refStyle = this.refStyle;
    return k;
  }

  restore(from: KB): void {
    this.facts = from.facts;
    this.symbols = from.symbols;
    this.theorems = from.theorems;
    this.hyps = from.hyps;
  }
}
