# Solve4Me — feasibility prototype

A console that handles **generic** mathematical objects, reasons with a **theorem base** and answers **True / False / Independent / Unknown**, with a justification for each answer. This prototype validates the architecture; it is not the product yet.

## Running it

```bash
node dist/s4m.cjs          # interactive console (prebuilt, no install needed)
node dist/s4m.cjs demo.s4m # runs a script line by line

npm install                # development tools, once
npm test                   # the 5 feasibility scenarios (30 steps)
npm run build              # rebuilds dist/s4m.cjs after a change
npm run typecheck          # TypeScript type checking
```

Requires Node 18 or later. Giac (computer algebra, WebAssembly) ships in `vendor/` and is only loaded the first time a computation needs it.

## Syntax

| Unicode | ASCII | |
|---|---|---|
| `Let x ∈ ℝ such that x > 0` | `Let x in RR st x > 0` | generic declaration with a condition |
| `Let G : Set` | same | generic object of a given sort |
| `Let a := 3` | same | definition |
| `Assume f is continuous` | same | hypothesis added later |
| `x ∈ ℝ ?` | `x in RR ?` | question |
| `why x ∈ ℝ` | same | question with its proof |
| `Unset E` | same | cascading removal |
| `factor(x^4 - 4) over ℚ` | `… over QQ` | computer algebra, explicit field |
| `𝒫(E)`, `𝓕_A(A → B)`, `𝓕(A → B)` | `Pow(E)`, `App(A -> B)`, `Fun(A -> B)` | |
| `∈ ∉ ⊂ ≤ ≥ ≠ ∧ ∨ ¬ ⇒ ∀` | `in notin subset <= >= != and or not => forall` | |
| `ℕ ℤ ℚ ℝ ℂ` | `NN ZZ QQ RR CC` | |

A line starting with `#` is a comment.

## Architecture

```
src/syntax/s4m.peggy   grammar (Peggy): statements, propositions, terms
src/core/terms.ts      a single tree type for objects and propositions;
                       unification, substitution, printing
src/core/kb.ts         context: declared objects, facts with their proof,
                       hypotheses, theorems; cloned before each statement
src/core/deciders.ts   exact decision procedures (rationals, ℕ ⊂ ℤ …)
src/core/prover.ts     forward chaining ("forward" rules), backward chaining,
                       contradictions, four-valued decision
src/core/witness.ts    search for two examples (→ Independent)
src/core/engine.ts     statement execution, atomicity, output
src/core/setup.ts      engine with the standard theorem base loaded
src/cas/giac.ts        Giac: loading, translation, factorisation per field
src/cli/main.ts        terminal console (Node-specific)
theorems/base.s4m      theorem base, written in S4M syntax
```

Only `src/cli/main.ts` and the file loading in `src/cas/giac.ts` depend on Node. Everything else is plain TypeScript that will run unchanged in the browser.

### How a question is decided

1. **Direct computation**, when the proposition only involves numbers: `1/2 ∈ ℕ`, `0 ≤ 1`.
2. **Proof** by backward chaining, from facts and theorems (depth 8).
3. **Proof of the negation**, e.g. `n < 3 ⇒ ¬(3 ≤ n)`.
4. **Proof by contradiction**: the proposition is assumed in a copy of the context; if forward chaining reaches a contradiction, the answer is False.
5. **Two examples**: values satisfying every hypothesis, one making the proposition true and the other false → Independent.
6. Otherwise, **Unknown**.

### Guarantees

- **Atomicity**: a statement that fails (contradiction, unknown name, redeclaration) leaves the context untouched.
- **Contradictions** are detected as soon as a derived fact is false by computation, or a fact and its negation are both established. The error message shows the chain of deductions.
- **Justifications**: every fact keeps its proof; `why` prints it. Theorems added by the user are flagged "ADMIS" (admitted).

### Adding a theorem

No code change needed: add a line to `theorems/base.s4m`, then run `npm run build`.

```
Theorem segment_nonempty: ∀ a, b, a ≤ b ⇒ [a, b] is nonempty
```

Add `(forward)` after the name for cheap rules that should be applied as soon as facts arrive.

## Known limitations

- The base holds about 15 theorems: just what the scenarios need.
- Examples (Independent) are only searched among simple numbers, for objects declared in a number set or an interval.
- Not implemented yet: set-builder notation, tuples, relations, `Group(…)`, symbolic equality and inequality checks through Giac.
- `Unset` is implemented but not covered by the scenarios.
- Console messages are in French.
- The console runs on Node; Giac was validated separately in the browser, from `file://` and inside a worker.

## License

GNU GPL v3, like Giac (`vendor/`), which comes from the `@basthon/xcas-wasm` package. `vendor/giac.iife.cjs` is a slightly adapted version of that package (module configurable from outside, binary passed in directly).
