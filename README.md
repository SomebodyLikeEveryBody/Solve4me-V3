# Solve4Me — feasibility prototype

A console that handles **generic** mathematical objects, reasons with a **theorem base** and answers **True / False / Independent / Unknown**, with a justification for each answer. This prototype validates the architecture; it is not the product yet.

## Running it

**In a browser**: open `dist/web/index.html` (double-click; no server, works from `file://`). It is a notebook: cells of statements, run with Shift+Enter, the kernel keeping the state between cells. `giac.js` must stay next to `index.html`; it is only loaded the first time a computation needs Giac.

**In a terminal**:

```bash
node dist/s4m.cjs          # interactive console (prebuilt, no install needed)
node dist/s4m.cjs demo.s4m # runs a script line by line

npm install                # development tools, once
npm test                   # the 5 feasibility scenarios (30 steps)
npm run build              # rebuilds dist/ (console and notebook) after a change
npm run typecheck          # TypeScript type checking
```

Requires Node 18 or later. Giac (computer algebra, WebAssembly) is only loaded the first time a computation needs it.

## Syntax

| Unicode | ASCII | |
|---|---|---|
| `Let x ∈ ℝ such that x > 0` | `Let x in RR st x > 0` | generic declaration with a condition |
| `Let G : Set` | same | generic object of a given sort |
| `Let a := 3` | same | definition |
| `Assume f is continuous` | same | hypothesis added later |
| `x ∈ ℝ ?` | `x in RR ?` | question |
| `why x ∈ ℝ` | same | question with its proof |
| `2*a` | same | evaluation: exact value, simplified |
| `approx(√2)`, `approx(√2, 30)` | `approx(sqrt(2), 30)` | decimal value, n significant digits (10 by default) |
| `round(√2, 3)` | `round(sqrt(2), 3)` | exact rounding at the n-th decimal place (0 by default); also `floor`, `ceil` |
| `√x`, `π` | `sqrt(x)`, `pi` | also `exp ln sin cos tan abs` |
| `Unset E` | same | cascading removal |
| `factor(x^4 - 4) over ℚ` | `… over QQ` | computer algebra, explicit field |
| `𝒫(E)`, `𝓕_A(A → B)`, `𝓕(A → B)` | `Pow(E)`, `App(A -> B)`, `Fun(A -> B)` | |
| `ℝ ∖ {1}`, `A ∪ B`, `A ∩ B` | `RR - {1}` or `RR \ {1}`, `A union B`, `A inter B` | set difference, union, intersection; `-` between two sets is a set difference |
| `∈ ∉ ⊂ ≤ ≥ ≠ ∧ ∨ ¬ ⇒ ∀` | `in notin subset <= >= != and or not => forall` | |
| `ℕ ℤ ℚ ℝ ℂ` | `NN ZZ QQ RR CC` | |
| `2.5`, `5/2` | same | decimals (point separator) and fractions, both exact rationals |

A line starting with `#` is a comment.

Declarations (`Let`) and hypotheses (`Assume`) are echoed back as the engine understood them, in mathematical notation: `Let x in RR st x > 0` prints `Let x ∈ ℝ such that x > 0`, and `Let a := 2*3 + 1/2` prints `Let a := 13/2`, the value actually kept.

## Architecture

```
src/syntax/s4m.peggy   grammar (Peggy): statements, propositions, terms
src/core/terms.ts      a single tree type for objects and propositions;
                       unification, substitution, printing
src/core/kb.ts         context: declared objects, facts with their proof,
                       hypotheses, theorems; cloned before each statement
src/core/deciders.ts   exact decision procedures (rationals, ℕ ⊂ ℤ …)
src/core/intervals.ts  rigorous enclosures of closed real expressions (π, √…)
src/core/linear.ts     linear arithmetic: Gaussian and Fourier-Motzkin elimination
src/core/prover.ts     forward chaining ("forward" rules), backward chaining,
                       contradictions, four-valued decision
src/core/witness.ts    search for two examples (→ Independent)
src/core/engine.ts     statement execution, atomicity, output
src/core/setup.ts      engine with the standard theorem base loaded
src/cas/giac.ts        Giac: translation, factorisation per field
src/cli/main.ts        terminal console (Node-specific)
src/cas/giac-runtime.ts   starts Giac from its two pieces, whatever the environment
src/cas/giac-node.ts      Giac provider for Node (reads dist/giac/)
src/web/                  the notebook: worker.ts (kernel), kernel.ts (page side),
                          main.ts (cells, keyboard, save/open), index.html, style.css
theorems/base.s4m      theorem base, written in S4M syntax
scripts/prepare-giac.mjs  builds dist/giac/ from the npm package (see below)
```

Only `src/cli/` and `src/cas/giac-node.ts` depend on Node; the notebook reuses the rest unchanged.

### Notebook (browser)

- **Kernel in a worker.** The engine runs in a Web Worker, started from a Blob URL (allowed under `file://`, unlike `new Worker('file.js')`). A cell taking more than 15 s (`?timeout=` in the URL to change it) stops the worker: the kernel restarts and its state is lost, as when a Jupyter kernel dies.
- **Giac on demand.** `giac.js` (18 MB: Giac's loader and binary in base64) is loaded with a `<script>` tag the first time a computation needs it, then handed to the worker. A `<script>` tag works under `file://`; `fetch()` does not.
- **Execution model.** As in Jupyter, cells run in the order you run them and the kernel keeps the state. *Run all* restarts the kernel and runs every cell from the top. Unlike Jupyter, it does not stop at a failing cell: a failed statement leaves the context untouched, so later cells are unaffected.
- **Statement numbers.** Every statement run gets a number, counted from the kernel start, and shown in grey in front of its result; the cell's prompt shows the range, e.g. `[1-2]:`. Messages refer to these numbers: `y ≠ 1 from statement 1`, `[hypothesis, statement 3]`. Running a cell again gives its statements new numbers, while facts keep the number of the statement that created them. Comments and empty lines are not numbered. The interactive console shows the next number in its prompt (`[3] s4m>`); a script run with `node dist/s4m.cjs file.s4m` refers to the lines of the file instead (`from line 4`).
- **Saving.** The notebook is autosaved in the browser (localStorage); *Save* / *Open* use a `.s4m.json` file.

### How a question is decided

1. **Direct computation**, when the proposition only involves numbers: `1/2 ∈ ℕ`, `0 ≤ 1`. Closed expressions that are not rationals (`π`, `√2`) are compared through **interval arithmetic**: each side is enclosed between two rationals at 10⁻⁴⁰, and the comparison is proved when the enclosures do not overlap (`42.5 > π` because π ≤ 3.1416). When they overlap (as for two equal values), nothing is concluded at this step.
2. **Linear arithmetic.** A relation whose sides are linear combinations of objects (`x ≠ y`, `x - y ≠ 0`, `2x + y ≤ 3`, `x < z`) becomes a constraint `c₁·x₁ + … + cₙ·xₙ + k ⋈ 0` with exact rational coefficients; a non-linear sub-term (`x²`, `√x`, `f(x)`) is an object of its own, so `x² + 1 > x²` is still linear. A proposition is proved when the known facts together with its negation have no solution: equalities are eliminated first (`a = b + 2` replaces `a` everywhere), then inequalities by Fourier-Motzkin elimination; a system with `≠` facts has no solution exactly when the system without them has none, or forces one of them to be an equality. Each derived constraint remembers the facts it comes from, so `why x < y + 1` lists `x < z` and `z ≤ y + 1`. Only the facts linked to the question's objects are used. The same procedure runs inside proofs and on every new fact, which detects contradictions (`Assume b > a` after `Assume a = b + 2`). Integers have the properties of reals and more: a constraint whose objects are all proved integers (`n ∈ ℤ`, `n ∈ ℕ`, or sums, products and powers of such) is rounded, with coprime integer coefficients. So `n > 2` gives `n ≥ 3`, `2i ≤ 5` gives `i ≤ 2`, `2n + 4m = 3` and `0 < k < 1` are impossible; an integer `p ≠ 3` is split into `p ≤ 2` or `p ≥ 4` when needed (`p ≠ 3 ∧ 3 ≤ p ≤ 4` gives `p = 4`). The proof is then labelled `linear arithmetic on integers` and cites the facts `n ∈ ℤ` it used.
3. **Proof** by backward chaining, from facts and theorems (depth 8).
4. **Proof of the negation**, e.g. `n < 3 ⇒ ¬(3 ≤ n)`.
5. **Proof by contradiction**: the proposition is assumed in a copy of the context; if forward chaining reaches a contradiction, the answer is False.
6. **Two examples**: values satisfying every hypothesis, one making the proposition true and the other false → Independent.
7. **Computer algebra**, for an equality still undecided: if Giac simplifies the difference of both sides to 0, it is an identity (`√2·√8 = 4`, `(u + v)² = u² + 2uv + v²`). A difference Giac does not reduce to 0 proves nothing.
8. Otherwise, **Unknown**.

Before any of this, the question goes through the same **domain checks** as an evaluation: `(u² - 1)/(u - 1) = u + 1 ?` is an error while `u ≠ 1` is not proved. Without it, step 6 would accept an identity that is false at u = 1.

### Evaluating an expression

A line that is not a proposition is evaluated. The result is **exact** (`sqrt(2)*sqrt(8)` gives `4`, `sqrt(12)` gives `2·√3`); a decimal value is only given by `approx(…)`. Rational arithmetic is done by the engine itself; anything else goes to Giac.

Numbers are exact rationals. A decimal is read as such, never as a floating-point number: `2.5` is exactly 5/2, so `0.1 + 0.2 = 0.3 ?` answers True and `round(2.675, 2)` gives `2.68` (floating-point arithmetic gives 2.67). Results are shown as fractions (`2.5 + 1` gives `7/2`); `approx` or `round` give a decimal display.

Two different needs, two different tools:

- **`approx(e, n)`** gives the decimal number closest to `e` with `n` **significant digits** (10 by default, up to 1000), as usual in scientific computing: `approx(π, 30)`. The result is itself an exact decimal (`approx(π)` is exactly 3.141592654, so `approx(π) = π ?` is False); half-way cases round away from zero.
- **`round(e, n)`, `floor(e, n)`, `ceil(e, n)`** are *exact* functions: they round at the `n`-th **decimal place** (0 by default) and return a rational, shown with its `n` decimals: `round(√2, 3)` is exactly `1.414`. `round` rounds half away from zero (`round(5/2)` = 3, `round(-5/2)` = -3).

All four are ordinary functions, usable anywhere: `2*approx(π, 3)`, `round(π, 2) > 3 ?`, `Let d := approx(a)`. Applied to a closed expression they are computed at once: `Let d := approx(π)` defines `d` as the decimal 3.141592654, not as π, and `d` is displayed as a decimal rather than as the fraction 1570796327/500000000. `approx` needs a closed expression; `round`, `floor` and `ceil` of a generic real (`round(x, 2)`) stay symbolic.

Giac's own `floor` uses an approximate value for irrational numbers and may then be wrong. S4M does not rely on it: a value that simplifies to a rational is rounded exactly; otherwise it is evaluated with far more digits than needed, and if it is too close to a rounding boundary for the result to be certain, an error is raised instead of a possibly wrong answer.

Primitive functions are maps with a domain, so evaluating outside it is an error, and so is the engine not being able to prove that the argument is inside:

- `√u` needs `u ≥ 0`, `ln u` needs `u > 0`, a division needs a non-zero denominator;
- `sqrt(-4)` fails and lists the complex square roots; with `Let x ∈ ℝ`, `1/x` fails until `x ≠ 0` can be proved (for instance after `Assume x > 2`).

### Proof search

Backward chaining uses **iterative deepening**: every proof of depth 1 is tried, then depth 2, up to 8. A short proof is thus found before the search goes deep into a long, hopeless path. Among the theorems that could conclude a goal, those whose premises are fully determined by it come first. Each question has a budget of 20 000 explored goals, beyond which the answer is Unknown, and a goal shown unprovable is not explored again within the same question.

Algebra (moving terms from one side to the other, simplifying) is deliberately **not** written as theorems: such rules apply to almost every relation and make the search explode. It is done by computation instead: linear arithmetic, interval arithmetic, and Giac for identities. For the same reason, transitivity and the other order rules of ℝ are not theorems either: linear arithmetic decides them. The base only states what it cannot compute (`n ∈ ℕ ⇒ 0 ≤ n`, `0 ≤ a²`), as forward rules so that their conclusions become facts it can use.

### Guarantees

- **Atomicity**: a statement that fails (contradiction, unknown name, redeclaration) leaves the context untouched.
- **Contradictions** are detected as soon as a derived fact is false by computation, or a fact and its negation are both established. The error message shows the chain of deductions.
- **Justifications**: every fact keeps its proof; `why` prints it. Theorems added by the user are flagged "ADMITTED".

### Adding a theorem

No code change needed: add a line to `theorems/base.s4m`, then run `npm run build`.

```
Theorem segment_nonempty: ∀ a, b, a ≤ b ⇒ [a, b] is nonempty
```

Add `(forward)` after the name for cheap rules that should be applied as soon as facts arrive.

### Giac

Giac comes from the npm package `@basthon/xcas-wasm`, pinned to an exact version in `package.json`. Its loader needs two small changes (receive the binary from outside instead of fetching it by URL, which `file://` forbids). They are not stored as a modified copy: `scripts/prepare-giac.mjs` applies them to the untouched package at every build and writes the result to `dist/giac/`.

Each change must match the upstream file exactly once. If a new version of the package no longer matches, the build stops and says which change failed, instead of producing a broken Giac. Upgrading Giac is therefore: bump the version, run `npm install`, run `npm test`.

`dist/` is generated and not versioned.

## Known limitations

- The base holds about 20 theorems: just what the scenarios need.
- Integer reasoning is rounding plus case splits on `≠` (at most 16 per question): some systems with no integer solution, but rational ones, stay Unknown. The Omega test would be complete.
- Non-linear relations are only decided when the non-linear parts cancel out or are bounded by known facts: `x² - 1 ≠ 0` stays Unknown for `x ∈ ℝ ∖ {-1, 1}` (factorization not used yet).
- Examples (Independent) are only searched among simple numbers, for objects declared in a number set or an interval.
- Not implemented yet: set-builder notation, tuples, relations, `Group(…)`, symbolic equality and inequality checks through Giac.
- `Unset` is implemented but not covered by the scenarios.
- The notebook was tested in Chromium; not yet in Firefox or Safari.
- The kernel timeout is implemented but not covered by an automated test.

## License

GNU GPL v3, like Giac. Giac's license is copied to `dist/giac/LICENSE` at build time.
