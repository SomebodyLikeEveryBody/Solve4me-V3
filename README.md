<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <img src="assets/logo.svg" alt="Solve4Me" height="64">
  </picture>
</p>

# Solve4Me — feasibility prototype

A console that handles **generic** mathematical objects, reasons with a **theorem base** and answers **True / False / Independent / Unknown**, with a justification for each answer. This prototype validates the architecture.

→ [Try it here !](https://somebodylikeeverybody.github.io/Solve4me-V3/)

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
| `Let E ⊆ ℝ`, `Let F ⊊ E` | `Let E subseteq RR` (or `subset`), `Let F subsetneq E` | generic part (proper part) of a set |
| `Let G : Set` | same | generic object of a given sort |
| `Let a := 3` | same | definition |
| `Assume f is continuous` | same | hypothesis added later |
| `x ∈ ℝ ?` | `x in RR ?` | question |
| `why x ∈ ℝ` | same | question with its proof; for an Independent answer, the two examples and the hypotheses on the objects involved |
| `about x` | same | what is known about `x`: its declaration or definition (`D_f`, `Im_f` for a function), then each hypothesis that mentions it, with its statement number |
| `about x, all` | same | the same, then the **possible values** of `x` and the facts the engine deduced about it, each with its justification (`n ∈ {-1, 1}   [Solutions in ℤ of n^2 = 1]`) |
| `2*a` | same | evaluation: exact value, simplified |
| `approx(√2)`, `approx(√2, 30)` | `approx(sqrt(2), 30)` | decimal value, n significant digits (10 by default); a complex number has its real part and the coefficient of ⅈ approximated separately, each with n digits: `approx(√2 + πⅈ, 3)` = `1.41 + 3.14ⅈ` |
| `round(√2, 3)` | `round(sqrt(2), 3)` | exact rounding at the n-th decimal place (0 by default), part by part for a complex number; also `floor`, `ceil` (real numbers only) |
| `√x`, `π` | `sqrt(x)`, `pi` | also `exp ln sin cos tan abs` |
| `arcsin(x)`, `arccos(x)`, `arctan(x)` | `asin(x)`, `acos(x)`, `atan(x)` | inverse trigonometric functions: `arcsin` and `arccos` need `-1 ≤ x ≤ 1`, with images `[-π/2, π/2]` and `[0, π]`; `arctan` goes from ℝ to `]-π/2, π/2[`; `arcsin(1/2)` gives `π/6` |
| `ⅈ`, `2ⅈ`, `√3ⅈ`, `(1 + √2)ⅈ` | none | imaginary unit; `i` stays free for the user's own objects |
| `ⅇ`, `3ⅇ`, `ⅇ^2` | `exp(1)` | Euler's number; `e` stays free for the user's own objects |
| `2π`, `3ⅇ`, `2πⅈ` | `2*pi`… | a coefficient written before a constant (`π`, `ⅇ`, `ⅈ`) multiplies it, as on paper; `√2π` is `√2·π` (write `√(2π)` for the other reading) |
| `\|x\|` | `abs(x)` | absolute value (modulus in ℂ); nests: `\|a - \|b\|\|` |
| `Unset E` | same | cascading removal |
| `factor(x^4 - 4) over ℚ` | `… over QQ` | computer algebra, explicit field |
| `𝒫(E)`, `𝓕_A(A → B)`, `𝓕(A → B)` | `Pow(E)`, `App(A -> B)`, `Fun(A -> B)` | maps, functions |
| `Let f := ƒ(A → B, x ↦ g(x))` | `Let f := fn(A -> B, x \|-> g(x))` | function given by its sets and its rule, see [Functions](#functions-defined-by-a-rule) |
| `Let f := ƒ(x ↦ g(x))`, `ƒ(x ↦ g(x) within ℂ → ℂ)` | `fn(x \|-> g(x))` | sets deduced (within ℝ → ℝ by default) |
| `Let f(x) := g(x)` | same | short for `Let f := ƒ(x ↦ g(x))` |
| `ƒ(x ↦ x^2 if x < 0, 2x + 1 if 0 ≤ x < 3, 7 otherwise)` | same | a rule by pieces; `otherwise` (the other x) is optional |
| `D_f` | `dom(f)` | the elements that have an image by f |
| `Im_f` | `im(f)` | the image of f, `f(D_f)` |
| `Src_f`, `Tgt_f` | `src(f)`, `tgt(f)` | the start set and the arrival set of f (source, target), from its rule or its declaration `f ∈ 𝓕(A → B)` |
| `ƒ(A → B, f)`, `f\|_A`, `f\|_A → B` | `fn(A -> B, f)`, `f\|_A`, `f\|_A -> B` | the rule of f with other sets: restriction or extension (`f\|_A` keeps the arrival set of f) |
| `f(A)`, A a set | same | the image of A by f |
| `2ℤ`, `2ℤ + 1`, `ⅈℝ₊`, `πℤ + π/2` | `2ZZ`, `2ZZ + 1`… | a set multiplied by a number and shifted, `a·S + b = {a·s + b \| s ∈ S}`: `x ∈ a·S + b ⇔ (x - b)/a ∈ S`. `ℝ + 1` is refused (it is ℝ itself: `ℝ ∖ {1}` is meant) |
| `A + B`, `A - B` (two sets) | same | the sums `{a + b \| a ∈ A, b ∈ B}` and the differences `{a - b}` (Minkowski), see [Sums of sets](#sums-of-sets-and-periodic-sets) |
| `]π/6, 5π/6[ + 2πℤ` | `]pi/6, 5pi/6[ + 2piZZ` | a periodic set, `I + pℤ`: the interval I repeated every p |
| `{x ∈ A \| P}` | `{x in A \| P}` | the elements of A for which P holds; x is bound |
| `{g(n) \| n ∈ S}` | `{g(n) \| n in S}` | the values of g(n) for n in S: `{n^2 + 1 \| n ∈ ℕ}`; listed for a finite S, `a·S + b` for an affine g (`{2k + 1 \| k ∈ ℤ}` is `2ℤ + 1`) |
| `Re(z)`, `Im(z)` | same | real part, imaginary part |
| `a < b ≤ c` | same | a chain: `a < b ∧ b ≤ c` |
| `2x`, `3x^2`, `2(x + 1)` | same | a number written right before what it multiplies |
| `2 cos(x)`, `π cos(x)`, `a b`, `1/2 x^2` | same | a space between two factors is a product, read like `·` from left to right: `1/2 x` is `(1/2)·x`, while `1/2x`, glued, is `1/(2·x)`; `ab` is a name, `x -y` a subtraction. Refused: two numbers (`2 3`), two functions (`f g`: the composition will be `∘`), two sets (`ℝ ℤ`), and `cos x` (write `cos(x)`) |
| `ℝ₊`, `ℝ*`, `ℝ₊*` (also for ℕ, ℤ, ℚ; `ℂ*`) | `RR+`, `RR*`, `RR+*` | non-negative, non-zero, positive elements: `ℝ₊ = [0, +∞[`, `ℝ* = ℝ ∖ {0}`, `ℝ₊* = ]0, +∞[`, `ℤ₊ = ℤ ∩ [0, +∞[`, `ℕ₊ = ℕ`. `ℂ₊` does not exist (no order on ℂ). In ASCII the mark is read as such only when no operand follows (`RR + 1` is an addition, refused) |
| `∅`, `+∞`, `-∞`, `ⅈ` | `oo`, `+oo`, `-oo` | empty set, infinity (interval bounds: `[0, +∞[`, `]-∞, 3]`), imaginary unit (`i` stays free for the user's objects) |
| `solve P`, `solve P for x`, `solve(P)` | | solutions of an equation or inequality, see below |
| `nsolve P`, `nsolve P, n`, `nsolve(P, n)` | | certified decimal solutions, `n` significant digits |
| `ℝ ∖ {1}`, `A ∪ B`, `A ∩ B` | `RR \ {1}`, `A union B`, `A inter B` | set difference, union, intersection. `-` between two sets is not the set difference but `{a - b}` (above); `ℝ - {1}` is refused with a hint to `ℝ ∖ {1}` |
| `∈ ∉ ⊆ ⊊ ≤ ≥ ≠ ∧ ∨ ¬ ⇒ ∀` | `in notin subseteq subsetneq <= >= != and or not => forall` | `⊆` is the inclusion in the broad sense, `⊊` the strict one; `⊆` and `subset` are accepted for `⊆`, which is how it is shown |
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
src/core/deciders.ts   exact decision procedures (rationals, ℕ ⊆ ℤ …)
src/core/intervals.ts  rigorous enclosures of closed real expressions (π, √, exp, ln, sin, cos, tan…)
src/core/linear.ts     linear arithmetic: Gaussian and Fourier-Motzkin elimination
src/core/closure.ts    membership in ℕ, ℤ, ℚ, ℝ, ℂ from the structure of an expression
src/core/setcompare.ts equality and inclusion of sets of numbers, by cutting ℝ
src/core/signs.ts      sign rules: sign of a product, quotient, power… from its parts
src/core/solve.ts      solve and nsolve: solutions among the values the unknown can take
src/core/trig.ts       trigonometric equations and inequalities, solved exactly
src/core/nsolve.ts     nsolve beyond polynomials: certified roots by interval arithmetic and derivatives
src/core/periodic.ts   sums of sets (A + B), periodic sets I + pℤ, numbers r + s·π
src/core/variations-table.ts   a table of variations as data, and as text for the console
src/core/plot.ts       graphs: the rule evaluated in floating point, sampling, the window in y
src/core/limits.ts     limits by rules (continuity, operations, indeterminate forms), then Giac
src/core/realroots.ts  real roots isolated and rounded exactly (Sturm's theorem, rational arithmetic)
src/core/lattice.ts    sets of integers (a·ℤ + b) compared by their residues
src/core/functions.ts  rules x ↦ g(x): parts, conditions of definition, images of intervals
src/core/prover.ts     forward chaining ("forward" rules), backward chaining,
                       contradictions, four-valued decision
src/core/witness.ts    search for two examples (→ Independent)
src/core/engine*.ts    the engine, in six layers, each class extending the one before:
                       engine-core.ts (context, definitions, operators, domains, roundings),
                       engine-sets.ts (a·S + b, lattices, sets in comprehension, images {g(n) | n ∈ S}),
                       engine-functions.ts (ƒ(…): D_f, Im_f, pieces, restrictions, equality),
                       engine-analysis.ts (lim, ∂), engine-variations.ts (tables of variations, monotonicity, max, min),
                       engine.ts (statements, questions, factoring; the Engine class);
                       engine-helpers.ts (proofs as text, term shapes), errors.ts (S4MError)
src/core/setup.ts      engine with the standard theorem base loaded
src/cas/giac.ts        Giac: translation, factorisation per field
src/cli/main.ts        terminal console (Node-specific)
src/cas/giac-runtime.ts   starts Giac from its two pieces, whatever the environment
src/cas/giac-node.ts      Giac provider for Node (reads dist/giac/)
src/web/                  the notebook: worker.ts (kernel), kernel.ts (page side),
                          main.ts (cells, keyboard, save/open), index.html, style.css
theorems/base.s4m      theorem base, written in S4M syntax
scripts/prepare-giac.mjs  builds dist/giac/ from the npm package (see below)
.github/workflows/pages.yml  builds, tests and publishes the notebook on GitHub Pages
assets/                   logo: icon.svg (favicon), logo.svg, logo-dark.svg; built by
                          scripts/logo.py (Inter typeface, outlined), embedded in the notebook
```

Only `src/cli/` and `src/cas/giac-node.ts` depend on Node; the notebook reuses the rest unchanged.

### Notebook (browser)

- **Kernel in a worker.** The engine runs in a Web Worker, started from a Blob URL (allowed under `file://`, unlike `new Worker('file.js')`). A cell taking more than 15 s (`?timeout=` in the URL to change it) stops the worker: the kernel restarts and its state is lost, as when a Jupyter kernel dies.
- **Giac on demand.** `giac.js` (18 MB: Giac's loader and binary in base64) is loaded with a `<script>` tag the first time a computation needs it, then handed to the worker. A `<script>` tag works under `file://`; `fetch()` does not.
- **Execution model.** As in Jupyter, cells run in the order you run them and the kernel keeps the state. *Run all* restarts the kernel and runs every cell from the top. Unlike Jupyter, it does not stop at a failing cell: a failed statement leaves the context untouched, so later cells are unaffected.
- **Statement numbers.** Every statement run gets a number, counted from the kernel start, and shown in grey in front of its result; the cell's prompt shows the range, e.g. `[1-2]:`. Messages refer to these numbers: `y ≠ 1 from statement 1`, `[hypothesis, statement 3]`. Running a cell again gives its statements new numbers, while facts keep the number of the statement that created them. Comments and empty lines are not numbered. The interactive console shows the next number in its prompt (`[3] s4m>`); a script run with `node dist/s4m.cjs file.s4m` refers to the lines of the file instead (`from line 4`).
- **Copying.** Hovering a result shows a `⧉` button that copies the statement and its result, with its number (`[3] why a = b` then the answer, indented); `⧉` in the cell toolbar, or `Ctrl+C` when the cell is selected (blue bar), copies the whole cell the same way, comments and blank lines included. Any part of a result can also be selected and copied with `Ctrl+C`.
- **Wide results.** A result wider than the page (a long table of variations, a long number) gets a horizontal scrollbar of its own; the page keeps its width.
- **Saving.** The notebook is autosaved in the browser (localStorage); *Save* / *Open* use a `.s4m.json` file.
- **Online.** The notebook is published on GitHub Pages by `.github/workflows/pages.yml`: at every push to `main`, GitHub installs the exact dependencies (`npm ci`), builds and runs the whole test suite (`node scripts/build.mjs --test`), and publishes `dist/web/` only if every test passes. `dist/` is never committed, so the page online is always built from the sources of the commit. To turn it on once: *Settings → Pages → Source: GitHub Actions*. The page works the same over `https://` as from a file.
- **Version.** The bottom of the help shows the version and the time of the build (`Solve4Me 0.1.0 · built 2026-12-30 12:42 UTC`): a quick way to check that the browser is not showing an old page from its cache (`Ctrl+Shift+R` reloads it).

### How a question is decided

1. **Direct computation**, when the proposition only involves numbers: `1/2 ∈ ℕ`, `0 ≤ 1`. Closed expressions that are not rationals (`π`, `√2`) are compared through **interval arithmetic**: each side is enclosed between two rationals at 10⁻⁴⁰, and the comparison is proved when the enclosures do not overlap (`42.5 > π` because π ≤ 3.1416). When they overlap (as for two equal values), nothing is concluded at this step. `exp`, `ln`, `sin`, `cos` and `tan` are enclosed too, by their Taylor series with the remainder bounded (Lagrange), after reducing the argument (by a multiple of 2π for `sin` and `cos`): `cos(2) < 1/2`, `ln(10) > 2.3`.
2. **Linear arithmetic.** A relation whose sides are linear combinations of objects (`x ≠ y`, `x - y ≠ 0`, `2x + y ≤ 3`, `x < z`) becomes a constraint `c₁·x₁ + … + cₙ·xₙ + k ⋈ 0` with exact rational coefficients; a non-linear sub-term (`x²`, `√x`, `f(x)`) is an object of its own, so `x² + 1 > x²` is still linear. A proposition is proved when the known facts together with its negation have no solution: equalities are eliminated first (`a = b + 2` replaces `a` everywhere), then inequalities by Fourier-Motzkin elimination; a system with `≠` facts has no solution exactly when the system without them has none, or forces one of them to be an equality. Each derived constraint remembers the facts it comes from, so `why x < y + 1` lists `x < z` and `z ≤ y + 1`. Only the facts linked to the question's objects are used. The same procedure runs inside proofs and on every new fact, which detects contradictions (`Assume b > a` after `Assume a = b + 2`). Integers have the properties of reals and more: a constraint whose objects are all proved integers (`n ∈ ℤ`, `n ∈ ℕ`, or sums, products and powers of such) is rounded, with coprime integer coefficients. So `n > 2` gives `n ≥ 3`, `2i ≤ 5` gives `i ≤ 2`, `2n + 4m = 3` and `0 < k < 1` are impossible; an integer `p ≠ 3` is split into `p ≤ 2` or `p ≥ 4` when needed (`p ≠ 3 ∧ 3 ≤ p ≤ 4` gives `p = 4`). When possible the proof shows the rounding as a step of its own, `n ≥ 3   [Integer rounding: n ∈ ℤ ∧ n > 2 ⇒ n ≥ 3]`, under which come `n ∈ ℤ` and `n > 2`; otherwise it is labelled `Linear arithmetic, with integer rounding`. Rounding is only tried when the reals are not enough. Before giving up, the sign of each non-linear term of the question is looked for with the theorems (`0 ≤ |a|`) and given to the computation as a fact: `|u - 1| + 1 > 0` is then True. The **bounds of cos and sin** are given the same way, for a real argument: `-1 ≤ cos(u) ≤ 1`, so `cos(x) = 42` is False (`cos(x) ≤ 1   [Bounds of cos: -1 ≤ cos(u) ≤ 1 for u ∈ ℝ]`) and `2·sin(x) + 3 > 0` True.
3. **Number sets.** `ℕ ⊊ ℤ ⊊ ℚ ⊊ ℝ ⊊ ℂ`, each closed under its operations: ℕ under `+ ·`, ℤ under `+ − ·`, ℚ and ℂ under `+ − · /`, ℝ also under `π`, `√a` (a ≥ 0), `exp`, `sin`, `cos`, `abs`, `ln a` (a > 0) and the roundings (`round(x)` is in ℤ, `round(x, 2)` in ℚ), with natural powers everywhere. So `c ∈ ℝ` gives `c/2 ∈ ℝ`, and `a ∈ ℤ`, `b ∈ ℕ` give `a + b ∈ ℤ`. The proof lists the memberships and conditions used (`2 ≠ 0`). This only proves: an expression not shown to be in a set may still be in it. It also runs inside proofs, so a theorem premise like `x + 1 ∈ ℝ` is met directly. An object in a finite set, `x ∈ {a, b, …}`, is True if `x = a` for one element, False if `x ≠ a` for each of them.
4. **Equality and inclusion of sets of numbers.** For sets built from ℕ ℤ ℚ ℝ ℂ, intervals and finite sets with rational bounds and elements, by ∪, ∩ and ∖: such a set cannot tell apart two numbers in the same part of ℝ (between two consecutive bounds or elements) and of the same kind (natural, negative integer, non-integer rational, irrational; non-real complex outside ℝ). So ℝ is cut at every bound and element, each cut point is tested exactly, each open part once per kind of number it contains. `ℝ₊ ∩ ℤ = ℕ` is True; `ℤ = ℕ` is False with a counterexample (`-1 ∈ ℤ but -1 ∉ ℕ`), as is `E ⊆ ]0, 2]` (`0 ∈ … but 0 ∉ ]0, 2]`); for `ℚ = ℝ`, `ℝ contains irrational numbers, ℚ does not`. Finite sets are listed: `[0, 3[ ∩ ℕ = {0, 1, 2}`. A strict inclusion `A ⊊ B` is `A ⊆ B ∧ A ≠ B`, both decided this way; as a hypothesis, it gives these two facts. **Sets of integers** built from ℤ, ℕ, `a·ℤ + b`, `a·ℕ + b` (a, b integers) and finite sets, with ∪, ∩, ∖ (and intervals or ℝ as filters), are periodic beyond their cut points: they are compared exactly on the integers between the cuts and on one period, the lcm of the steps, beyond them (`2ℤ ∩ 3ℤ = 6ℤ`, `ℤ ∖ 2ℤ = 2ℤ + 1`, `2ℕ ⊆ ℕ`), and listed in a bounded interval (`2ℤ ∩ [0, 10]`). **Intersections of lattices** `a·ℤ + b ∩ c·ℤ + d` are computed by solving `a·m + b = c·n + d` in integers: by the gcd for rational steps (`2ℤ ∩ 3ℤ = 6ℤ`, `(2ℤ + 1) ∩ (3ℤ + 2) = 6ℤ + 5`), and on the rational parts and the parts in α for numbers `p + q·α`, α irrational (π, ⅇ, `√k`): one point at most for incommensurable steps (`ℤ ∩ πℤ = {0}`, `πℤ ∩ (ℤ + 1/2) = ∅`). **A set in comprehension** whose condition is solved takes its simplest form (`{x ∈ ℝ | x² < 4} = ]-2, 2[`, `{n ∈ ℤ | n² < 10} = {-3, …, 3}`; `|u| ≤ k` and `|u| ≥ k` are split), and is then compared like any other set. **Lattices of any step** (`πℤ`, `(1/2)ℤ`): `a·ℤ + b ⊆ c·ℤ + d ⇔ a/c ∈ ℤ ∧ (b - d)/c ∈ ℤ`, `a·ℤ + b ⊆ ℝ ⇔ a, b ∈ ℝ`, and `ℝ ⊄ c·ℤ + d` with a counterexample.
5. **Sign rules.** The sign of a product, quotient, sum, power, `|a|`, `√a`, `exp a` or `ln a` from the signs of its parts, the parts' signs coming from the facts through linear arithmetic: with `x ≠ 0`, `1/|x| > 0`; with `p > 0` and `q < 0`, `p·q < 0`, `q³ < 0`, `1/p - 1/q > 0`; `x² ≥ 0` for any real. Built into the engine, not written as theorems, for the same reason as the order rules. They also run inside proofs, and for the condition `b ≠ 0` of a division.
6. **Proof** by backward chaining, from facts and theorems (depth 8).
7. **Proof of the negation**, e.g. `n < 3 ⇒ ¬(3 ≤ n)`.
8. **Reasoning by cases.** With a fact `a ∨ b` (a hypothesis `x < 0 ∨ x > 1`, or `u = 0 ∨ v = 0` from `u·v = 0`), `x ∈ {a, b, …}` or `x ∈ A ∪ B` about an object of the question (from a hypothesis or from a solved one, see Factoring), the question is decided in each case: `x = a` (the value put in place of x, then computed: `(-1)^4 = 1`), `x ∈ A`… It is True (or False) when it is so in every case; a case that contradicts the hypotheses is left out. At most 8 cases. `z² > 4` ⇒ `z ∉ [-2, 2]`:
   ```
   z ∉ [-2, 2]   [Reasoning by cases: z ∈ ]-∞, -2[ ∪ ]2, +∞[]
   ├─ z ∈ ]-∞, -2[ ∪ ]2, +∞[   [Solutions in ℝ of z^2 > 4]
   ├─ case z ∈ ]-∞, -2[: z ∉ [-2, 2]   [Definition of an interval: x ∈ [a, b] ⇔ a ≤ x ∧ x ≤ b]
   │  └─ z < -2   …
   └─ case z ∈ ]2, +∞[: z ∉ [-2, 2]   …
   ```
9. **Proof by contradiction**: the proposition is assumed in a copy of the context; if forward chaining reaches a contradiction, the answer is False.
10. **Two examples**: values satisfying every hypothesis, one making the proposition true and the other false → Independent. They are first searched among simple numbers (0, ±1, ±2, 1/2…). `why` gives both, then the hypotheses on the objects of the question (and on the objects they are linked to) that leave it open:
    ```
    Independent
    True for x = 1, y = 2
    False for x = 0, y = 1
    The hypotheses on x and y do not settle it:
    ├─ x ∈ ℝ   [hypothesis, statement 1]
    ├─ y ∈ ℝ   [hypothesis, statement 3]
    ├─ y > 0   [hypothesis, statement 3]
    └─ x < y   [hypothesis, statement 4]
    ```
11. **Examples that are not simple numbers**, for a relation on one object when the simple numbers give only one of the two: the other is looked for among the **solutions** (from `solve`, checked by substitution together with the hypotheses): `x² = 2` is Independent, true for `x = √2`, false for `x = 0`. For an equation `l = r` that `solve` does not handle, with the object declared in ℝ or an interval, a solution is shown to **exist** by the **intermediate value theorem**: `φ = l - r` is evaluated (with enclosures) at the simple numbers and on a grid of step 1/4 in [-4, 4]; if it changes sign between two neighbours a and b and is continuous on [a, b] (built from `+ − · /`, powers, `√`, `exp`, `ln`, `sin`, `cos`, `tan`, `|·|`, and defined on all of [a, b]), there is a solution in ]a, b[. The value itself is not given, only the interval:
    ```
    Independent
    True for some x ∈ ]1, 5/4[: with φ(x) = cos(x) - 1/2, φ(1) ≈ 0.0403 > 0 and φ(5/4) ≈ -0.185 < 0, and φ is continuous on [1, 5/4] (intermediate value theorem)
    False for x = 0
    The hypotheses on x do not settle it:
    └─ x ∈ ℝ   [hypothesis, statement 1]
    ```
12. **Computer algebra**, for an equality still undecided: if Giac simplifies the difference of both sides to 0, it is an identity (`√2·√8 = 4`, `(u + v)² = u² + 2uv + v²`). A difference Giac does not reduce to 0 proves nothing.
13. **Factoring.** A polynomial relation that is still undecided is factored by Giac (over ℚ; for a single object, then over ℝ), the factorization is checked (the difference must simplify to 0), and the factored relation is decided again by the steps above: `x² - 1 ≠ 0` becomes `(x - 1)·(x + 1) ≠ 0`, true from `x ≠ 1` and `x ≠ -1` by the rule of signs. The proof shows it: `x^2 - 1 ≠ 0   [Factorization (Giac): x^2 - 1 = (x - 1)·(x + 1)]`. This runs between statements (Giac is asynchronous), never inside the proof search; it also serves the condition `b ≠ 0` of a division (`1/(x² - 1)`). The same holds for a hypothesis `P ≠ 0` or `P = 0`: its factored form is added as a fact, and the **zero product rule** gives the factors: `x² - 1 ≠ 0` gives `x - 1 ≠ 0` and `x + 1 ≠ 0` (`a·b ≠ 0 ⇒ a ≠ 0 ∧ b ≠ 0`); `t² - 4t + 4 = 0` gives `t - 2 = 0` (`aⁿ = 0 ⇒ a = 0`). A non-linear polynomial equation or inequality on one object, as a hypothesis, is also solved (as `solve` does, with the other hypotheses): `x² = 1` gives the fact `x ∈ {-1, 1}`, `z² > 4` gives `z ∈ ]-∞, -2[ ∪ ]2, +∞[`, `y² = 1 ∧ y > 0` gives `y ∈ {1}`, hence `y = 1`. A product equal to 0 with several factors gives a disjunction, `u·v = 0 ⇒ u = 0 ∨ v = 0`, used by reasoning by cases. A polynomial relation on several objects whose terms are apart (`x² + y² < 1`, not `x·y < 1`) gives, for each object, the relation on it alone when it follows (`x² < 1`, as `y² ≥ 0`), which is then solved: `x ∈ ]-1, 1[`. For an equality, both `x² ≤ 1` and `x² ≥ 1` are tried.
14. Otherwise, **Unknown**.

Before any of this, the question goes through the same **domain checks** as an evaluation: `(u² - 1)/(u - 1) = u + 1 ?` is an error while `u ≠ 1` is not proved. Without it, step 12 would accept an identity that is false at u = 1.

### What is known about an object

`about x` lists what was stated about `x`: its declaration or definition, then each hypothesis that mentions it. `about x, all` adds two things the engine works out:

- **Possible values**: the set of values `x` can take. It intersects the sets `x` is in (declared, or found by solving a hypothesis on `x` alone: `x² < 4` gives `]-2, 2[`) with the bounds of the linear facts, once the other objects are eliminated (Fourier-Motzkin: `x < y` and `y < 3` give `x < 3`), and `x ≠ c`. Integers are listed when they are finitely many. Only the statements that narrow the set are cited:
  ```
  Possible values: x ∈ ]19, 21[   [from statements 3 and 4]
  ```
  (with `x ∈ ℤ`, it is `{20}`). When a hypothesis on `x` cannot be used (`cos(x) > 0`, `x·y > 1`), or another object eliminated is an integer, the set is only an enclosure, and the line says so: `Possible values: within ]1, +∞[, not taken into account: cos(x) > 0`.
- **Deduced**: the facts deduced about `x`, with their justification (a hypothesis written another way, `-y < 0` for `y > 0`, is left out).

For a function, `about f` gives its definition, `D_f`, `Im_f` (`not computed` when it is not), and `Src_f`, `Tgt_f` when they say more. `about f, all` adds its **study**, with its table of variations on Src_f (drawn in the notebook, its justification folded; `variations f` gives the justification in the console too), and never fails: what cannot be computed is said so.

```
s4m> Let q(x) := 1/(1 + x^2)
s4m> about q, all
q := ƒ(ℝ → ]0, 1], x ↦ 1/(1 + x^2))   [definition, statement 1]
D_q = ℝ
Im_q = ]0, 1]
Even: q(-x) = q(x) for every x ∈ D_q   [D_q is symmetric about 0, and q(-x) - q(x) simplifies to 0 (Giac)]
Differentiable on ℝ   [∂q]
x     | -∞       0       +∞
∂q(x) |      +   0   −
      |          1
q     |      ↗       ↘
      | 0                0
Variations: increasing on ]-∞, 0], decreasing on ℝ₊
Local maximum 1 at x = 0.
Maximum 1, at x = 0: q is bounded above by 1.
No minimum: inf Im_q = 0 is not reached (q → 0 at -∞ and at +∞); q is bounded below by 0.
Bounded: 0 < q(x) ≤ 1 for every x ∈ D_q.
```

`f is bounded ?`, `f is bounded above ?`, `f is bounded below ?` (with `on I` for f on a part of Src_f) are decided by the table: True with the best bounds, `0 < q(x) ≤ 1 for every x ∈ D_q`, False with the infinite limit. `f is periodic ?` is True with a period found and proved as for the tables (`w is 2·π-periodic` for `sin(2x) + cos(3x)`), False when the start set is bounded on a side or when f has a limit at ±∞ without being constant, Unknown otherwise. `f is continuous ?` and `f is differentiable ?` (also `on I`) ask it on all of the start set (or of I): False at a point of it where f is not defined (`fn(ℝ → ℝ, x ↦ 1/x)`: not at 0), not differentiable (from ∂f) or jumps (from the limits of its table: `j(1) = -1, limits 1 on the left and -1 on the right`). For a function only declared (`f ∈ 𝓕_A(A → B)`), `f is continuous` stays a property for the theorems. `f is injective ?` (strictly monotone on each interval of the table, with images that do not meet; False with two points of the same image, `p(-1) = p(1) = 1`, or a period), `f is surjective ?` (Im_f against Tgt_f: `-1 ∈ Tgt_p = ℝ but -1 ∉ Im_p = ℝ₊`; a deduced arrival set is the image) and `f is bijective ?`; `f is monotonic on I ?` and `f is constant on I ?`; `f is continuous at a ?` (the limits on the sides in D_f against f(a)) and `f is differentiable at a ?` (with ∂f(a), or the reason from ∂f: `the rate has different limits: -1 on the left, 1 on the right`). `f is even ?` and `f is odd ?` are questions too, decided the same way (False with a number where it fails, `g(-2) = -6 ≠ g(2) = 6`, or a domain that is not symmetric; for a rule by pieces, f is compared with x ↦ f(-x) and with x ↦ -f(-x) as two functions by pieces are, piece against piece). The parity is proved by Giac on a domain symmetric about 0, or refuted by a number (`f(-1) = 3, while f(1) = -1`); the bounds are the best ones (sup and inf of the image), with `<` where they are not reached. When `Im_f` was not computed at the definition, the table gives it (`[from the table of variations]`).

### Solving an equation or an inequality

`solve P` gives the solutions of P in its unknown, among the values the unknown can take; the unknown must be declared. With several objects, `for` says which one is the unknown: `solve x + y = 3 for x` gives `x ∈ {-y + 3}`.

An expression alone, `solve x^2 - 4` or `solve((x^2 - 1)/(x - 1))`, stands for `… = 0`: its zeros, as in Giac (`nsolve` likewise).

**Equations with ln, exp, √** on ℝ are solved by inverting them, once the constants are moved: `2ln(x) - 1 = 0` gives `ln(x) = 1/2`, then `x = ⅇ^(1/2)` (`ln(u) = k ⇔ u = ⅇ^k`); `exp(u) = k ⇔ u = ln(k)` for k > 0 (no solution for k ≤ 0); `√u = k ⇔ u = k²` for k ≥ 0. A product equal to 0 loses its factors that never vanish (`exp(…)`, a nonzero number) and is split into the others: `x·exp(x) = 0` gives `{0}`.

**Rational equations and inequalities** (`1/x = 42`, `(x - 1)/(x + 2) ≥ 0`): the denominators as written must not be 0, their roots are taken out (`(x² - 1)/(x - 1) = 0` gives `{-1}`, not `{-1, 1}`); then, on one fraction `A/B ⋈ 0`, an equation is `A ⋈ 0 ∧ B ≠ 0` and an inequality `A·B ⋈ 0 ∧ B ≠ 0` (same sign where `B ≠ 0`), solved as a polynomial.

- `Let x := 42`: the value is tested, `{42}` or `∅`.
- `Let x ∈ {1, 2, 3}`: each element is tested, exactly.
- `Let x ∈ ℝ` (ℕ, ℤ, ℚ, ℂ): a polynomial equation is solved by Giac. Each root is checked by substitution, then kept only if it lies in the number set (`3/2 ∉ ℤ`, `-3 ∉ ℕ`, `ⅈ ∉ ℝ`) and satisfies the hypotheses on x (`Assume x > 0` removes `-2` from the solutions of `x² = 4`).
- An inequality (`<`, `≤`, `>`, `≥`, `≠`) is solved on ℝ with a sign table: the real roots, and the numbers the hypotheses compare x with, cut ℝ into intervals; one exact test value per interval gives the sign there. In ℤ or ℕ, a bounded set of solutions is listed (`n² < 10` gives `{-3, …, 3}`); otherwise it is written as an intersection with ℤ.

The result is a set (`{-2, 2}`, `]-∞, -1[ ∪ ]1, +∞[`, `ℝ ∖ {-2, 2}`, `∅`), with its justification written like a proof:

```
s4m> solve x^2 + x - 3 = 1
x ∈ {(-√17 - 1)/2, (√17 - 1)/2}   [Solutions in ℝ of x^2 + x - 3 = 1]
├─ x^2 + x - 3 = 1 ⇔ x^2 + x - 4 = 0   [Rearranged: everything on one side]
└─ x^2 + x - 4 = 0 ⇔ x ∈ {(-√17 - 1)/2, (√17 - 1)/2}   [Quadratic formula: Δ = b² - 4ac = 17 > 0: two real roots, x = (-b ± √Δ)/(2a)]
```

When solutions are irrational, a second line gives their decimal values to 4 significant digits, to see the orders of magnitude: `≈ ]-∞, -1.618[ ∪ ]0.618, +∞[`. It is for reading only; the result is the exact set.

`solve(P)` is the same set as a value: `Let S := solve(x² = 4)` defines `S` as `{-2, 2}`.

Only exact solutions are given: when Giac has none (degree 5 and more, in general), `solve` refuses and suggests `nsolve`.

**Trigonometric equations and inequalities**, for x ∈ ℝ (or an interval), are solved exactly:

- `f(u) ⋈ c` with f = sin, cos or tan, u affine in x (`2x + π/3`) and c a real constant; with α = arcsin(c) (arccos, arctan), exact for the known values (`π/6`, `π/4`, `2π/3`…), `arcsin(1/3)` otherwise: `sin(u) = c ⇔ u ∈ (2πℤ + α) ∪ (2πℤ + π - α)`, `cos(u) = c ⇔ u ∈ (2πℤ + α) ∪ (2πℤ - α)`, `tan(u) = c ⇔ u ∈ πℤ + α`; two families that make one are merged (`sin(x) = 0`: `πℤ`). Beyond -1 and 1, sin and cos give `∅` or ℝ (`Bounds of sin`).
- An inequality gives an interval on one period, repeated: `sin(x) > 1/2` gives `]π/6, 5·π/6[ + 2πℤ`, `cos(x) > 0` gives `]-π/2, π/2[ + 2πℤ`, `tan(x) > 1` gives `]π/4, π/2[ + πℤ`.
- A polynomial in `t = sin(u)` (cos, tan): `2sin(x)^2 - sin(x) - 1 = 0` is solved in t (`t ∈ {-1/2, 1}`), then each `sin(x) = t`. An inequality only when it is of degree 1 in t (`2cos(x) + 1 < 0`).
- `sin(u) = sin(v)`, `cos(u) = cos(v)`, `sin(u) = cos(v)` (as `sin(π/2 - v)`), with u, v affine in x.
- When x lies in a bounded interval (its declaration, or hypotheses), the solutions there are listed: with `Let y ∈ [0, 2π]`, `solve sin(y) = 1/2` gives `{π/6, 5·π/6}` and `solve sin(y) > 1/2` gives `]π/6, 5·π/6[`.
- As a hypothesis, such a relation on one object is solved too: `Assume sin(w) = 1/2` with `w ∈ [0, π]` gives the fact `w ∈ {π/6, 5·π/6}`.

```
s4m> solve sin(x) = 1/2
x ∈ (2πℤ + π/6) ∪ (2πℤ + 5·π/6)   [Solutions in ℝ of sin(x) = 1/2]
├─ sin(x) = 1/2 ⇔ sin(x) = sin(π/6)   [Known value: sin(π/6) = 1/2]
└─ sin(x) = sin(π/6) ⇔ x ∈ (2πℤ + π/6) ∪ (2πℤ + 5·π/6)   [Equal sines: sin a = sin b ⇔ a ∈ 2πℤ + b ∨ a ∈ 2πℤ + π - b]
```

`nsolve P`, `nsolve P, n` (and `nsolve(P, n)` as a value) give certified decimal solutions with `n` significant digits (10 by default), on ℝ, ℚ, ℤ, ℕ or a finite set. The real roots of the polynomial are counted by Sturm's theorem and isolated by halving intervals, all in exact rational arithmetic (no floating point, no Giac); each root is then rounded once both ends of an interval holding it round to the same decimal, so every digit given is right. Inequalities use the same sign table as `solve`, on these roots. Like `approx`, the result is a set of exact decimals, another set than the exact one: `nsolve x^5 - x + 1 = 0` gives `x ∈ {-1.167303978}`. `nsolve` works when exact solutions exist too (`nsolve x^2 = 2` gives `{-1.414213562, 1.414213562}`). Not yet in ℂ. With other objects than the unknown, equations of degree 1 only.

**Beyond polynomials** (`cos(x) = x`, `exp(x) = 3 - x`), `nsolve` gives the exact solutions approximated when `solve` finds them, and otherwise certified decimal values on a **bounded interval**: the bounds of x (its declaration or hypotheses: `Let x ∈ [-3, 3]`), or a bound the equation gives when it is `x = g` with g bounded (`x = cos(x)` gives `[-1, 1]`), x being isolated first when it appears alone, times a number, outside the bounded functions (`x + cos(x) = 0` is `x = -cos(x)`, `2x - sin(x) = 1` is `x = sin(x)/2 + 1/2`, in `[0, 1]`). `solve`, which gives exact solutions only, points to `nsolve` for such equations. Without one, `nsolve` asks for it: the user chooses where to look. With `φ = left side - right side`:

1. [A, B] is cut into pieces; on each, φ is enclosed (interval arithmetic, with `exp`, `ln`, `sin`, `cos`, `tan`, `arcsin`… enclosed by their Taylor series with a bounded remainder). If 0 is not in the enclosure, there is no solution on the piece.
2. Otherwise φ' (by Giac) is enclosed on the piece: if it does not vanish, φ is strictly monotonic, and if φ changes sign between the ends there is **exactly one** solution, narrowed by bisection until both ends round to the same decimal.
3. A zone left undecided is checked exactly: a value c there (a solution from `solve`, or a simple number, a simple multiple of π) with `φ(c) = φ'(c) = … = φ^(k-1)(c) = 0` (Giac) and `φ^(k)` of constant sign on the zone (k from 2 to 4) is a **multiple root**, the only solution there: `nsolve exp(w - 1) = w` gives `{1}`, a double root.
4. Anything still undecided is an error that gives the certified roots and the zones left, so that the interval can be narrowed:

```
s4m> nsolve cos(x) = x
x ∈ {0.7390851332}   [Certified solutions in ℝ of cos(x) = x, 10 significant digits, with φ(x) = cos(x) - x]
├─ search in [-1, 1]   [From x = cos(x), and cos(x) lies in [-1, 1]]
├─ a solution, rounded to 0.7390851332   [Exactly one in [-1, 1]: φ(-1) > 0, φ(1) < 0 and φ' < 0 there (intermediate value theorem, strict monotonicity)]
└─ no other solution in [-1, 1]   [Interval arithmetic: φ ≠ 0 on every other piece]

s4m> Let z ∈ [0, 10]
s4m> nsolve tan(z) = z
nsolve: cannot certify every solution in [0, 10].
Certified: z ≈ 0, z ≈ 4.493409458, z ≈ 7.725251837
Not certified: [1.570796326, 1.570796333] (the equation is not defined at some point there), …
Restrict z to exclude these zones.
```

**Inequalities** (`<`, `≤`, `>`, `≥`, `≠`) use these certified roots: φ is continuous and does not vanish between two consecutive roots, so it keeps its sign there, read on one test value per piece (a sign table, as for polynomials). The ends of the intervals are the roots, rounded; a double root is seen as such (`exp(w - 1) > w` on `[0.5, 2]` gives `[0.5, 1[ ∪ ]1, 2]`). When the bound comes from the equation alone (`x = cos(x)`), there is no root outside it, and the sign there is read the same way, up to ±∞:

```
s4m> nsolve cos(y) < y
y ∈ ]0.7390851332, +∞[   [Approximate solutions in ℝ of cos(y) < y, 10 significant digits, with φ(y) = cos(y) - y < 0]
├─ search in [-1, 1]   [From y = cos(y), and cos(y) lies in [-1, 1]]
├─ a solution, rounded to 0.7390851332   [Exactly one in [-1, 1]: …]
├─ no other solution in [-1, 1]   [Interval arithmetic: φ ≠ 0 on every other piece]
└─ sign of φ: ]-∞, 0.7390851332[: +, 0.7390851332: 0, ]0.7390851332, +∞[: −   [Sign table: φ is continuous and does not vanish between the roots; one test value per interval]
```

`nsolve sin(x) = 1/2` on ℝ says that the solutions are infinitely many, and gives them exactly.

### Sums of sets and periodic sets

`A + B = {a + b | a ∈ A, b ∈ B}` and `A - B = {a - b | a ∈ A, b ∈ B}`, as `2ℤ + 1` already was (a number is the set of one number). It is not the set difference: that is `A ∖ B` (ASCII `A \ B`). `-` does not undo `+` in general (`([0, 1] + [0, 1]) - [0, 1] = [-1, 2]`), but it does for a shift: `(2ℤ + 1) - 1 = 2ℤ`. Since `ℝ - {1}` used to mean `ℝ ∖ {1}`, a finite set on the right of `-` is refused, with a reminder: `ℝ - {1}: write ℝ ∖ {1} (ASCII: \). ℝ - 1 means Minkowski's difference {a - 1 | a ∈ ℝ}: every element minus every element, as [2, 5] - 1 = [1, 4] and [0, 3] - [0, 1] = [-1, 3]`. An interval is shifted and scaled as a set: `[2, 5] - 1 = [1, 4]`, `2·[0, 1] = [0, 2]`.

Computed: intervals between themselves (`[0, 1] + [2, 3] = [2, 4]`), a finite set and any set (each element added: `{0, 1} + 2ℤ = 2ℤ ∪ (2ℤ + 1)`), and an interval (or a union of intervals) plus a lattice `pℤ + b`, which gives a **periodic set** `I + pℤ`: I repeated every p, moved so that its middle lies in `[-p/2, p/2[`, and ℝ when I is at least p long (`[0, 3π] + 2πℤ = ℝ`). Other sums are refused with a message. A number is in `I + pℤ` when `x - k·p ∈ I` for some integer k, found with enclosures (`2 ∈ ]π/6, 5π/6[ + 2πℤ`); the intersection with a bounded interval lists the copies of I that meet it (`(]π/6, 5π/6[ + 2πℤ) ∩ [0, 4π] = ]π/6, 5·π/6[ ∪ ]13·π/6, 17·π/6[`). Equality and inclusion of periodic sets are not decided yet.

### Functions defined by a rule

A function has a start set, an arrival set and a rule; an element of the start set may have no image (`1/x` at 0). A **map** is a function in which every element of the start set has an image. `𝓕(A → B)` is the set of the functions from A to B, `𝓕_A(A → B)` the set of the maps.

- `Let f := ƒ([0, 42[ → ℝ, x ↦ 3x)`: the sets are given. The engine computes **D_f**, the elements of the start set that have an image in the arrival set (where the rule has a value: a denominator ≠ 0, √ of a number ≥ 0, ln of a number > 0, a negative power of a number ≠ 0; and, for an arrival set such as `ℝ₊` or an interval, a value in it): `Let r := ƒ(ℝ → ℝ, x ↦ 1/x)` gives `D_r = ℝ*`. Each condition is solved like an equation (`solve`), and the result simplified.
- `Let g := ƒ(x ↦ 2x^2)`: the sets are deduced. The start set is the set of definition within ℝ (the largest set, or the one after `within`: `ƒ(x ↦ √x within ℂ → ℂ)`); the arrival set is the **image**, computed exactly for the usual shapes (affine, second degree as `a·(x - h)² + k`, `1/u`, powers, `√`, `exp`, `ln`, `sin` and `cos`, and chains of them, on each interval of the start set; for sin and cos: `[-1, 1]` on an interval at least 2π long, otherwise the values at the ends and the ±1 reached inside, `ƒ([1, 2] → ℝ, x ↦ cos(x))` has the image `[cos(2), cos(1)]`): `ƒ(x ↦ 1/x)` goes from ℝ* to ℝ*, `ƒ(x ↦ x^2 - 4x + 7)` from ℝ to `[3, +∞[`, `ƒ(x ↦ ln(x))` from ℝ₊* to ℝ. Otherwise the arrival set is the largest one, ℝ, and the engine says so. A deduced function is always a map.
- **Where the values are decides the conditions.** For real values (an arrival set in ℝ), √ needs a number ≥ 0 and ln a number > 0; for complex values (`within ℝ → ℂ`), √ has no condition and ln needs a number ≠ 0: `ƒ(x ↦ √x within ℝ → ℂ)` goes from ℝ, `√(-4) = 2ⅈ`, its image is `ℝ₊ ∪ ⅈℝ₊*`. For a complex start set and real values (`within ℂ → ℝ`), the x whose value is real come from a catalogue: `√x` (ℝ₊), `ln x` (ℝ₊*), and the polynomials with real coefficients, from `Im(P(a + ⅈb))`: `x²` gives `ℝ ∪ ⅈℝ` (`(2ⅈ)² = -4`); `x³` (three lines through 0) is not computed.
- **Images in ℂ**, for ℂ (or ℂ*) as start set: a polynomial of degree ≥ 1 takes every value (ℂ); `√z` gives `{z ∈ ℂ | Re(z) > 0} ∪ ⅈℝ₊`; `exp` gives ℂ*; `ln` gives `{z ∈ ℂ | -π < Im(z) ≤ π}`; `c/(a·z + b)` gives ℂ*. Other rules: not computed.
- **tan**: `D = ℝ ∖ (πℤ + π/2)` (for `tan(a·x + b)`, the numbers `x` with `a·x + b ∈ πℤ + π/2` are taken out), image ℝ. On a bounded interval only the points inside are taken out: `ƒ([0, 4] → ℝ, x ↦ tan(x))` has `D = [0, 4] ∖ {π/2}`, and `[1/3, 1/2]` keeps all its points.
- **Images of sets that are not intervals**: listed for a finite start set (`{0, 1, 2, 3}` by `n ↦ n²`: `{0, 1, 4, 9}`), `a·S + b` for an affine rule on ℤ, ℕ or a lattice (`n ↦ 2n + 1` on ℤ: `2ℤ + 1`), and `{g(n) | n ∈ S}` otherwise (`{n² + 1 | n ∈ ℕ}`). For a number y, `y ∈ {g(n) | n ∈ S}` is decided by solving `g(n) = y` (on its numerator for a fraction) and testing the solutions in S: `11 ∉ {n² + 1 | n ∈ ℕ}`, as `n = ±√10` and `3 < √10 < 4`.
- **Arrival sets ℕ, ℤ, ℚ**: D_f is all of the set of definition when the value is proved to be in the arrival set for any element of it (`ƒ(ℕ → ℕ, n ↦ n² + 1)`: D = ℕ); for `a·x + b` into ℤ or ℕ, `(1/a)·S - b/a` (`ƒ(ℝ → ℤ, x ↦ 2x)`: D = (1/2)ℤ, image ℤ); otherwise D_f is written in comprehension, `{x ∈ ℝ | x² ∈ ℕ}`, and membership is decided number by number.
- When a function is defined, the output gives `D_f` and `Im_f` (the image, `f(D_f)`), or says that the image could not be computed. Both can be used afterwards: `Im_f ⊆ ℝ₊ ?`.
- `Let f(x) := 2x + 1` is short for `Let f := ƒ(x ↦ 2x + 1)`. The variable of the rule is its own: it has nothing to do with an object `x` declared elsewhere. The rule may use defined objects and other functions (`ƒ(x ↦ p(x) - 1)`).
- `f(3)` is computed with the rule; `f(0)` for `x ↦ 1/x` is refused, `f(0) is not defined: 0 ∉ D_f = ℝ*`; `f(t)` for an object t needs `t ∈ D_f` to be proved (as `1/t` needs `t ≠ 0`). In questions, `solve` and hypotheses, `f(t)` is replaced by the rule at t, and the proof says so: `u(t) > 0   [Definition of u: u(x) = 1/x, line 7]` above `1/t > 0` and its proof.
- `f ∈ 𝓕(A → B)`: f goes from A (its start set) and its arrival set is included in B. `f ∈ 𝓕_A(A → B)`: moreover `D_f = A`. `why r ∈ 𝓕_A(ℝ → ℝ)` is False: `D_r = ℝ* ≠ ℝ   [Computation on sets: 0 ∈ ℝ but 0 ∉ ℝ*]`. When f is defined, the facts `f ∈ 𝓕(A → B)` (and `f ∈ 𝓕_A(A → B)` for a map) are added, so that theorems on functions and maps apply.
- `ƒ(x ↦ x^2)(3)` works too, without a name.
- **By pieces**: `x ↦ e₁ if c₁, e₂ if c₂, …, eₙ otherwise`, each condition a proposition on x (`x < 0`, `0 ≤ x < 3`, `x ∈ [0, 1]`, `x ≠ 0`), `otherwise` optional (without it, an x that no piece covers has no image). Each condition is solved; pieces that overlap are accepted only if their values are proved to agree there (the difference of the rules simplifies to 0, or they agree at each point of a finite overlap), otherwise the definition is refused: `the pieces overlap on {1} with different values: at 1, 1 ≠ 2` (a piece with no value at a point of the overlap counts as a different value: `x² if x ≤ 0, 1/x if x ≥ 0` is refused at 0), or `… the engine cannot make sure that their values agree there`. D_f and Im_f are the unions over the pieces. `f(2)` takes the piece whose condition holds (`f(2) = 5, as 0 ≤ 2 < 3   [Definition of f by pieces, line 1]`); `f(t)` for an object takes its piece when the hypotheses decide it, and otherwise a question is decided piece by piece (`Reasoning by cases: the pieces of g`); `solve f(t) = 4` is solved on each piece and the solutions kept where the condition holds.
- `f = g`, for two functions defined by rules: the same start set, the same arrival set, the same set of definition, and the same value at every element of it (the difference of the rules simplifies to 0, by Giac). False with the set that differs, or with a number where the values differ (`a(2) = 8 ≠ 2 = b(2)`). With pieces, the rules are compared wherever a piece of f meets a piece of g: identical (Giac), proved for an x of that part (`|x| = -x` for x < 0), or checked at each point of a finite part; otherwise a number of that part where the values differ is the counterexample (`f(1) = 1 ≠ 3 = h(1)`).
- `Let g := ƒ([0, 1] → ℝ, f)` gives g the rule of f with other sets (a restriction, or an extension: `ƒ(ℝ → ℝ, u)` for `u : x ↦ 1/x` has `D = ℝ*`); D_g is computed again. `f|_A` is the restriction to A with the arrival set of f, `f|_A → B` with the arrival set B.
- `f(A)`, for a set A, is the **image** of A: `g(A ∩ D_f) ∩ B`, g the rule, computed like a deduced arrival set: `f([-2, 3]) = [0, 9]` for `x ↦ x²`, `u([-1, 2]) = ]-∞, -1] ∪ [1/2, +∞[` for `x ↦ 1/x`. It is a value: `Let I := f([-2, 3])`, `f([0, 1]) ⊆ ℝ₊ ?`.
- In `solve` and in proofs, replacing `f(t)` by the rule is a step of its own: `v(t) = 7 ⇔ 2·t + 1 = 7   [Definition of v: v(x) = 2·x + 1, line 8]`.

### Limits

`lim(g, x → a)` (ASCII `lim(g, x -> a)`), `lim(g, x → a⁺)` and `lim(g, x → a⁻)` (ASCII `x -> a+`, `x -> a-`: the sign right before `)`), `lim(g, x → +∞)` (`+oo`, `-oo`); `lim(f, a)`, `lim(f, a⁺)` for a function. x stays in the domain, and a must be a limit point of it. A limit without a side is the common limit of both sides: `lim(1/x, x → 0)` has none (`-∞ at 0⁻, +∞ at 0⁺`), and `lim(√x, x → 0)` is refused since √x is not defined on the left of 0 (`write x → 0⁺`). The value can be used (`Let L := lim(…)`, `lim(…) + 1`) or asked about (`lim(sin(x)/x, x → 0) = 1 ?`, `lim(1/x, x → 0⁺) > 1000 ?`); a limit that does not exist is an error then.

The rules, each giving its reason:

1. continuity: the value at a, for g built from functions continuous where they are defined and defined around a;
2. operations on limits, with ±∞ (`+∞ + a number`, `1/0⁺ = +∞`, a number divided by ±∞…), up to the indeterminate forms (∞ - ∞, 0·∞, 0/0, ∞/∞);
3. for these: a rational function (simplified, then its dominant terms at ±∞, or the order of a pole), the known limits (`sin(u)/u`, `tan(u)/u`, `arcsin(u)/u`, `arctan(u)/u`, `ln(1 + u)/u`, `(ⅇ^u - 1)/u` → 1 and `(1 - cos(u))/u²` → 1/2 as u → 0, in a product or a quotient), the compared growths (`xⁿ`, `ⅇ^(k·x)`, `ln(x)^m` at ±∞, and `x^p·ln(x)^q` at 0⁺);
4. comparison: a bounded quantity (sin, cos of anything) times one going to 0 goes to 0, divided by one going to ±∞ goes to 0, plus one going to ±∞ goes to ±∞;
5. oscillation: `c + k·sin(u)` (or cos), k ≠ 0, u → ±∞, has no limit (two sequences give different values): `sin(x)` at +∞, `sin(1/x)` at 0⁺;
6. otherwise Giac's limit, marked `[Computer algebra (Giac)]`.

```
s4m> lim(sin(3x)/x, x → 0)
lim(sin(3·x)/x, x → 0) = 3   [Limit, from both sides]
└─ sin(3·x)/(3·x) → 1 as x → 0   [Known limit: sin(u)/u → 1 as u → 0, with u = 3·x → 0]
```

### Derivatives

`∂f` (ASCII `derivative(f)`, short `deriv(f)`, and `f'`) is the derivative of a function: an application `x ↦ lim (f(x + h) - f(x))/h as h → 0`, from `Src_∂f` (where f is differentiable) to `Im_∂f` (ℝ when the image is not computed, and it says so). At an end of the domain, the number derived is the limit from the only side there is (`[0, 1]`: from the right at 0). `∂f(2)` is `(∂f)(2)`; `∂(f(2))` is the derivative of a constant, 0. `∂^n f` (`derivative(f, n)`), `∂∂f` and `f''` are of order n. `∂f` is then a function like the others: `∂f(3)`, `D_∂f`, `Im_∂f`, `∂f = g ?`, `Let g := ∂f`.

The rule of ∂f comes from the rules of derivation (Giac), on the inside of the domain and of each piece; the rules need more than the conditions of definition at some points (`√u`: u > 0, `|u|`: u ≠ 0, `arcsin u`: -1 < u < 1, `u^p`, p not an integer: u > 0). The points they leave out (finitely many), and the junctions of pieces, are examined with the rate itself, from each side (one side at an end): f is differentiable there when the limits are finite and equal.

```
s4m> Let b := ƒ([0, 1] → ℝ, x ↦ x^2)
s4m> ∂b
ƒ([0, 1] → [0, 2], x ↦ 2·x)   [Derivative of b: differentiable on [0, 1]]
├─ ∂b(x) = 2·x, on ]0, 1[   [Rules of derivation (Giac)]
├─ differentiable at 0, the number derived is 0   [At the end 0 of [0, 1]: the limit from the right of the rate]
│  └─ (b(h) - b(0))/h → 0 as h → 0⁺   [Limit from the right]
└─ differentiable at 1, the number derived is 2   [At the end 1 of [0, 1]: the limit from the left of the rate]

s4m> Let a := ƒ(x ↦ |x|)
s4m> ∂a
ƒ(ℝ* → ℝ, x ↦ |x|/x)   [Derivative of a: differentiable on ℝ*]
├─ ∂a(x) = |x|/x, on ℝ*   [Rules of derivation (Giac); x ≠ 0 for the rules to apply]
└─ not differentiable at 0   [The rate has different limits: -1 on the left, 1 on the right]
```

A function on isolated points (ℕ, ℤ, a finite set) is differentiable nowhere: `∂ƒ(ℕ → ℝ, n ↦ n²)` is defined on ∅. When a value of the rate at a point is not one the derivative's rule gives, it becomes a piece of its own (`x ↦ 0 if x = 0, … otherwise`).

**Of an expression**: `∂(3x^2 + 7)` gives `6·x` when the expression has one object; with several, `∂_x(x^2·y)` (ASCII `derivative(x^2*y, x)`) is the partial derivative, the other objects being constants. The conditions where the rules apply are given: `∂(|y|)` is `|y|/y, for y ≠ 0`. `∂_x^n(g)` (`derivative(g, x, n)`) is of order n. For now, a real variable; the complex derivative comes later.

### Tables of variations

`variations f` (or `variations(f)`) gives the table of variations of f **on its start set**, never on ℝ by default. `variations f on I` (`variations(f, on I)`) studies another function, always named and said so:
- I ⊆ Src_f: the **restriction** `g = f|_I`;
- otherwise f's rule on I, the **extension** of f to I when Src_f ⊆ I (`variations ln on ℝ`: `ln` is not defined on `]-∞, 0]`, written in the table).

The points of the table are the ends of the start set, the points where f is not defined or not differentiable, the junctions of pieces, and the zeros of ∂f: exact by `solve` (factors that never vanish, such as `exp(u)`, set aside), else certified by `nsolve`. Between two of them ∂f is continuous and does not vanish, so one test value gives its sign. At each point: f's value, or the limits from the sides in the domain. `‖` marks a point where f (or ∂f) is not defined, with the limit on each side; `|` a jump.

```
s4m> Let f(x) := x^3 - 3x + 1
s4m> variations f
Variations of f, on its start set ℝ
x     | -∞       -1       1        +∞
∂f(x) |      +   0    −   0    +
      |          3                 +∞
f     |      ↗        ↘        ↗
      | -∞                -1
Local maximum 3 at x = -1; local minimum -1 at x = 1.
No maximum and no minimum: Im_f = ℝ (f → +∞ at +∞, f → -∞ at -∞).
Justification:
…
```

**The zeros of f** are points of the table too, with `0` written on the arrow, as on paper: where f changes sign inside an interval where it is monotone, there is exactly one zero (intermediate value theorem), found by `solve` or certified by `nsolve`. A line gives the sign of f: `Sign: g > 0 on ]-∞, -2[ ∪ ]2, +∞[; g < 0 on ]-2, 2[; g = 0 at x = -2, 2.` (in `about f, all` too), and `f is positive ?` (> 0), `negative` (< 0), `nonnegative` (≥ 0), `nonpositive` (≤ 0), with `on I` if need be, are decided by it.

Below the table: the **local extrema**, at each change of direction, then the **maximum and minimum** of the function studied: those of its image, which the table gives (on each interval, f is continuous and monotone, so it takes every value between those at the ends). They are those of the restriction or the extension when `on` is given: `variations(f, on [-2, 2])` gives `Maximum of g: 3, at x = -1 and x = 2`. A limit at an open end is never called an extremum: `1/(1 + x²)` has `No minimum: Im_q = ]0, 1]: its inf 0 is not reached (q → 0 at -∞ and at +∞)`. In the notebook, the table is drawn (arrows, values at their heights) and the justification is folded under it.

When ∂f vanishes at infinitely many points:
- **f periodic**: a period T is looked for among those of its sin, cos and tan (`2π/|a|` for `sin(a·x + b)`, `π/|a|` for tan, their halves, their least common multiple), proved by Giac (`f(x + T) - f(x)` simplifies to 0) with a start set unchanged by a shift of T. The table is then f's own, on one period `[-T/2, T/2]`, and says so: `f is 2·π-periodic (f(x + 2·π) = f(x)), table on one period [-π, π]`. The extrema hold on all of the start set, in families: `Maximum of f: 1, at x ∈ 2πℤ`; a value found by `nsolve` is given modulo the period (`x ≈ 0.6348668711 (mod 2·π)`). With `on I`, I is studied as it is.
- **∂f periodic with one sign** (`x + sin(x)`: ∂f = 1 + cos(x) ≥ 0, 0 only on `2πℤ + π`): one arrow, f strictly monotone, said under the table.
- otherwise, an error asks for a bounded interval: `Give a bounded interval: "variations f on [0, 2·π]" for example`.

`approx(variations(f))`, `approx(variations(f), n)` (also with `on I`) gives the same table with its numbers as decimals, n significant digits (10 by default, as `approx`): points, values, limits, extrema and the image; rationals stay as they are (`-10`, `1/2`), and the justification stays exact. `approx(variations(f), 4)` for `x ↦ 3x² + 7cos(x) - exp(x)` on `[-10, 10]` gives `Maximum of f: 294.1, at x = -10`. A value of the table is written in its shorter form, Giac's or as it stands: `7·cos(10) - exp(10) + 300` rather than one fraction over `exp(10)`.

`asymptotes f` (`asymptotes f on I`) gives the asymptotes of f and its parabolic branches, each with its justification, from limits: **vertical** `x = a` where a limit of the table is infinite (`x ∈ πℤ + π/2` for tan); at ±∞, **horizontal** `y = L` for a finite limit L, otherwise a = lim f(x)/x and b = lim (f(x) - a·x) give an **oblique** asymptote `y = a·x + b` (a ≠ 0 and b finite) or a **parabolic branch**: of direction (Oy) when f(x)/x → ±∞ (`x²`, `exp`), (Ox) when f(x)/x → 0 (`√x`, `ln`), y = a·x when f(x) - a·x → ±∞ (`x + √x`). The **position** of the curve is given when it is known: `the curve above it`, from the side the limit comes from, or from the sign of lim x^k·(f(x) - a·x - b), k = 1, 2, 3. They are listed in `about f, all` too, and drawn on the graph, dashed, with their equation.

`graph f` (`graph f on I`, `graph(f, on I)`, with the same meaning of `on`) draws the graph of f in the notebook; the console only names it. It is an illustration, not a proof: the curve is sampled with floating-point numbers. What is exact comes from the table of variations: the curve is cut where f is not defined or jumps (a full point at the value, a hollow one at the limit), an infinite limit gives a dashed vertical asymptote, the local extrema are marked with their exact coordinates (`(-1, 3)`). The window is the set studied, or the points of the table with a margin, or two periods for a periodic f, the x-axis then graduated in π/2; in y, poles are left out of the scale. The tables of `variations f` and `about f, all` have their graph too, folded under them (`▸ Graph`). The graph can be explored: the wheel zooms around the pointer (horizontally only with Shift or over the x-axis, vertically only with Ctrl, Alt or over the y-axis), dragging moves the window, a double-click comes back to the first view, and hovering shows the point of the curve with its coordinates (`x = 3.7262, t(x) = 0.6617`). The `⛶` button at the top right of the frame shows it over the whole page, from the window it had; `×` or `Esc` comes back. The curve is sampled again for each window, in the page, and the exact points (cuts, asymptotes, extrema, repeated for a periodic f) follow it.

`max(f)`, `min(f)`, `max(f, I)`, `min(f, I)` give the extremum with where it is reached, or an error that says why there is none; they can be used in an expression (`max(f, [0, 3]) + 1`). `f is increasing on I ?` (`decreasing`, `strictly increasing`, `strictly decreasing`) is decided by the table on I, which must be a part of Src_f: True by the sign of ∂f (`except at 0 where it vanishes` for `x³`, strictly increasing), False with two values that contradict it (`c(-2) = 4 > c(-1) = 1, with -2 < -1`) or a jump the wrong way.

### Evaluating an expression

A line that is not a proposition is evaluated. The result is **exact** (`sqrt(2)*sqrt(8)` gives `4`, `sqrt(12)` gives `2·√3`); a decimal value is only given by `approx(…)`. Rational arithmetic is done by the engine itself; anything else goes to Giac.

Numbers are exact rationals. A decimal is read as such, never as a floating-point number: `2.5` is exactly 5/2, so `0.1 + 0.2 = 0.3 ?` answers True and `round(2.675, 2)` gives `2.68` (floating-point arithmetic gives 2.67). A decimal keeps its writing: `0.33` is shown `0.33`, and a computation on decimals is shown as a decimal when its result is one (`2.5 + 1` gives `3.5`, `0.1 + 0.2` gives `0.3`), as a fraction otherwise (`1/3 + 0.5` gives `5/6`). `approx` or `round` give a decimal display of any number.

A complex result is given in its algebraic form a + bⅈ, the coefficient of ⅈ before it and a radical or a constant after it, as on paper: `1/(1 + ⅈ)` gives `1/2 - ⅈ/2`, the roots of `x^2 + x + 1` are `-1/2 ± ⅈ√3/2`, `(1 + ⅈ)^2` gives `2ⅈ`. These forms can be typed back: `ⅈ√3`, `2ⅈπ`, `ⅈ(1 + √2)`. A power of ⅇ is written `ⅇ^2`, not `exp(2)`.

A product is written as on paper: `x(x + 1)` is `x·(x + 1)` when `x` is a number (declared in a set of numbers, or defined by a value); `f(x + 1)` stays the image of `x + 1` when `f` is a function.

Two different needs, two different tools:

- **`approx(e, n)`** gives the decimal number closest to `e` with `n` **significant digits** (10 by default, up to 1000), as usual in scientific computing: `approx(π, 30)`. The result is itself an exact decimal (`approx(π)` is exactly 3.141592654, so `approx(π) = π ?` is False); half-way cases round away from zero. On a set, it approximates each element and each finite bound, keeping ±∞, ℝ, ℤ…: `approx(S, 3)` gives `]-∞, -1.62[ ∪ ]0.618, +∞[`; like `approx(π)`, that is another set, of exact decimals, and `Let T := approx(S)` keeps it so.
- **`round(e, n)`, `floor(e, n)`, `ceil(e, n)`** are *exact* functions: they round at the `n`-th **decimal place** (0 by default) and return a rational, shown with its `n` decimals: `round(√2, 3)` is exactly `1.414`. `round` rounds half away from zero (`round(5/2)` = 3, `round(-5/2)` = -3).

All four are ordinary functions, usable anywhere: `2*approx(π, 3)`, `round(π, 2) > 3 ?`, `Let d := approx(a)`. Applied to a closed expression they are computed at once: `Let d := approx(π)` defines `d` as the decimal 3.141592654, not as π, and `d` is displayed as a decimal rather than as the fraction 1570796327/500000000. `approx` needs a closed expression; `round`, `floor` and `ceil` of a generic real (`round(x, 2)`) stay symbolic.

Giac's own `floor` uses an approximate value for irrational numbers and may then be wrong. S4M does not rely on it: a value that simplifies to a rational is rounded exactly; otherwise it is evaluated with far more digits than needed, and if it is too close to a rounding boundary for the result to be certain, an error is raised instead of a possibly wrong answer.

Primitive functions are maps with a domain, so evaluating outside it is an error, and so is the engine not being able to prove that the argument is inside:

- `√u` needs `u ≥ 0`, `ln u` needs `u > 0`, a division needs a non-zero denominator;
- `sqrt(-4)` fails and lists the complex square roots; with `Let x ∈ ℝ`, `1/x` fails until `x ≠ 0` can be proved (for instance after `Assume x > 2`);
- a closed complex number is not 0 when its real part or the coefficient of ⅈ is a non-zero rational: `1/(1 + ⅈ)` is computed.

### How proofs are written

`why` should read like a proof written by hand. Every kind of step follows these rules, and new ones must too:

1. **Each line states a proposition as the user would write it.** A hypothesis keeps the user's own words (`p > 0`, even if it is kept as `0 < p` inside); a derived step puts a number on the right (`n ≥ 0`, not `0 ≤ n`); a value defined by a rounding is shown as defined (`d = 3.142`, not `d = 1571/500`). A `False` answer is explained by what is actually proved, its negation: `x > 1 ?` False shows `x ≤ 1`.
2. **Each reason names its rule and states it.** As in a written proof ("by Pythagoras' theorem, …"), a step cites the name of the rule and its general statement; the line itself is the statement applied to the case at hand:
   ```
   y ∉ {1}   [Set difference, right side: x ∈ A ∖ B ⇒ x ∉ B]
   c/2 ∈ ℝ   [Closure of ℝ under division: a, b ∈ ℝ ∧ b ≠ 0 ⇒ a/b ∈ ℝ]
   p·q < 0   [Rule of signs for products: a > 0 ∧ b < 0 ⇒ a·b < 0]
   ```
   The same holds for theorems of the base, for theorems of the user (`[My rule (admitted): …]`) and for the rules built into the engine (sign rules, number sets, finite sets). A computation has a name but no statement; a chain of comparisons is a transitivity, with its links in the order of the chain (`g ≤ d   [Transitivity of ≤: a ≤ b ∧ b ≤ c ⇒ a ≤ c]` above `g ≤ c` and `c ≤ d`; a comparison of plain numbers may close it: `x > 0` from `x > 2` and `2 > 0`); any other linear step says how it follows when that is simple: `Linear arithmetic: the same relation, rearranged`, `a consequence of it`, `the sum of the premises` (possibly `divided by 2`), `≤ and ≠ give <`. An equality proved by linear arithmetic is shown as two inequalities, `d = g   [Antisymmetry of ≤: a ≤ b ∧ b ≤ a ⇒ a = b]` above `d ≤ g` and `g ≤ d`, each with its own proof; an integer rounding is a step of its own (`Integer rounding: n ∈ ℤ ∧ n > 3 ⇒ n ≥ 4`). A rule whose premises include an intermediate fact shows it: `|a| > 0   [Sign of an absolute value: |a| ≥ 0 ∧ a ≠ 0 ⇒ |a| > 0]`, with `|a| ≥ 0` and `a ≠ 0` below it. The statement is cited every time the rule is used.
3. **Everything used is cited**, facts about plain numbers included (`1 > 0`, `2 ≠ 0`, `0 ∈ ℝ`, each `[Exact computation]`): they make the frame of the proof clear. A step that has a proof of its own and was already proved higher in the same proof is not proved again: it is marked `[shown above]`. Integer facts (`n ∈ ℤ`) are cited only when integer rounding was needed.
4. **Premises come in the order they were written.** `a ∧ b ∧ c` gives `a`, `b`, `c` in that order.
5. **Messages are sentences.** `Contradiction: b > a contradicts a = b + 2 in statement 14 (linear arithmetic).` Facts from one statement are grouped: `r ∈ ℤ, r ≠ 3 and 3 ≤ r in statement 9`. When the rejected statement is a plain hypothesis, the proof shown is that of the fact it contradicts.

The rendering is in `renderProof` (src/core/engine-helpers.ts); the wording of each kind of step is next to the code that makes it.

### Proof search

Backward chaining uses **iterative deepening**: every proof of depth 1 is tried, then depth 2, up to 8. A short proof is thus found before the search goes deep into a long, hopeless path. Among the theorems that could conclude a goal, those whose premises are fully determined by it come first. Each question has a budget of 20 000 explored goals, beyond which the answer is Unknown, and a goal shown unprovable is not explored again within the same question.

Algebra (moving terms from one side to the other, simplifying) is deliberately **not** written as theorems: such rules apply to almost every relation and make the search explode. It is done by computation instead: linear arithmetic, interval arithmetic, and Giac for identities. For the same reason, transitivity and the other order rules of ℝ are not theorems either: linear arithmetic decides them. The base only states what it cannot compute (`n ∈ ℕ ⇒ 0 ≤ n`, `0 ≤ a²`), as forward rules so that their conclusions become facts it can use.

### Guarantees

- **Atomicity**: a statement that fails (contradiction, unknown name, redeclaration) leaves the context untouched.
- **Contradictions** are detected as soon as a derived fact is false by computation, or a fact and its negation are both established. The error message shows the chain of deductions.
- **Justifications**: every fact keeps its proof; `why` prints it. Theorems added by the user are flagged "ADMITTED".

### Adding a theorem

No code change needed: add a line to `theorems/base.s4m`, then run `npm run build`. A theorem has an identifier, a name in words (in English, between quotes; required in the base) and a statement:

```
Theorem segment_nonempty "Closed segments are non-empty": ∀ a, b, a ≤ b ⇒ [a, b] is nonempty
```

The identifier is the technical reference (error messages); the name and the statement are what proofs show: `[Closed segments are non-empty: a ≤ b ⇒ [a, b] is nonempty]`. A theorem typed by the user may have a name too (`Theorem my_rule "My rule": …`); without one, its identifier is shown.

Add `(forward)` after the name for cheap rules that should be applied as soon as facts arrive.

The statement is shown exactly as written in the file, so write it as a reader expects: `n ≥ 0` rather than `0 ≤ n`, `x ∉ B` rather than `¬(x ∈ B)`. A theorem declared by the user is marked `(admitted)` after its name.

### Giac

Giac comes from the npm package `@basthon/xcas-wasm`, pinned to an exact version in `package.json`. Its loader needs three small changes: receive the binary from outside instead of fetching it by URL, which `file://` forbids (two changes), and keep the silent print callbacks given to it, since Giac writes internal warnings such as `pi: reserved word` to the console even when the result is right. They are not stored as a modified copy: `scripts/prepare-giac.mjs` applies them to the untouched package at every build and writes the result to `dist/giac/`.

Each change must match the upstream file exactly once. If a new version of the package no longer matches, the build stops and says which change failed, instead of producing a broken Giac. Upgrading Giac is therefore: bump the version, run `npm install`, run `npm test`.

`dist/` is generated and not versioned.

## Known limitations

- The base holds about 20 theorems: just what the scenarios need.
- Integer reasoning is rounding plus case splits on `≠` (at most 16 per question): some systems with no integer solution, but rational ones, stay Unknown. The Omega test would be complete.
- Equality and inclusion of sets are computed only for sets made of ℕ ℤ ℚ ℝ ℂ, intervals and finite sets with rational bounds and elements: a bound such as `√5` (in a result of `solve`), or a set given by its name only (`Let F ∈ 𝒫(ℝ)`), leaves it to the theorems.
- Polynomials in several objects are factored over ℚ only (`x² - y² = (x - y)·(x + y)`, but not `x² - 2y²` over ℝ). A relation in several objects is used for one of them only when its terms are apart (`x² + y² < 1`, not `x·y > 1`).
- Functions: one variable only; images `f(A)` only for the shapes listed above (not for discrete sets: `ƒ(ℕ → ℕ, n ↦ n² + 1)` has no computed image).
- Intersections of lattices are computed when the steps and shifts are rational, or of the form `p + q·α` for one irrational α among π, ⅇ and `√k` (k not a square); other numbers (π + ⅇ, whose irrationality is not known) are left alone.
- A set in comprehension takes its simplest form only when its condition is solved (polynomial, `|u|` against a bound, `√`, `ln`… in one variable); otherwise it stays as written, and only membership of numbers is decided. Regions of the complex plane (`{z ∈ ℂ | Re(z) > 0}`) are not compared.
- Examples (Independent) are searched among simple numbers, for objects declared in a number set or an interval; beyond them, for one object only (solutions of `solve`, or the intermediate value theorem on [-10, 10] for an object in ℝ or an interval with no other hypothesis).
- Not implemented yet: set-builder notation, tuples, relations, `Group(…)`, symbolic equality and inequality checks through Giac.
- Tables of variations: one variable, a start set made of finitely many intervals; ∂f must have finitely many zeros (or be 0 on a whole interval, or f be periodic, or ∂f periodic with one sign), found by `solve` or, on a bounded interval, by `nsolve`; a rule with another object than the variable (a parameter) is not handled yet.
- `Unset` is implemented but not covered by the scenarios.
- The notebook was tested in Chromium; not yet in Firefox or Safari.
- The kernel timeout is implemented but not covered by an automated test.

## License

GNU GPL v3, like Giac. Giac's license is copied to `dist/giac/LICENSE` at build time.
