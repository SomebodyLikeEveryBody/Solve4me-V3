<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <img src="assets/logo.svg" alt="Solve4Me" height="64">
  </picture>
</p>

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
| `Let E ⊆ ℝ`, `Let F ⊊ E` | `Let E subseteq RR` (or `subset`), `Let F subsetneq E` | generic part (proper part) of a set |
| `Let G : Set` | same | generic object of a given sort |
| `Let a := 3` | same | definition |
| `Assume f is continuous` | same | hypothesis added later |
| `x ∈ ℝ ?` | `x in RR ?` | question |
| `why x ∈ ℝ` | same | question with its proof |
| `2*a` | same | evaluation: exact value, simplified |
| `approx(√2)`, `approx(√2, 30)` | `approx(sqrt(2), 30)` | decimal value, n significant digits (10 by default); a complex number has its real part and the coefficient of ⅈ approximated separately, each with n digits: `approx(√2 + πⅈ, 3)` = `1.41 + 3.14ⅈ` |
| `round(√2, 3)` | `round(sqrt(2), 3)` | exact rounding at the n-th decimal place (0 by default), part by part for a complex number; also `floor`, `ceil` (real numbers only) |
| `√x`, `π` | `sqrt(x)`, `pi` | also `exp ln sin cos tan abs` |
| `ⅈ`, `2ⅈ`, `√3ⅈ`, `(1 + √2)ⅈ` | none | imaginary unit; `i` stays free for the user's own objects |
| `ⅇ`, `3ⅇ`, `ⅇ^2` | `exp(1)` | Euler's number; `e` stays free for the user's own objects |
| `2π`, `3ⅇ`, `2πⅈ` | `2*pi`… | a coefficient written before a constant (`π`, `ⅇ`, `ⅈ`) multiplies it, as on paper; `√2π` is `√2·π` (write `√(2π)` for the other reading) |
| `\|x\|` | `abs(x)` | absolute value (modulus in ℂ); nests: `\|a - \|b\|\|` |
| `Unset E` | same | cascading removal |
| `factor(x^4 - 4) over ℚ` | `… over QQ` | computer algebra, explicit field |
| `𝒫(E)`, `𝓕_A(A → B)`, `𝓕(A → B)` | `Pow(E)`, `App(A -> B)`, `Fun(A -> B)` | |
| `ℝ₊`, `ℝ*`, `ℝ₊*` (also for ℕ, ℤ, ℚ; `ℂ*`) | `RR+`, `RR*`, `RR+*` | non-negative, non-zero, positive elements: `ℝ₊ = [0, +∞[`, `ℝ* = ℝ ∖ {0}`, `ℝ₊* = ]0, +∞[`, `ℤ₊ = ℤ ∩ [0, +∞[`, `ℕ₊ = ℕ`. `ℂ₊` does not exist (no order on ℂ). In ASCII the mark is read as such only when no operand follows (`RR + 1` is an addition, refused) |
| `∅`, `+∞`, `-∞`, `ⅈ` | `oo`, `+oo`, `-oo` | empty set, infinity (interval bounds: `[0, +∞[`, `]-∞, 3]`), imaginary unit (`i` stays free for the user's objects) |
| `solve P`, `solve P for x`, `solve(P)` | | solutions of an equation or inequality, see below |
| `nsolve P`, `nsolve P, n`, `nsolve(P, n)` | | certified decimal solutions, `n` significant digits |
| `ℝ ∖ {1}`, `A ∪ B`, `A ∩ B` | `RR - {1}` or `RR \ {1}`, `A union B`, `A inter B` | set difference, union, intersection; `-` between two sets is a set difference |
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
src/core/intervals.ts  rigorous enclosures of closed real expressions (π, √…)
src/core/linear.ts     linear arithmetic: Gaussian and Fourier-Motzkin elimination
src/core/closure.ts    membership in ℕ, ℤ, ℚ, ℝ, ℂ from the structure of an expression
src/core/setcompare.ts equality and inclusion of sets of numbers, by cutting ℝ
src/core/signs.ts      sign rules: sign of a product, quotient, power… from its parts
src/core/solve.ts      solve and nsolve: solutions among the values the unknown can take
src/core/realroots.ts  real roots isolated and rounded exactly (Sturm's theorem, rational arithmetic)
src/core/solve.ts      solve and nsolve: solutions among the values the unknown can take
src/core/realroots.ts  real roots isolated and rounded exactly (Sturm's theorem, rational arithmetic)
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
- **Saving.** The notebook is autosaved in the browser (localStorage); *Save* / *Open* use a `.s4m.json` file.

### How a question is decided

1. **Direct computation**, when the proposition only involves numbers: `1/2 ∈ ℕ`, `0 ≤ 1`. Closed expressions that are not rationals (`π`, `√2`) are compared through **interval arithmetic**: each side is enclosed between two rationals at 10⁻⁴⁰, and the comparison is proved when the enclosures do not overlap (`42.5 > π` because π ≤ 3.1416). When they overlap (as for two equal values), nothing is concluded at this step.
2. **Linear arithmetic.** A relation whose sides are linear combinations of objects (`x ≠ y`, `x - y ≠ 0`, `2x + y ≤ 3`, `x < z`) becomes a constraint `c₁·x₁ + … + cₙ·xₙ + k ⋈ 0` with exact rational coefficients; a non-linear sub-term (`x²`, `√x`, `f(x)`) is an object of its own, so `x² + 1 > x²` is still linear. A proposition is proved when the known facts together with its negation have no solution: equalities are eliminated first (`a = b + 2` replaces `a` everywhere), then inequalities by Fourier-Motzkin elimination; a system with `≠` facts has no solution exactly when the system without them has none, or forces one of them to be an equality. Each derived constraint remembers the facts it comes from, so `why x < y + 1` lists `x < z` and `z ≤ y + 1`. Only the facts linked to the question's objects are used. The same procedure runs inside proofs and on every new fact, which detects contradictions (`Assume b > a` after `Assume a = b + 2`). Integers have the properties of reals and more: a constraint whose objects are all proved integers (`n ∈ ℤ`, `n ∈ ℕ`, or sums, products and powers of such) is rounded, with coprime integer coefficients. So `n > 2` gives `n ≥ 3`, `2i ≤ 5` gives `i ≤ 2`, `2n + 4m = 3` and `0 < k < 1` are impossible; an integer `p ≠ 3` is split into `p ≤ 2` or `p ≥ 4` when needed (`p ≠ 3 ∧ 3 ≤ p ≤ 4` gives `p = 4`). When possible the proof shows the rounding as a step of its own, `n ≥ 3   [Integer rounding: n ∈ ℤ ∧ n > 2 ⇒ n ≥ 3]`, under which come `n ∈ ℤ` and `n > 2`; otherwise it is labelled `Linear arithmetic, with integer rounding`. Rounding is only tried when the reals are not enough. Before giving up, the sign of each non-linear term of the question is looked for with the theorems (`0 ≤ |a|`) and given to the computation as a fact: `|u - 1| + 1 > 0` is then True.
3. **Number sets.** `ℕ ⊊ ℤ ⊊ ℚ ⊊ ℝ ⊊ ℂ`, each closed under its operations: ℕ under `+ ·`, ℤ under `+ − ·`, ℚ and ℂ under `+ − · /`, ℝ also under `π`, `√a` (a ≥ 0), `exp`, `sin`, `cos`, `abs`, `ln a` (a > 0) and the roundings (`round(x)` is in ℤ, `round(x, 2)` in ℚ), with natural powers everywhere. So `c ∈ ℝ` gives `c/2 ∈ ℝ`, and `a ∈ ℤ`, `b ∈ ℕ` give `a + b ∈ ℤ`. The proof lists the memberships and conditions used (`2 ≠ 0`). This only proves: an expression not shown to be in a set may still be in it. It also runs inside proofs, so a theorem premise like `x + 1 ∈ ℝ` is met directly. An object in a finite set, `x ∈ {a, b, …}`, is True if `x = a` for one element, False if `x ≠ a` for each of them.
4. **Equality and inclusion of sets of numbers.** For sets built from ℕ ℤ ℚ ℝ ℂ, intervals and finite sets with rational bounds and elements, by ∪, ∩ and ∖: such a set cannot tell apart two numbers in the same part of ℝ (between two consecutive bounds or elements) and of the same kind (natural, negative integer, non-integer rational, irrational; non-real complex outside ℝ). So ℝ is cut at every bound and element, each cut point is tested exactly, each open part once per kind of number it contains. `ℝ₊ ∩ ℤ = ℕ` is True; `ℤ = ℕ` is False with a counterexample (`-1 ∈ ℤ but -1 ∉ ℕ`), as is `E ⊆ ]0, 2]` (`0 ∈ … but 0 ∉ ]0, 2]`); for `ℚ = ℝ`, `ℝ contains irrational numbers, ℚ does not`. Finite sets are listed: `[0, 3[ ∩ ℕ = {0, 1, 2}`. A strict inclusion `A ⊊ B` is `A ⊆ B ∧ A ≠ B`, both decided this way; as a hypothesis, it gives these two facts.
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
10. **Two examples**: values satisfying every hypothesis, one making the proposition true and the other false → Independent.
11. **Computer algebra**, for an equality still undecided: if Giac simplifies the difference of both sides to 0, it is an identity (`√2·√8 = 4`, `(u + v)² = u² + 2uv + v²`). A difference Giac does not reduce to 0 proves nothing.
12. **Factoring.** A polynomial relation that is still undecided is factored by Giac (over ℚ; for a single object, then over ℝ), the factorization is checked (the difference must simplify to 0), and the factored relation is decided again by the steps above: `x² - 1 ≠ 0` becomes `(x - 1)·(x + 1) ≠ 0`, true from `x ≠ 1` and `x ≠ -1` by the rule of signs. The proof shows it: `x^2 - 1 ≠ 0   [Factorization (Giac): x^2 - 1 = (x - 1)·(x + 1)]`. This runs between statements (Giac is asynchronous), never inside the proof search; it also serves the condition `b ≠ 0` of a division (`1/(x² - 1)`). The same holds for a hypothesis `P ≠ 0` or `P = 0`: its factored form is added as a fact, and the **zero product rule** gives the factors: `x² - 1 ≠ 0` gives `x - 1 ≠ 0` and `x + 1 ≠ 0` (`a·b ≠ 0 ⇒ a ≠ 0 ∧ b ≠ 0`); `t² - 4t + 4 = 0` gives `t - 2 = 0` (`aⁿ = 0 ⇒ a = 0`). A non-linear polynomial equation or inequality on one object, as a hypothesis, is also solved (as `solve` does, with the other hypotheses): `x² = 1` gives the fact `x ∈ {-1, 1}`, `z² > 4` gives `z ∈ ]-∞, -2[ ∪ ]2, +∞[`, `y² = 1 ∧ y > 0` gives `y ∈ {1}`, hence `y = 1`. A product equal to 0 with several factors gives a disjunction, `u·v = 0 ⇒ u = 0 ∨ v = 0`, used by reasoning by cases. A polynomial relation on several objects whose terms are apart (`x² + y² < 1`, not `x·y < 1`) gives, for each object, the relation on it alone when it follows (`x² < 1`, as `y² ≥ 0`), which is then solved: `x ∈ ]-1, 1[`. For an equality, both `x² ≤ 1` and `x² ≥ 1` are tried.
13. Otherwise, **Unknown**.

Before any of this, the question goes through the same **domain checks** as an evaluation: `(u² - 1)/(u - 1) = u + 1 ?` is an error while `u ≠ 1` is not proved. Without it, step 6 would accept an identity that is false at u = 1.

### Solving an equation or an inequality

`solve P` gives the solutions of P in its unknown, among the values the unknown can take; the unknown must be declared. With several objects, `for` says which one is the unknown: `solve x + y = 3 for x` gives `x ∈ {-y + 3}`.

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

`nsolve P`, `nsolve P, n` (and `nsolve(P, n)` as a value) give certified decimal solutions with `n` significant digits (10 by default), on ℝ, ℚ, ℤ, ℕ or a finite set. The real roots of the polynomial are counted by Sturm's theorem and isolated by halving intervals, all in exact rational arithmetic (no floating point, no Giac); each root is then rounded once both ends of an interval holding it round to the same decimal, so every digit given is right. Inequalities use the same sign table as `solve`, on these roots. Like `approx`, the result is a set of exact decimals, another set than the exact one: `nsolve x^5 - x + 1 = 0` gives `x ∈ {-1.167303978}`. `nsolve` works when exact solutions exist too (`nsolve x^2 = 2` gives `{-1.414213562, 1.414213562}`). Not yet in ℂ. For now: polynomial (in)equations only; with other objects than the unknown, equations of degree 1 only.

### Evaluating an expression

A line that is not a proposition is evaluated. The result is **exact** (`sqrt(2)*sqrt(8)` gives `4`, `sqrt(12)` gives `2·√3`); a decimal value is only given by `approx(…)`. Rational arithmetic is done by the engine itself; anything else goes to Giac.

Numbers are exact rationals. A decimal is read as such, never as a floating-point number: `2.5` is exactly 5/2, so `0.1 + 0.2 = 0.3 ?` answers True and `round(2.675, 2)` gives `2.68` (floating-point arithmetic gives 2.67). Results are shown as fractions (`2.5 + 1` gives `7/2`); `approx` or `round` give a decimal display.

Two different needs, two different tools:

- **`approx(e, n)`** gives the decimal number closest to `e` with `n` **significant digits** (10 by default, up to 1000), as usual in scientific computing: `approx(π, 30)`. The result is itself an exact decimal (`approx(π)` is exactly 3.141592654, so `approx(π) = π ?` is False); half-way cases round away from zero. On a set, it approximates each element and each finite bound, keeping ±∞, ℝ, ℤ…: `approx(S, 3)` gives `]-∞, -1.62[ ∪ ]0.618, +∞[`; like `approx(π)`, that is another set, of exact decimals, and `Let T := approx(S)` keeps it so.
- **`round(e, n)`, `floor(e, n)`, `ceil(e, n)`** are *exact* functions: they round at the `n`-th **decimal place** (0 by default) and return a rational, shown with its `n` decimals: `round(√2, 3)` is exactly `1.414`. `round` rounds half away from zero (`round(5/2)` = 3, `round(-5/2)` = -3).

All four are ordinary functions, usable anywhere: `2*approx(π, 3)`, `round(π, 2) > 3 ?`, `Let d := approx(a)`. Applied to a closed expression they are computed at once: `Let d := approx(π)` defines `d` as the decimal 3.141592654, not as π, and `d` is displayed as a decimal rather than as the fraction 1570796327/500000000. `approx` needs a closed expression; `round`, `floor` and `ceil` of a generic real (`round(x, 2)`) stay symbolic.

Giac's own `floor` uses an approximate value for irrational numbers and may then be wrong. S4M does not rely on it: a value that simplifies to a rational is rounded exactly; otherwise it is evaluated with far more digits than needed, and if it is too close to a rounding boundary for the result to be certain, an error is raised instead of a possibly wrong answer.

Primitive functions are maps with a domain, so evaluating outside it is an error, and so is the engine not being able to prove that the argument is inside:

- `√u` needs `u ≥ 0`, `ln u` needs `u > 0`, a division needs a non-zero denominator;
- `sqrt(-4)` fails and lists the complex square roots; with `Let x ∈ ℝ`, `1/x` fails until `x ≠ 0` can be proved (for instance after `Assume x > 2`).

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

The rendering is in `renderProof` (src/core/engine.ts); the wording of each kind of step is next to the code that makes it.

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
- Factoring is used for polynomials (`x² - 1 ≠ 0`, `y² - 3y + 2 > 0`), in questions and in the conditions of a division, not yet in hypotheses: `Assume x² = 1` does not give `x = 1 ∨ x = -1`. Polynomials in several objects are factored over ℚ only (`x² - y² = (x - y)·(x + y)`, but not `x² - 2y²` over ℝ).
- Examples (Independent) are only searched among simple numbers, for objects declared in a number set or an interval.
- Not implemented yet: set-builder notation, tuples, relations, `Group(…)`, symbolic equality and inequality checks through Giac.
- `Unset` is implemented but not covered by the scenarios.
- The notebook was tested in Chromium; not yet in Firefox or Safari.
- The kernel timeout is implemented but not covered by an automated test.

## License

GNU GPL v3, like Giac. Giac's license is copied to `dist/giac/LICENSE` at build time.
