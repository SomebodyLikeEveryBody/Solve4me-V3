/*
 * The five feasibility scenarios. Run with `npm test`.
 */
import { S4MError } from '../src/core/engine';
import { useNodeGiac } from '../src/cas/giac-node';
import { newEngine } from '../src/core/setup';

declare const process: { exit(code: number): never };

interface Step {
  line: string;
  /** Substrings the output must contain. */
  expect?: string[];
  /** The line must fail with an error containing these substrings. */
  error?: string[];
  /** Substrings the output must NOT contain. */
  noOutput?: string[];
}

const scenarios: { name: string; steps: Step[] }[] = [
  {
    name: '1. Chaining and justification',
    steps: [
      { line: 'Let E ∈ 𝒫(ℝ)' },
      { line: 'Let x ∈ E' },
      { line: 'x ∈ ℝ ?', expect: ['True'] },
      { line: 'why x ∈ ℝ', expect: ['x ∈ ℝ   [Elements of a subset: x ∈ E ∧ E ⊆ S ⇒ x ∈ S]', '├─ x ∈ E   [hypothesis, statement 2]', '└─ E ⊆ ℝ   [Elements of a power set: E ∈ 𝒫(S) ⇒ E ⊆ S]', 'E ∈ 𝒫(ℝ)   [hypothesis, statement 1]'] },
      { line: 'x ∈ ℕ ?', expect: ['Unknown'] },
    ],
  },
  {
    name: '2. Independence with two examples',
    steps: [
      { line: 'Let x ∈ ℝ' },
      { line: 'x > 0 ?', expect: ['Independent', 'true for x = 1', 'false for x = 0'] },
      { line: 'Assume x > 2' },
      { line: 'x > 0 ?', expect: ['True'] },
      { line: 'why x > 0', expect: ['x > 0   [Transitivity of <: a < b ∧ b < c ⇒ a < c]', '├─ x > 2   [hypothesis, statement 3]', '└─ 2 > 0   [Exact computation]', 'x > 2   [hypothesis, statement 3]'] },
      { line: 'Let n ∈ ℕ such that n < 3' },
      { line: 'n ≥ 1 ?', expect: ['Independent', 'true for n = 1', 'false for n = 0'] },
      { line: 'n < 5 ?', expect: ['True'] },
      { line: 'n ≥ 3 ?', expect: ['False'] },
    ],
  },
  {
    name: '3. Multi-step undergraduate reasoning',
    steps: [
      { line: 'Let f ∈ 𝓕_A([0, 1] → ℝ)' },
      { line: 'f is bounded ?', expect: ['Unknown'] },
      { line: 'Assume f is continuous' },
      { line: 'f is bounded ?', expect: ['True'] },
      {
        line: 'why f is bounded',
        expect: ['f is bounded   [Bounded image: f ∈ 𝓕_A(A → B) ∧ f(A) is bounded ⇒ f is bounded]', 'f([0, 1]) is bounded   [Compact sets are bounded: S ⊆ ℝ ∧ S is compact ⇒ S is bounded]', '[0, 1] is compact   [Compactness of a closed segment: a ∈ ℝ ∧ b ∈ ℝ ∧ a ≤ b ⇒ [a, b] is compact]', 'f([0, 1]) ⊆ ℝ   [Image of a map: f ∈ 𝓕_A(A → B) ⇒ f(A) ⊆ B]'],
        noOutput: ['shown above'],
      },
    ],
  },
  {
    name: '4. Contradiction and atomicity',
    steps: [
      { line: 'Let E ∈ 𝒫(ℕ) such that 1/2 ∈ E', error: ['Contradiction', '1/2 ∈ ℕ', 'is false (1/2 is not an integer)', 'Nothing was added'] },
      { line: 'E ∈ 𝒫(ℕ) ?', error: ['E is not declared'] },
      { line: 'Let E ∈ 𝒫(ℕ)' }, // possible again: the failed line left nothing behind
      { line: '1/2 ∈ E ?', expect: ['False'] },
      { line: 'why 1/2 ∈ E', expect: ['by contradiction', '1/2 ∈ ℕ'] },
      { line: 'Assume 1/2 ∈ E', error: ['Contradiction'] },
      { line: 'Let E ∈ ℝ', error: ['already declared'] },
    ],
  },
  {
    name: '5. Computer algebra with an explicit field',
    steps: [
      { line: 'factor(x^4 - 4) over ℚ', expect: ['(x^2-2)·(x^2+2)'] },
      { line: 'factor(x^4 - 4) over ℝ', expect: ['x-√2', 'x+√2', 'x^2+2'] },
      { line: 'factor(x^4 - 4) over ℂ', expect: ['ⅈ·√2'] },
      { line: 'factor(x^30 - 1) over ℚ', expect: ['(x-1)', 'x^8'] },
    ],
  },
  {
    name: '6. Evaluation: exact values, domains, approximation',
    steps: [
      { line: 'Let a := 42', expect: ['Let a := 42'] },
      { line: 'Let b := 2*3 + 1/2', expect: ['Let b := 13/2'] },
      { line: 'Let w in RR st w > 0 and w < 5', expect: ['Let w ∈ ℝ such that w > 0 ∧ w < 5'] },
      { line: 'Let G : Set', expect: ['Let G : Set'] },
      { line: 'Assume w > 1', expect: ['Assume w > 1'] },
      { line: '2*a', expect: ['84'] },
      { line: 'why 2*a = 84', expect: ['2·a = 84   [Exact computation]', '└─ a = 42   [definition, statement 1]'] },
      { line: 'why a != 43', expect: ['a ≠ 43   [Exact computation]', '└─ a = 42   [definition, statement 1]'] },
      { line: 'Let s3 := a + b', expect: ['Let s3 := a + b'] },
      { line: 'why s3 > 48', expect: ['s3 > 48', 's3 = a + b   [definition, statement 9]', 'a = 42   [definition, statement 1]', 'b = 13/2   [definition, statement 2]'] },
      { line: '1/3 + 1/6', expect: ['1/2'] },
      { line: 'sqrt(2) * sqrt(8)', expect: ['4'] },
      { line: 'sqrt(2)', expect: ['√2'], noOutput: ['='] },
      { line: 'sqrt(12)', expect: ['2·√3'] },
      { line: 'approx(sqrt(2))', expect: ['1.414213562'] },
      { line: 'sqrt(-4)', error: ['√ needs -4 ≥ 0, which is false', '2·ⅈ', '-2·ⅈ'] },
      { line: '1/0', error: ['division needs 0 ≠ 0, which is false'] },
      { line: 'Let x ∈ ℝ' },
      { line: '2*x + x', expect: ['3·x'] },
      { line: '1/x', error: ['division needs x ≠ 0, which is not proved'] },
      { line: 'sqrt(x)', error: ['√ needs x ≥ 0, which is not proved'] },
      { line: 'approx(x)', error: ['closed expression'] },
      { line: 'approx(π, 30)', expect: ['3.14159265358979323846264338328'] },
      { line: 'approx(sqrt(2), 3)', expect: ['1.41'] },
      { line: 'approx(sqrt(2), 0)', error: ['between 1 and 1000'] },
      { line: 'Let pa := π', expect: ['Let pa := π'] },
      { line: 'Let dp := approx(pa)', expect: ['Let dp := 3.141592654'] },
      { line: 'dp', expect: ['3.141592654'] },
      { line: 'dp = π ?', expect: ['False'] },
      { line: 'dp > 3.14 ?', expect: ['True'] },
      { line: '2*approx(π, 3)', expect: ['157/25'] },
      { line: 'Let e2 := round(pa, 2)', expect: ['Let e2 := 3.14'] },
      { line: 'e2 > 3 ?', expect: ['True'] },
      { line: 'round(π, 2) = 3.14 ?', expect: ['True'] },
      { line: 'approx(123456, 3)', expect: ['123000'] },
      { line: 'approx(0.000123456, 2)', expect: ['0.00012'] },
      { line: 'approx(1/2)', expect: ['0.5'] },
      { line: 'Let d2 := approx(x)', error: ['closed expression'] },
      { line: 'round(sqrt(2), 3)', expect: ['1.414'] },
      { line: 'floor(π, 4)', expect: ['3.1415'] },
      { line: 'ceil(π, 4)', expect: ['3.1416'] },
      { line: 'round(5/2)', expect: ['3'] },
      { line: 'round(-5/2)', expect: ['-3'] },
      { line: 'floor(-sqrt(2), 2)', expect: ['-1.42'] },
      { line: 'round(2, 2)', expect: ['2.00'] },
      { line: 'round(sqrt(2), 3) * 2', expect: ['707/250'] },
      { line: 'round(sqrt(2), 1/2)', error: ['integer between 0 and 1000'] },
      { line: 'round(x, 2)', expect: ['round(x, 2)'] },
      { line: 'Let c := 42.5' },
      { line: 'Let d := π' },
      { line: 'c > d ?', expect: ['True'] },
      { line: 'why c > d', expect: ['c > d', 'Interval arithmetic'] },
      { line: 'π > 3.14159 ?', expect: ['True'] },
      { line: 'π < 3.1416 ?', expect: ['True'] },
      { line: 'π = 22/7 ?', expect: ['False'] },
      { line: 'sqrt(2) < 1.4143 ?', expect: ['True'] },
      { line: 'sqrt(2) > 1.4143 ?', expect: ['False'] },
      { line: 'π ∈ [3, 4] ?', expect: ['True'] },
      { line: 'π ∈ ℝ ?', expect: ['True'] },
      { line: 'sqrt(π - 3)', expect: ['√(π-3)'] },
      { line: 'sqrt(3 - π)', error: ['√ needs 3 - π ≥ 0, which is false'] },
      { line: 'sqrt(2)*sqrt(8) = 4 ?', expect: ['True'] },
      { line: 'why sqrt(2)*sqrt(8) = 4', expect: ['√2·√8 = 4', 'Computer algebra (Giac): the difference simplifies to 0'] },
      { line: 'sqrt(2)*sqrt(8) ≠ 4 ?', expect: ['False'] },
      { line: 'sqrt(12) = 2*sqrt(3) ?', expect: ['True'] },
      { line: 'sqrt(2) ≠ 1.4142 ?', expect: ['True'] },
      { line: 'Let u, v ∈ ℝ' },
      { line: '(u + v)^2 = u^2 + 2*u*v + v^2 ?', expect: ['True'] },
      { line: '(u + v)^2 = u^2 + v^2 ?', expect: ['Independent'] },
      { line: '(u^2 - 1)/(u - 1) = u + 1 ?', error: ['division needs u - 1 ≠ 0, which is not proved'] },
      { line: 'Let r ∈ ℝ such that r ≠ 1' },
      { line: '(r - 1)/(r - 1)', expect: ['1'] },
      { line: 'why r - 1 ≠ 0', expect: ['r - 1 ≠ 0   [Linear arithmetic: the same relation, rearranged]', 'r ≠ 1   [hypothesis'] },
      { line: 'Let s ∈ ℝ such that 1 ≠ s' },
      { line: '(s - 1)/(s - 1)', expect: ['1'] },
      { line: 'Let t ∈ ℝ such that t > 1' },
      { line: '1/(t - 1)', expect: ['1/(t-1)'] },
      { line: 'Let w2 ∈ ℝ such that w2 < 1' },
      { line: '1/(w2 - 1)', expect: ['1/(w2-1)'] },
      { line: 'Let m ∈ ℝ' },
      { line: '1/(m - 1)', error: ['division needs m - 1 ≠ 0, which is not proved'] },
      { line: '2.5 + 1', expect: ['7/2'] },
      { line: '0.1 + 0.2 = 0.3 ?', expect: ['True'] },
      { line: 'round(2.675, 2)', expect: ['2.68'] },
      { line: 'approx(1/3 + 0.25)', expect: ['0.5833333333'] },
      { line: '0.75 ∈ [0.5, 1] ?', expect: ['True'] },
      { line: '1.5 ∈ ℤ ?', expect: ['False'] },
      { line: '3.0 ∈ ℕ ?', expect: ['True'] },
      { line: '2.', error: ['Unrecognized syntax'] },
      { line: 'floor(sqrt(2)*sqrt(8))', expect: ['4'] },
      { line: 'floor(π, 25)', expect: ['3.1415926535897932384626433'] },
      { line: 'ceil(-π, 2)', expect: ['-3.14'] },
      { line: 'round(sqrt(2) * 10^6)', expect: ['1414214'] },
      { line: 'Assume x > 2' },
      { line: '1/x', expect: ['1/x'] },
      { line: 'sqrt(x^2)', expect: ['|x|'] },
      { line: 'Let n ∈ ℕ' },
      { line: 'sqrt(n)', expect: ['√n'] },
    ],
  },
];

scenarios.push({
  name: '7. Set operations',
  steps: [
    { line: 'Let y in RR - {1}', expect: ['Let y ∈ ℝ ∖ {1}'] },
    { line: '(y - 1)/(y - 1)', expect: ['1'] },
    { line: 'why y ≠ 1', expect: ['y ≠ 1   [Elements of a finite set: x ∉ {a, b, …} ⇒ x ≠ a ∧ x ≠ b ∧ …]', 'y ∉ {1}   [Set difference, right side: x ∈ A ∖ B ⇒ x ∉ B]', 'y ∈ ℝ ∖ {1}   [hypothesis, statement 1]'] },
    { line: 'y ∈ ℝ ?', expect: ['True'] },
    { line: 'Let z ∈ ℝ ∖ {0, 1}', expect: ['Let z ∈ ℝ ∖ {0, 1}'] },
    { line: '1/z + 1/(z - 1)', noOutput: ['Error'] },
    { line: '1/(z - 2)', error: ['division needs z - 2 ≠ 0, which is not proved'] },
    { line: '2 ∈ ℝ ∖ {1} ?', expect: ['True'] },
    { line: '1 ∈ ℝ ∖ {1} ?', expect: ['False'] },
    { line: '-1 ∈ ℕ ∪ {-1} ?', expect: ['True'] },
    { line: '1/2 ∈ ℤ ∩ ℚ ?', expect: ['False'] },
    { line: 'Let E2 ∈ 𝒫(ℝ)' },
    { line: 'Let F2 ∈ 𝒫(ℝ)' },
    { line: 'Let q2 ∈ E2 ∩ F2', expect: ['Let q2 ∈ E2 ∩ F2'] },
    { line: 'q2 ∈ F2 ?', expect: ['True'] },
    { line: 'q2 ∈ E2 ∪ F2 ?', expect: ['True'] },
    { line: 'Let q3 ∈ E2 - F2', expect: ['Let q3 ∈ E2 ∖ F2'] },
    { line: 'q3 ∈ F2 ?', expect: ['False'] },
    { line: 'Let q4 ∈ RR - 1', error: ['Non-sense'] },
    { line: 'Let e2 ∈ ℝ ∖ {1} such that e2 = 1', error: ['Contradiction'] },
    { line: 'Assume y = 1', error: ['Contradiction: y = 1 contradicts y ≠ 1 from statement 1 (linear arithmetic)'] },
    { line: 'Let w ∈ ℝ' },
    { line: 'Assume w ≠ 3' },
    { line: 'Assume w = 3', error: ['contradicts w ≠ 3 in statement 23'] },
    { line: 'Assume ¬(q2 ∈ F2)', error: ['Contradiction: q2 ∉ F2 contradicts q2 ∈ F2 from statement 14'] },
  ],
});

scenarios.push({
  name: '8. Linear arithmetic in several objects',
  steps: [
    { line: 'Let x, y, z ∈ ℝ', expect: ['Let x, y, z ∈ ℝ'] },
    { line: 'Assume x ≠ y', expect: ['Assume x ≠ y'] },
    { line: 'x - y ≠ 0 ?', expect: ['True'] },
    { line: 'y ≠ x ?', expect: ['True'] },
    { line: '2*x - 2*y = 0 ?', expect: ['False'] },
    { line: '1/(x - y)', noOutput: ['Error'] },
    { line: 'Assume x < z and z ≤ y + 1', expect: ['Assume x < z ∧ z ≤ y + 1'] },
    { line: 'why x < y + 1', expect: ['x < y + 1   [Transitivity of order: a < b ∧ b ≤ c ⇒ a < c]', 'x < z   [hypothesis, statement 7]', 'z ≤ y + 1   [hypothesis, statement 7]'] },
    { line: 'x < y ?', expect: ['Unknown'] },
    { line: 'Let u, v ∈ ℝ such that u ≠ v and u ≤ v' },
    { line: 'why u < v', expect: ['u < v   [Linear arithmetic: ≤ and ≠ give <]', 'u ≠ v   [hypothesis', 'u ≤ v   [hypothesis'] },
    { line: 'x ≥ y + 1 ?', expect: ['False'] },
    { line: 'Let a, b ∈ ℝ', expect: ['Let a, b ∈ ℝ'] },
    { line: 'Assume a = b + 2', expect: ['Assume a = b + 2'] },
    { line: 'why a - b > 1', expect: ['a - b > 1   [Linear arithmetic: a consequence of it]', 'a = b + 2   [hypothesis, statement 14]'] },
    { line: 'a + b = 2*b + 2 ?', expect: ['True'] },
    { line: 'Assume b > a', error: ['Contradiction: b > a contradicts a = b + 2 in statement 14 (linear arithmetic)'] },
    { line: 'Let n ∈ ℕ', expect: ['Let n ∈ ℕ'] },
    { line: 'why n + 1 > 0', expect: ['n + 1 > 0   [Linear arithmetic: a consequence of it]', 'n ≥ 0   [Natural numbers are non-negative: n ∈ ℕ ⇒ n ≥ 0]'] },
    { line: 'x^2 + 1 > x^2 ?', expect: ['True'] },
    { line: 'x^2 + 1 > 0 ?', expect: ['True'] },
    { line: 'Let c, d, e, g ∈ ℝ such that c ≤ d and d ≤ e and e ≤ g and g ≤ c', expect: ['Let c, d, e, g'] },
    { line: 'why d = g', expect: ['d = g   [Antisymmetry of ≤: a ≤ b ∧ b ≤ a ⇒ a = b]', '├─ d ≤ g   [Transitivity of ≤: a ≤ b ∧ b ≤ c ⇒ a ≤ c]', '└─ g ≤ d   [Transitivity of ≤: a ≤ b ∧ b ≤ c ⇒ a ≤ c]', '├─ g ≤ c   [hypothesis, statement 22]\n   └─ c ≤ d'] },
    { line: 'why x ≥ y', noOutput: ['True'] },
    { line: 'Let w1, w2, w3 ∈ ℝ such that w1 = w2 and w2 = w3' },
    { line: 'why w1 = w3', expect: ['w1 = w3   [Transitivity of =: a = b ∧ b = c ⇒ a = c]'] },
    { line: 'Let h ∈ ℝ such that h > 2' },
    { line: 'why h ≥ 1', expect: ['h ≥ 1   [Strict implies weak: a < b ⇒ a ≤ b]', '└─ h > 1   [Transitivity of <: a < b ∧ b < c ⇒ a < c]', '├─ h > 2   [hypothesis', '└─ 2 > 1   [Exact computation]'] },
    { line: 'Assume x < x', error: ['Contradiction: x < x is false (linear arithmetic)'] },
  ],
});

scenarios.push({
  name: '9. Linear arithmetic on integers',
  steps: [
    { line: 'Let n, m ∈ ℤ', expect: ['Let n, m ∈ ℤ'] },
    { line: 'Assume n > 2', expect: ['Assume n > 2'] },
    { line: 'why n ≥ 3', expect: ['n ≥ 3   [Integer rounding: n ∈ ℤ ∧ n > 2 ⇒ n ≥ 3]', '├─ n ∈ ℤ   [hypothesis, statement 1]', '└─ n > 2   [hypothesis, statement 2]'] },
    { line: '2*n ≠ 1 ?', expect: ['True'] },
    { line: '2*n + 4*m = 3 ?', expect: ['False'] },
    { line: 'why 2*n ≥ 6', expect: ['2·n ≥ 6   [Linear arithmetic: a consequence of it]', '└─ n ≥ 3   [Integer rounding: n ∈ ℤ ∧ n > 2 ⇒ n ≥ 3]'] },
    { line: 'Let k ∈ ℤ such that 0 < k and k < 1', error: ['Contradiction', 'linear arithmetic, with integer rounding'] },
    { line: 'Let p ∈ ℕ such that p ≠ 3 and 3 ≤ p and p ≤ 4', expect: ['Let p ∈ ℕ'] },
    { line: 'why p = 4', expect: ['p = 4   [Antisymmetry of ≤: a ≤ b ∧ b ≤ a ⇒ a = b]', '├─ p ≤ 4   [hypothesis, statement 8]', '└─ p ≥ 4   [Integer rounding: n ∈ ℤ ∧ n > 3 ⇒ n ≥ 4]', 'p ∈ ℤ   [Inclusion of number sets: ℕ ⊆ ℤ]', 'p > 3   [Linear arithmetic: ≤ and ≠ give <]'] },
    { line: 'Let r ∈ ℤ such that r ≠ 3 and r ≠ 4 and 3 ≤ r and r ≤ 4', error: ['Contradiction'] },
    { line: 'Let t ∈ ℝ such that t > 2' },
    { line: 't ≥ 3 ?', noOutput: ['True', 'False'] }, // a real: no rounding
    { line: '2*n^2 ≠ 1 ?', expect: ['True'] },
    { line: 'Let i ∈ ℕ such that 2*i ≤ 5' },
    { line: 'why i ≤ 2', expect: ['i ≤ 2   [Integer rounding: n ∈ ℤ ∧ n < 3 ⇒ n ≤ 2]', 'i < 3   [Linear arithmetic: a consequence of it]', '2·i ≤ 5   [hypothesis, statement 14]'] },
  ],
});

scenarios.push({
  name: '10. Number sets and their operations',
  steps: [
    { line: 'Let a ∈ ℤ' },
    { line: 'Let b ∈ ℕ' },
    { line: 'Let c ∈ ℝ such that c > a + b' },
    { line: 'Let test := round(c/2)', expect: ['Let test := round(c/2)'], noOutput: ['Error', ', 0)'] },
    { line: 'test ∈ ℤ ?', expect: ['True'] },
    { line: 'why c/2 ∈ ℝ', expect: ['c/2 ∈ ℝ   [Closure of ℝ under division: a, b ∈ ℝ ∧ b ≠ 0 ⇒ a/b ∈ ℝ]', '├─ c ∈ ℝ   [hypothesis, statement 3]', '├─ 2 ∈ ℝ   [Exact computation]', '└─ 2 ≠ 0   [Exact computation]'] },
    { line: 'a + b ∈ ℤ ?', expect: ['True'] },
    { line: 'a·b + 1 ∈ ℕ ?', noOutput: ['True'] },
    { line: 'b^2 + b ∈ ℕ ?', expect: ['True'] },
    { line: 'why √b ∈ ℝ', expect: ['√b ∈ ℝ   [Square root of a real: a ∈ ℝ ∧ a ≥ 0 ⇒ √a ∈ ℝ]', 'b ∈ ℝ   [Inclusion of number sets: ℕ ⊆ ℝ]', 'b ∈ ℕ   [hypothesis, statement 2]', 'b ≥ 0   [Natural numbers are non-negative: n ∈ ℕ ⇒ n ≥ 0]'] },
    { line: '√(c - a - b) ∈ ℝ ?', expect: ['True'] },
    { line: 'Let u ∈ ℝ' },
    { line: 'u/(u^2 + 1) ∈ ℝ ?', expect: ['True'] },
    { line: 'Let f2 := floor(u, 2)', expect: ['Let f2 := floor(u, 2)'] },
    { line: 'f2 ∈ ℚ ?', expect: ['True'] },
    { line: 'Let v ∈ ℂ' },
    { line: 'v + 1 ∈ ℝ ?', noOutput: ['True'] },
    { line: 'abs(v) ∈ ℝ ?', expect: ['True'] },
    { line: '|v| ∈ ℝ ?', expect: ['True'] },
    { line: '|-3| + |2 - 5|', expect: ['6'] },
    { line: '|1 - |-4||', expect: ['3'] },
    { line: 'Let w2 := |u - 1|', expect: ['Let w2 := |u - 1|'] },
    { line: 'w2 ≥ 0 ?', expect: ['True'] },
    { line: 'why |u - 1| + 1 > 0', expect: ['|u - 1| + 1 > 0   [Rule of signs for sums: a ≥ 0 ∧ b > 0 ⇒ a + b > 0]', '|u - 1| ≥ 0   [Sign of an absolute value: |a| ≥ 0]'] },
    { line: 'abs(-2/3)', expect: ['2/3'] },
    { line: 'Let x5 ∈ ℝ ∖ {0}' },
    { line: '|x5| > 0 ?', expect: ['True'] },
    { line: 'why |x5| > 0', expect: ['|x5| > 0   [Sign of an absolute value: |a| ≥ 0 ∧ a ≠ 0 ⇒ |a| > 0]', '├─ |x5| ≥ 0   [Sign of an absolute value: |a| ≥ 0]', '└─ x5 ≠ 0'] },
    { line: '|u| > 0 ?', noOutput: ['True'] },
  ],
});

scenarios.push({
  name: '11. Sign rules',
  steps: [
    { line: 'Let x ∈ ℝ ∖ {0}' },
    { line: 'why 1/|x| > 0', expect: ['1/|x| > 0   [Rule of signs for quotients: a > 0 ∧ b > 0 ⇒ a/b > 0]', '|x| > 0   [Sign of an absolute value: |a| ≥ 0 ∧ a ≠ 0 ⇒ |a| > 0]', '|x| ≥ 0   [Sign of an absolute value: |a| ≥ 0]', 'x ≠ 0'] },
    { line: 'x^2 > 0 ?', expect: ['True'] },
    { line: 'Let p, q ∈ ℝ such that p > 0 and q < 0' },
    { line: 'p·q < 0 ?', expect: ['True'] },
    { line: 'p·q > 0 ?', expect: ['False'] },
    { line: 'p/q ≠ 0 ?', expect: ['True'] },
    { line: 'p/q = 0 ?', expect: ['False'] },
    { line: 'q^3 < 0 ?', expect: ['True'] },
    { line: '1/p + p^2 > 0 ?', expect: ['True'] },
    { line: 'exp(q) > 0 ?', expect: ['True'] },
    { line: '√p > 0 ?', expect: ['True'] },
    { line: 'Let s ∈ ℝ such that s > 1' },
    { line: 'ln(s) > 0 ?', expect: ['True'] },
    { line: 'ln(s)·q < 0 ?', expect: ['True'] },
    { line: '1/(p·q)', noOutput: ['Error'] },
    { line: '1/p - 1/q > 0 ?', expect: ['True'] },
    { line: 'Let r ∈ ℝ' },
    { line: 'r·p > 0 ?', noOutput: ['True', 'False'] },
    { line: 'r^2·p ≥ 0 ?', expect: ['True'] },
    { line: 'Let a6 ∈ ℝ' },
    { line: 'Assume a6 ≠ 0' },
    { line: 'why |a6| > 0', expect: ['|a6| > 0   [Sign of an absolute value: |a| ≥ 0 ∧ a ≠ 0 ⇒ |a| > 0]', '├─ |a6| ≥ 0   [Sign of an absolute value: |a| ≥ 0]', '└─ a6 ≠ 0   [hypothesis, statement 22]'] },
    { line: 'why p·q < 0', expect: ['p·q < 0   [Rule of signs for products: a > 0 ∧ b < 0 ⇒ a·b < 0]', 'p > 0', 'q < 0'] },
    { line: 'why q^2 > 0', expect: ['q^2 > 0   [Sign of an even power: a² ≥ 0 ∧ a ≠ 0 ⇒ a² > 0]', 'q^2 ≥ 0   [Sign of an even power: a ∈ ℝ ⇒ a² ≥ 0]', 'q ≠ 0'] },
  ],
});

scenarios.push({
  name: '12. Theorems of the user, with or without a name',
  steps: [
    { line: 'Theorem sq_above "Squares above 25": ∀ a, a ∈ ℝ ∧ a > 5 ⇒ a^2 > 25', expect: ['Theorem sq_above "Squares above 25" admitted (not proved).'] },
    { line: 'Let t ∈ ℝ such that t > 6' },
    { line: 'why t^2 > 25', expect: ['t^2 > 25   [Squares above 25 (admitted): a ∈ ℝ ∧ a > 5 ⇒ a^2 > 25]', '├─ t ∈ ℝ   [hypothesis, statement 2]', '└─ t > 5   [Transitivity of <: a < b ∧ b < c ⇒ a < c]'] },
    { line: 'Theorem cube_rule: ∀ a, a ∈ ℝ ∧ a > 2 ⇒ a^3 > 8' },
    { line: 'why t^3 > 8', expect: ['t^3 > 8   [cube_rule (admitted): a ∈ ℝ ∧ a > 2 ⇒ a^3 > 8]'] },
  ],
});

scenarios.push({
  name: '13. Polynomial relations, decided on their factored form',
  steps: [
    { line: 'Let x ∈ ℝ ∖ {-1, 1}' },
    { line: 'why x^2 - 1 ≠ 0', expect: ['x^2 - 1 ≠ 0   [Factorization (Giac): x^2 - 1 = (x - 1)·(x + 1)]', '└─ (x - 1)·(x + 1) ≠ 0   [Rule of signs for products: a ≠ 0 ∧ b ≠ 0 ⇒ a·b ≠ 0]'] },
    { line: '1/(x^2 - 1)', noOutput: ['Error'] },
    { line: 'x^2 = 1 ?', expect: ['False'] },
    { line: 'Let y ∈ ℝ such that y > 2' },
    { line: 'why y^2 - 3*y + 2 > 0', expect: ['Factorization (Giac): y^2 - 3·y + 2 = (y - 2)·(y - 1)', 'Rule of signs for products: a > 0 ∧ b > 0 ⇒ a·b > 0'] },
    { line: 'y^2 - 3*y + 2 ≤ 0 ?', expect: ['False'] },
    { line: 'why y^2 - 4*y + 4 ≥ 0', expect: ['(y - 2)^2 ≥ 0   [Sign of an even power: a ∈ ℝ ⇒ a² ≥ 0]'] },
    { line: 'Let t ∈ ℝ' },
    { line: 't^2 - 1 ≠ 0 ?', expect: ['Independent'] },
    { line: '1/(t^2 - 1)', error: ['not proved'] },
    { line: 'Let u, v ∈ ℝ such that u ≠ v and u ≠ -v' },
    { line: 'why u^2 - v^2 ≠ 0', expect: ['u^2 - v^2 ≠ 0   [Factorization (Giac): u^2 - v^2 = (u - v)·(u + v)]', 'u ≠ v   [hypothesis', 'u ≠ -v   [hypothesis'] },
    { line: '1/(u^2 - v^2)', noOutput: ['Error'] },
    { line: 'factor(u^3*v - u*v^3) over ℚ', expect: ['(u-v)·(u+v)'] },
  ],
});

scenarios.push({
  name: '14. solve',
  steps: [
    { line: 'Let x ∈ ℝ' },
    { line: 'solve x^2 + x - 3 = 1', expect: ['x ∈ {(-√17 - 1)/2, (√17 - 1)/2}   [Solutions in ℝ of x^2 + x - 3 = 1]', 'x^2 + x - 3 = 1 ⇔ x^2 + x - 4 = 0   [Rearranged', 'Quadratic formula: Δ = b² - 4ac = 17 > 0'] },
    { line: 'solve x^2 = 4', expect: ['x ∈ {-2, 2}', 'Factorization (Giac): x^2 - 4 = (x - 2)·(x + 2), then zero product rule'] },
    { line: 'solve 2*x + 1 = 7', expect: ['x ∈ {3}', 'Linear equation'] },
    { line: 'solve x^2 + 1 = 0', expect: ['x ∈ ∅', 'ⅈ ∉ ℝ   [Computer algebra (Giac): not a real number]'] },
    { line: 'solve x^2 > 1', expect: ['x ∈ ]-∞, -1[ ∪ ]1, +∞[', 'sign of x^2 - 1: ]-∞, -1[: +, -1: 0, ]-1, 1[: −, 1: 0, ]1, +∞[: +'] },
    { line: 'solve x^2 - 3*x + 2 ≤ 0', expect: ['x ∈ [1, 2]'], noOutput: ['Rearranged'] },
    { line: 'solve x^2 ≠ 4', expect: ['x ∈ ℝ ∖ {-2, 2}'] },
    { line: 'Let n ∈ ℤ' },
    { line: 'solve n^2 < 10', expect: ['n ∈ {-3, -2, -1, 0, 1, 2, 3}', ']-√10, √10[ ∩ ℤ = {-3, -2, -1, 0, 1, 2, 3}'] },
    { line: 'solve 2*n = 3', expect: ['n ∈ ∅', '3/2 ∉ ℤ   [3/2 is not an integer]'] },
    { line: 'Let k ∈ ℕ' },
    { line: 'solve k^2 = 9', expect: ['k ∈ {3}', '-3 ∉ ℕ   [-3 is negative]'] },
    { line: 'Let t ∈ ℝ such that t > 0' },
    { line: 'solve t^2 = 4', expect: ['t ∈ {2}', '-2 is excluded: -2 > 0 is false'] },
    { line: 'solve t^2 > 1', expect: ['t ∈ ]1, +∞[', '(excluded by t > 0)'] },
    { line: 'Let z ∈ ℂ' },
    { line: 'solve z^2 + 1 = 0', expect: ['z ∈ {ⅈ, -ⅈ}'] },
    { line: 'Let a := 42' },
    { line: 'solve a^2 = 1764', expect: ['a ∈ {42}   [a = 42 is a solution]'] },
    { line: 'solve a = 3', expect: ['a ∈ ∅'] },
    { line: 'Let e ∈ {1, 2, 3}' },
    { line: 'solve e^2 - 3*e + 2 = 0', expect: ['e ∈ {1, 2}', 'e = 3: 3^2 - 3·3 + 2 = 0 is false'] },
    { line: 'Let S := solve(x^2 = 4)', expect: ['Let S := {-2, 2}'] },
    { line: 'Let S2 : = solve(x^2 > 1)', expect: ['Let S2 := ]-∞, -1[ ∪ ]1, +∞[' ] },
    { line: '2 ∈ S2 ?', expect: ['True'] },
    { line: '0 ∈ S2 ?', expect: ['False'] },
    { line: 'S2', expect: [']-∞, -1[ ∪ ]1, +∞['] },
    { line: 'Let F := {1, 2, 3}' },
    { line: 'F', expect: ['{1, 2, 3}'] },
    { line: '{1 + 1, sqrt(8), 3}', expect: ['{2, 2·√2, 3}'] },
    { line: 'ℝ - {1}', expect: ['ℝ ∖ {1}'] },
    { line: 'Let S3 := solve(x^2 + x - 1 > 0)', expect: ['Let S3 := ]-∞, (-√5 - 1)/2[ ∪ ](√5 - 1)/2, +∞['] },
    { line: 'approx(S3)', expect: [']-∞, -1.618033989[ ∪ ]0.6180339887, +∞['] },
    { line: 'approx(S3, 3)', expect: [']-∞, -1.62[ ∪ ]0.618, +∞['] },
    { line: 'Let T3 := approx(S3)', expect: ['Let T3 := ]-∞, -1.618033989[ ∪ ]0.6180339887, +∞['] },
    { line: 'T3', expect: [']-∞, -1.618033989[ ∪ ]0.6180339887, +∞['] },
    { line: '1 ∈ T3 ?', expect: ['True'] },
    { line: 'T3 = S3 ?', noOutput: ['True'] },
    { line: 'approx({sqrt(2), π})', expect: ['{1.414213562, 3.141592654}'] },
    { line: 'approx(solve(x^2 + 3*x - 5 = 0))', expect: ['{-4.192582404, 1.192582404}'] },
    { line: 'approx(solve(x^2 > 2), 3)', expect: [']-∞, -1.41[ ∪ ]1.41, +∞['] },
    { line: 'Let T4 := approx(solve(x^2 = 2), 4)', expect: ['Let T4 := {-1.414, 1.414}'] },
    { line: 'solve x^2 + x - 1 > 0', expect: ['    ≈ ]-∞, -1.618[ ∪ ]0.618, +∞['] },
    { line: 'solve x^2 = 2', expect: ['    ≈ {-1.414, 1.414}'] },
    { line: 'solve x^2 = 9', noOutput: ['≈'] },
    { line: 'solve x^2 + x + 1 = 0', expect: ['x ∈ ∅', '(ⅈ·√3 - 1)/2 ∉ ℝ   [Computer algebra (Giac): not a real number]'] },
    { line: 'solve z^2 + z + 1 = 0', expect: ['z ∈ {(ⅈ·√3 - 1)/2, (-ⅈ·√3 - 1)/2}'] },
    { line: '-2 ∈ S ?', expect: ['True'] },
    { line: 'Let y ∈ ℝ' },
    { line: 'solve x + y = 3 for x', expect: ['x ∈ {-y + 3}'] },
    { line: 'solve x + y = 3', error: ['several objects (x, y)'] },
    { line: 'solve x^5 - x + 1 = 0', error: ['no exact solution', 'nsolve'] },
    { line: 'solve w = 3', error: ['w is not declared'] },
    { line: 'Let m ∈ ℕ' },
    { line: 'solve m^2 - 5*m < 0', expect: ['m ∈ {1, 2, 3, 4}', '(excluded by m ≥ 0)'] },
  ],
});

scenarios.push({
  name: '15. nsolve: certified decimal solutions',
  steps: [
    { line: 'Let x ∈ ℝ' },
    { line: 'nsolve x^5 - x + 1 = 0', expect: ['x ∈ {-1.167303978}   [Approximate solutions in ℝ of x^5 - x + 1 = 0, 10 significant digits]', "x^5 - x + 1 has 1 distinct real root   [Sturm's theorem, in exact rational arithmetic]", 'exactly one root in an interval whose two ends round to -1.167303978'] },
    { line: 'nsolve x^5 - 5*x + 1 = 0, 5', expect: ['x ∈ {-1.5417, 0.20006, 1.4405}', '3 distinct real roots'] },
    { line: 'nsolve x^2 = 2', expect: ['x ∈ {-1.414213562, 1.414213562}'] },
    { line: 'nsolve x^2 + 1 = 0', expect: ['x ∈ ∅', '0 distinct real roots'] },
    { line: 'nsolve x^5 - 5*x + 1 > 0, 4', expect: ['x ∈ ]-1.542, 0.2001[ ∪ ]1.441, +∞['] },
    { line: 'nsolve x^2 - 2.25 = 0, 1', expect: ['x ∈ {-2, 2}', '1 significant digit]', 'Exact root'] },
    { line: 'Let S4 := nsolve(x^5 - x + 1 = 0)', expect: ['Let S4 := {-1.167303978}'] },
    { line: 'S4', expect: ['{-1.167303978}'] },
    { line: 'Let t ∈ ℝ such that t > 0' },
    { line: 'nsolve t^5 - 5*t + 1 = 0, 6', expect: ['t ∈ {0.200064, 1.4405}', '-1.54165 is excluded: t > 0 is false there'] },
    { line: 'Let n ∈ ℤ' },
    { line: 'nsolve n^3 - 8 = 0', expect: ['n ∈ {2}'] },
    { line: 'nsolve n^5 - 5*n + 1 = 0', expect: ['n ∈ ∅', 'Not a rational number'] },
    { line: 'Let e ∈ {1, 2, 3}' },
    { line: 'nsolve e^2 = 2*e', expect: ['e ∈ {2}'] },
    { line: 'Let z ∈ ℂ' },
    { line: 'nsolve z^2 + 1 = 0', error: ['only real solutions'] },
  ],
});

scenarios.push({
  name: '16. Unbounded intervals and interval membership',
  steps: [
    { line: 'Let A := [0, +∞[', expect: ['Let A := ℝ₊'] },
    { line: 'Let B := [1, +oo[', expect: ['Let B := [1, +∞['] },
    { line: 'Let C := ]-oo, 3]', expect: ['Let C := ]-∞, 3]'] },
    { line: '2 ∈ A ?', expect: ['True'] },
    { line: '-1 ∈ A ?', expect: ['False'] },
    { line: 'Let x ∈ [0, +∞[' },
    { line: 'why x ≥ 0', expect: ['x ≥ 0   [Definition of an interval: x ∈ [a, +∞[ ⇒ a ≤ x]', 'x ∈ ℝ₊   [hypothesis, statement 6]'] },
    { line: 'sqrt(x)', expect: ['√x'] },
    { line: 'Let y ∈ ]1, 3]' },
    { line: 'why y > 0', expect: ['y > 1   [Definition of an interval: x ∈ ]a, b] ⇒ a < x ∧ x ≤ b]'] },
    { line: 'y^2 ≤ 9 ?', expect: ['True'] },
    { line: 'solve y^2 = 4', expect: ['y ∈ {2}', '-2 is excluded: -2 > 1 is false'] },
    { line: 'solve y^2 > 4', expect: ['y ∈ ]2, 3]'] },
    { line: 'Let e ∈ [0, 1] such that e > 2', error: ['Contradiction: e > 2 contradicts e ≤ 1'] },
    { line: '+3 - +2', expect: ['1'] },
    { line: 'Let a1 ∈ RR+', expect: ['Let a1 ∈ ℝ₊'] },
    { line: 'why a1 ≥ 0', expect: ['a1 ≥ 0   [Definition of an interval: x ∈ [a, +∞[ ⇒ a ≤ x]'] },
    { line: 'sqrt(a1)', expect: ['√a1'] },
    { line: 'Let b1 ∈ ℝ*', expect: ['Let b1 ∈ ℝ*'] },
    { line: '1/b1', noOutput: ['Error'] },
    { line: 'Let c1 ∈ RR+*', expect: ['Let c1 ∈ ℝ₊*'] },
    { line: 'ln(c1) ∈ ℝ ?', expect: ['True'] },
    { line: 'Let d1 ∈ ZZ+', expect: ['Let d1 ∈ ℤ₊'] },
    { line: 'why d1 ∈ ℕ', expect: ['d1 ∈ ℕ   [Natural numbers: n ∈ ℤ ∧ n ≥ 0 ⇒ n ∈ ℕ]'] },
    { line: 'Let e1 ∈ NN*', expect: ['Let e1 ∈ ℕ*'] },
    { line: 'e1 ≥ 1 ?', expect: ['True'] },
    { line: 'Let f1 ∈ ℚ₊*', expect: ['Let f1 ∈ ℚ₊*'] },
    { line: 'f1 > 0 ?', expect: ['True'] },
    { line: 'Let g1 ∈ CC*', expect: ['Let g1 ∈ ℂ*'] },
    { line: '1/g1', noOutput: ['Error'] },
    { line: 'Let h1 ∈ CC+', error: ['ℂ has no order: ℂ₊ is not defined'] },
    { line: 'NN+', expect: ['ℕ'] },
    { line: 'Let k1 := RR + 1', error: ['Non-sense'] },
    { line: 'Let m1 ∈ ℝ₊*' },
    { line: 'solve m1^2 = 4', expect: ['m1 ∈ {2}', '-2 is excluded: -2 > 0 is false'] },
    { line: '-1 ∈ RR+ ?', expect: ['False'] },
    { line: 'Let E5 := [0, 3[ ∩ ℕ', expect: ['Let E5 := [0, 3[ ∩ ℕ'] },
    { line: 'why E5 = {0, 1, 2}', expect: ['E5 = {0, 1, 2}   [Computation on sets: [0, 3[ ∩ ℕ = {0, 1, 2}]', '└─ E5 = [0, 3[ ∩ ℕ   [definition, statement'] },
    { line: 'E5 = {0, 1, 2, 3} ?', expect: ['False'] },
    { line: 'E5 = {2, 1, 0, 1} ?', expect: ['True'] },
    { line: 'why E5 = [0, 2]', expect: ['False', 'is finite, [0, 2] is not'] },
    { line: 'E5', expect: ['{0, 1, 2}'] },
    { line: '{1, 2} ∪ {3} = {1, 2, 3} ?', expect: ['True'] },
    { line: '{1, 2, 3} ∖ ℕ* = ∅ ?', expect: ['True'] },
    { line: 'ℤ ∩ ]-2, 2] = {-1, 0, 1, 2} ?', expect: ['True'] },
    { line: 'ℕ ∩ ]-∞, 2] = {0, 1, 2} ?', expect: ['True'] },
  ],
});

scenarios.push({
  name: '17. Equality and inclusion of sets of numbers',
  steps: [
    { line: 'why ℝ₊ ∩ ℤ = ℕ', expect: ['ℝ₊ ∩ ℤ = ℕ   [Computation on sets: the same elements in each part of ℝ cut at the bounds, for each kind of number]'] },
    { line: 'RR+ inter ZZ = NN ?', expect: ['True'] },
    { line: 'why ℤ = ℕ', expect: ['ℤ ≠ ℕ   [Computation on sets: -1 ∈ ℤ but -1 ∉ ℕ]'] },
    { line: 'why ℚ = ℝ', expect: ['ℚ ≠ ℝ   [Computation on sets: ℝ contains irrational numbers, ℚ does not]'] },
    { line: 'why ℝ = ℂ', expect: ['ℂ contains non-real complex numbers (ⅈ), ℝ does not'] },
    { line: 'why ℕ ⊆ ℤ', expect: ['ℕ ⊆ ℤ   [Inclusion of number sets: ℕ ⊊ ℤ ⊊ ℚ ⊊ ℝ ⊊ ℂ]'] },
    { line: 'ℤ ⊆ ℕ ?', expect: ['False'] },
    { line: 'Let E6 := [0, 3[ ∩ ℕ' },
    { line: 'why E6 ⊆ ℕ', expect: ['E6 ⊆ ℕ   [Computation on sets: every element of the first set is in the second', '└─ E6 = [0, 3[ ∩ ℕ   [definition'] },
    { line: 'E6 ⊆ [0, 2] ?', expect: ['True'] },
    { line: 'why E6 ⊆ ]0, 2]', expect: ['False', 'E6 ⊈ ]0, 2]   [Computation on sets: 0 ∈ [0, 3[ ∩ ℕ but 0 ∉ ]0, 2]]'] },
    { line: ']0, 1[ ⊆ [0, 1] ?', expect: ['True'] },
    { line: 'why [0, 1] ⊆ ]0, 1[', expect: ['[0, 1] ⊈ ]0, 1[   [Computation on sets: 0 ∈ [0, 1] but 0 ∉ ]0, 1[]'] },
    { line: 'ℝ* = ]-∞, 0[ ∪ ]0, +∞[ ?', expect: ['True'] },
    { line: 'ℤ ∖ ℕ = ℤ ∩ ]-∞, -1] ?', expect: ['True'] },
    { line: ']0, 1[ ∩ ℤ = ∅ ?', expect: ['True'] },
    { line: '[0, 8] ∩ (ℚ ∖ ℤ) ⊆ ]0, 8[ ?', expect: ['True'] },
    { line: 'ℚ₊* ⊆ ℝ₊ ?', expect: ['True'] },
    { line: 'why ℝ₊ ⊆ ℚ₊', expect: ['False', 'ℝ₊ contains irrational numbers of ]0, +∞[, ℚ₊ does not'] },
    { line: 'why ℕ ⊊ ℤ', expect: ['ℕ ⊊ ℤ   [Inclusion of number sets: ℕ ⊊ ℤ ⊊ ℚ ⊊ ℝ ⊊ ℂ]'] },
    { line: 'why ℝ₊ ∩ ℤ ⊊ ℕ', expect: ['False', 'Definition of a strict inclusion: A ⊊ B ⇔ A ⊆ B ∧ A ≠ B; here ℝ₊ ∩ ℤ = ℕ'] },
    { line: 'why E6 ⊊ ℕ', expect: ['True', 'here every element of the first set is in the second'] },
    { line: 'why ℕ ⊂ ℝ', expect: ['ℕ ⊆ ℝ'] },
    { line: 'Let F6 ∈ 𝒫(ℝ)' },
    { line: 'F6 ⊆ ℝ ?', expect: ['True'] },
    { line: 'Let G6 ∈ 𝒫(ℝ)' },
    { line: 'Let H6 ∈ 𝒫(ℝ)' },
    { line: 'Assume G6 ⊊ F6' },
    { line: 'Assume F6 ⊆ H6' },
    { line: 'why G6 ⊊ H6', expect: ['True', 'Transitivity of inclusion, strict on the left'] },
    { line: 'why G6 ≠ F6', expect: ['True', 'Definition of a strict inclusion: A ⊊ B ⇔ A ⊆ B ∧ A ≠ B'] },
  ],
});

scenarios.push({
  name: '18. Declaring a part of a set',
  steps: [
    { line: 'Let E7 subset RR', expect: ['Let E7 ⊆ ℝ'] },
    { line: 'Let F7 ⊊ E7', expect: ['Let F7 ⊊ E7'] },
    { line: 'Let A7, B7 ⊆ NN such that A7 ⊆ B7', expect: ['Let A7, B7 ⊆ ℕ such that A7 ⊆ B7'] },
    { line: 'Let x7 in F7' },
    { line: 'why x7 ∈ ℝ', expect: ['x7 ∈ ℝ   [Elements of a subset: x ∈ E ∧ E ⊆ S ⇒ x ∈ S]', 'F7 ⊆ E7   [Definition of a strict inclusion'] },
    { line: 'why F7 ⊊ ℝ', expect: ['Transitivity of inclusion, strict on the left'] },
    { line: 'why E7 - {0} ⊆ ℝ', expect: ['E7 ∖ {0} ⊆ ℝ   [Transitivity of inclusion', 'E7 ∖ {0} ⊆ E7   [A set difference is a part of the set: A ∖ B ⊆ A]'] },
    { line: 'ℕ ⊆ E7 ?', expect: ['Unknown'] },
  ],
});

scenarios.push({
  name: '19. Approximating complex numbers',
  steps: [
    { line: '1 + 2ⅈ', expect: ['1+2·ⅈ'] },
    { line: 'approx(√2 + πⅈ)', expect: ['1.414213562 + 3.141592654ⅈ'] },
    { line: 'approx(√2 - πⅈ, 3)', expect: ['1.41 - 3.14ⅈ'] },
    { line: 'Let z8 := approx(√2 + πⅈ, 3)', expect: ['Let z8 := 1.41 + 3.14ⅈ'] },
    { line: 'z8', expect: ['1.41 + 3.14ⅈ'] },
    { line: 'approx(3ⅈ)', expect: ['3ⅈ'] },
    { line: 'approx(-ⅈ/7)', expect: ['-0.1428571429ⅈ'] },
    { line: 'approx(1/3 + ⅈ)', expect: ['0.3333333333 + ⅈ'] },
    { line: 'approx(exp(ⅈ*π/3))', expect: ['0.5 + 0.8660254038ⅈ'] },
    { line: 'round(√2 + πⅈ, 2)', expect: ['1.41 + 3.14ⅈ'] },
    { line: 'round(√2 - ⅈ/3, 0)', expect: ['1'] },
    { line: 'floor(√2 + πⅈ)', error: ['floor needs a real number (√2 + π·ⅈ is not)'] },
    { line: 'Let s8 ∈ ℂ' },
    { line: 'solve s8^2 + s8 + 1 = 0', expect: ['≈ {-0.5 + 0.866ⅈ, -0.5 - 0.866ⅈ}'] },
    { line: 'Let S8 := solve(s8^2 + s8 + 1 = 0)' },
    { line: 'approx(S8, 2)', expect: ['{-0.5 + 0.87ⅈ, -0.5 - 0.87ⅈ}'] },
    { line: 'approx(2ⅈ) = 2ⅈ ?', expect: ['True'] },
  ],
});

scenarios.push({
  name: "20. Euler's number",
  steps: [
    { line: 'ⅇ', expect: ['ⅇ'] },
    { line: 'exp(1)', expect: ['ⅇ'] },
    { line: 'ln(ⅇ^3)', expect: ['3'] },
    { line: 'approx(ⅇ, 30)', expect: ['2.71828182845904523536028747135'] },
    { line: '2ⅇ', expect: ['2·ⅇ'] },
    { line: '2πⅈ', expect: ['2·ⅈ·π'] },
    { line: 'why ⅇ < 3', expect: ['ⅇ < 3   [Interval arithmetic]'] },
    { line: 'ⅇ > 2.7 ?', expect: ['True'] },
    { line: 'exp(ⅈπ) + 1', expect: ['0'] },
    { line: 'approx(ⅇ^(ⅈπ/4))', expect: ['0.7071067812 + 0.7071067812ⅈ'] },
    { line: 'Let e := 3', expect: ['Let e := 3'] },
    { line: 'e + ⅇ', expect: ['ⅇ+3'] },
  ],
});

scenarios.push({
  name: '21. Non-linear hypotheses, factored',
  steps: [
    { line: 'Let x9 in RR st x9^2 - 1 != 0' },
    { line: 'x9 in {-1, 1} ?', expect: ['False'] },
    { line: 'why x9 ∈ {-1, 1}', expect: ['x9 ∉ {-1, 1}   [Elements of a finite set: x ≠ a ∧ x ≠ b ∧ … ⇒ x ∉ {a, b, …}]',
      'x9 + 1 ≠ 0   [Zero product rule: a·b ≠ 0 ⇒ a ≠ 0 ∧ b ≠ 0]', '(x9 - 1)·(x9 + 1) ≠ 0   [Factorization (Giac): x9^2 - 1 = (x9 - 1)·(x9 + 1)]',
      'x9^2 - 1 ≠ 0   [hypothesis', '[shown above]'] },
    { line: 'x9 ∈ {1, 2} ?', expect: ['Independent'] },
    { line: 'Let y9 in RR st (y9 - 2)*(y9 + 3) != 0' },
    { line: 'y9 = 2 ?', expect: ['False'] },
    { line: 'Let t9 in RR st t9^2 - 4*t9 + 4 = 0' },
    { line: 'why t9 = 2', expect: ['t9 = 2   [Elements of a finite set: x ∈ {a} ⇒ x = a]', 't9 ∈ {2}   [Solutions in ℝ of t9^2 - 4·t9 + 4 = 0]'] },
    { line: 'Let r9 in RR st (r9 - 1)^2*(r9 + 1)^2 = 0 and r9 > 0' },
    { line: 'why r9 - 1 = 0', expect: ['True'] },
    { line: 't9 ∈ {0, 2} ?', expect: ['True'] },
    { line: 'Let u9 in RR st u9^3 - u9 != 0' },
    { line: 'u9 ∉ {-1, 0, 1} ?', expect: ['True'] },
    { line: 'Let a9, b9 in RR st a9^2 - b9^2 != 0' },
    { line: 'why a9 ≠ b9', expect: ['(a9 - b9)·(a9 + b9) ≠ 0   [Factorization (Giac)'] },
  ],
});

scenarios.push({
  name: '22. Reasoning by cases',
  steps: [
    { line: 'Let z10 in RR st z10^2 > 4' },
    { line: 'z10 in [-2, 2] ?', expect: ['False'] },
    { line: 'why z10 ∈ [-2, 2]', expect: ['z10 ∉ [-2, 2]   [Reasoning by cases: z10 ∈ ]-∞, -2[ ∪ ]2, +∞[]',
      'z10 ∈ ]-∞, -2[ ∪ ]2, +∞[   [Solutions in ℝ of z10^2 > 4]', 'case z10 ∈ ]-∞, -2[: z10 ∉ [-2, 2]   [Definition of an interval',
      'z10 < -2   [Definition of an interval: x ∈ ]-∞, b[ ⇒ x < b]', 'case z10 ∈ ]2, +∞[: z10 ∉ [-2, 2]   [Definition of an interval', 'z10 > 2'] },
    { line: 'z10 = 1 ?', expect: ['False'] },
    { line: 'Let x10 in RR st x10^2 = 1' },
    { line: 'x10 ∈ {-1, 1} ?', expect: ['True'] },
    { line: 'x10 = 1 ?', expect: ['Independent'] },
    { line: 'why x10^4 = 1', expect: ['x10^4 = 1   [Reasoning by cases: x10 ∈ {-1, 1}]', 'case x10 = -1: x10^4 = 1   [x10 replaced by -1]', '(-1)^4 = 1   [Exact computation]'] },
    { line: 'why |x10| = 1', expect: ['|-1| = 1   [Exact computation]'] },
    { line: 'x10 > 2 ?', expect: ['False'] },
    { line: 'Let y10 in RR st y10^2 = 1 and y10 > 0' },
    { line: 'why y10 = 1', expect: ['y10 = 1   [Elements of a finite set: x ∈ {a} ⇒ x = a]', '-1 is excluded: -1 > 0 is false'] },
    { line: 'Let w10 in RR st w10^2 <= 4' },
    { line: 'why w10 <= 2', expect: ['w10 ∈ [-2, 2]   [Solutions in ℝ of w10^2 ≤ 4]'] },
  ],
});

scenarios.push({
  name: '23. Disjunctions and several objects',
  steps: [
    { line: 'Let s11 in RR st s11 < 0 or s11 > 1' },
    { line: 'why s11 ∉ [0, 1]', expect: ['s11 ∉ [0, 1]   [Reasoning by cases: s11 < 0 ∨ s11 > 1]', 'case s11 > 1: s11 ∉ [0, 1]', 's11 > 1   [case]'] },
    { line: 's11 = 1/2 ?', expect: ['False'] },
    { line: 'why s11^2 > 0', expect: ['case s11 > 1: s11^2 > 0', '└─ s11 > 1   [case]'] },
    { line: 'Let u11, v11 in RR st u11*v11 = 0 and u11 = 1' },
    { line: 'why v11 = 0', expect: ['v11 = 0   [Reasoning by cases: u11 = 0 ∨ v11 = 0]', 'u11 = 0 ∨ v11 = 0   [Zero product rule: a·b = 0 ⇒ a = 0 ∨ b = 0]', 'case u11 = 0   [impossible: contradicts u11 = 1'] },
    { line: 'Let x11, y11 in RR st x11^2 + y11^2 < 1' },
    { line: 'x11 in ]-1, 1[ ?', expect: ['True'] },
    { line: 'why y11 > -1', expect: ['y11 ∈ ]-1, 1[   [Solutions in ℝ of y11^2 < 1]', 'y11^2 < 1   [Linear arithmetic: the sum of the premises]', 'x11^2 ≥ 0'] },
    { line: 'x11 = 1 ?', expect: ['False'] },
    { line: 'Let a11, b11 in RR st a11^2 + b11^2 = 1' },
    { line: 'why a11 ∈ [-1, 1]', expect: ['a11 ∈ [-1, 1]   [Solutions in ℝ of a11^2 ≤ 1]'] },
    { line: 'a11 = 2 ?', expect: ['False'] },
    { line: 'Let p11, q11 in RR st p11 + q11^2 <= 3' },
    { line: 'p11 <= 3 ?', expect: ['True'] },
  ],
});

async function main(): Promise<void> {
  useNodeGiac();
  let failures = 0;
  let checks = 0;
  for (const sc of scenarios) {
    console.log(`\n${sc.name}`);
    const engine = newEngine();
    for (const step of sc.steps) {
      let out = '';
      let err: string | null = null;
      try {
        out = await engine.run(step.line);
      } catch (e) {
        if (!(e instanceof Error)) throw e;
        err = e.message;
        if (!(e instanceof S4MError) && !step.error) err = `[unexpected] ${err}`;
      }
      const problems: string[] = [];
      if (step.error) {
        if (err === null) problems.push('an error was expected');
        else for (const s of step.error) if (!err.includes(s)) problems.push(`error without "${s}"`);
      } else if (err !== null) problems.push(`unexpected error: ${err}`);
      for (const s of step.expect ?? []) if (!out.includes(s)) problems.push(`output without "${s}"`);
      for (const s of step.noOutput ?? []) if (out.includes(s)) problems.push(`output should not contain "${s}"`);
      checks++;
      const shown = (err ?? out).split('\n');
      console.log(`  ${problems.length ? '✗' : '✓'} s4m> ${step.line}`);
      for (const l of shown) if (l) console.log(`        ${l}`);
      for (const p of problems) console.log(`        !! ${p}`);
      if (problems.length) failures++;
    }
  }
  console.log(`\n${checks - failures}/${checks} steps passed`);
  process.exit(failures ? 1 : 0);
}

void main();
