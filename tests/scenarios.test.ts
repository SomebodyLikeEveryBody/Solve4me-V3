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
      { line: 'why x ∈ ℝ', expect: ['theorem member_subset', 'hypothesis, statement 2', 'theorem powerset_member', 'hypothesis, statement 1'] },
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
      { line: 'why x > 0', expect: ['x > 0   [linear arithmetic]', 'x > 2   [hypothesis, statement 3]'] },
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
        expect: ['theorem bounded_image', 'theorem compact_bounded', 'theorem continuous_image_compact', 'theorem compact_segment', '0 ≤ 1', 'theorem image_in_codomain'],
      },
    ],
  },
  {
    name: '4. Contradiction and atomicity',
    steps: [
      { line: 'Let E ∈ 𝒫(ℕ) such that 1/2 ∈ E', error: ['Contradiction', '1/2 ∈ ℕ', 'definition of ℕ', 'Nothing was added'] },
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
      { line: 'factor(x^4 - 4) over ℂ', expect: ['i·√2'] },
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
      { line: 'why 2*a = 84', expect: ['2·a = 84   [exact computation]', '└─ a = 42   [definition, statement 1]'] },
      { line: 'why a != 43', expect: ['a ≠ 43   [exact computation]', '└─ a = 42   [definition, statement 1]'] },
      { line: 'Let s3 := a + b', expect: ['Let s3 := a + b'] },
      { line: 'why s3 > 48', expect: ['s3 > 48', 's3 = a + b   [definition, statement 9]', 'a = 42   [definition, statement 1]', 'b = 13/2   [definition, statement 2]'] },
      { line: '1/3 + 1/6', expect: ['1/2'] },
      { line: 'sqrt(2) * sqrt(8)', expect: ['4'] },
      { line: 'sqrt(2)', expect: ['√2'], noOutput: ['='] },
      { line: 'sqrt(12)', expect: ['2·√3'] },
      { line: 'approx(sqrt(2))', expect: ['1.414213562'] },
      { line: 'sqrt(-4)', error: ['√ needs -4 ≥ 0, which is false', '2·i', '-2·i'] },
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
      { line: 'why c > d', expect: ['c > d', 'numerical bounds (interval arithmetic)'] },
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
      { line: 'why sqrt(2)*sqrt(8) = 4', expect: ['√2·√8 = 4', 'computer algebra (Giac): the difference simplifies to 0'] },
      { line: 'sqrt(2)*sqrt(8) ≠ 4 ?', expect: ['False'] },
      { line: 'sqrt(12) = 2*sqrt(3) ?', expect: ['True'] },
      { line: 'sqrt(2) ≠ 1.4142 ?', expect: ['True'] },
      { line: 'Let u, v ∈ ℝ' },
      { line: '(u + v)^2 = u^2 + 2*u*v + v^2 ?', expect: ['True'] },
      { line: '(u + v)^2 = u^2 + v^2 ?', expect: ['Independent'] },
      { line: '(u^2 - 1)/(u - 1) = u + 1 ?', error: ['division needs u - 1 ≠ 0, which is not proved'] },
      { line: 'Let r ∈ ℝ such that r ≠ 1' },
      { line: '(r - 1)/(r - 1)', expect: ['1'] },
      { line: 'why r - 1 ≠ 0', expect: ['r - 1 ≠ 0   [linear arithmetic]', 'r ≠ 1   [hypothesis'] },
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
    { line: 'why y ≠ 1', expect: ['y ≠ 1   [definition of a finite set]', 'y ∉ {1}   [theorem setminus_right]', 'hypothesis, statement 1'] },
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
    { line: 'Assume y = 1', error: ['by linear arithmetic, it contradicts y ≠ 1 from statement 1'] },
    { line: 'Let w ∈ ℝ' },
    { line: 'Assume w ≠ 3' },
    { line: 'Assume w = 3', error: ['it contradicts w ≠ 3 in statement 23'] },
    { line: 'Assume ¬(q2 ∈ F2)', error: ['whereas q2 ∈ F2 from statement 14 is established'] },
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
    { line: 'why x < y + 1', expect: ['x < y + 1   [linear arithmetic]', 'x < z   [hypothesis, statement 7]', 'z ≤ y + 1   [hypothesis, statement 7]'] },
    { line: 'x < y ?', expect: ['Unknown'] },
    { line: 'Let u, v ∈ ℝ such that u ≠ v and u ≤ v' },
    { line: 'why u < v', expect: ['u < v   [linear arithmetic]', 'u ≠ v   [hypothesis', 'u ≤ v   [hypothesis'] },
    { line: 'x ≥ y + 1 ?', expect: ['False'] },
    { line: 'Let a, b ∈ ℝ', expect: ['Let a, b ∈ ℝ'] },
    { line: 'Assume a = b + 2', expect: ['Assume a = b + 2'] },
    { line: 'why a - b > 1', expect: ['a - b > 1   [linear arithmetic]', 'a = b + 2   [hypothesis, statement 14]'] },
    { line: 'a + b = 2*b + 2 ?', expect: ['True'] },
    { line: 'Assume b > a', error: ['Contradiction', 'by linear arithmetic, it contradicts a = b + 2 in statement 14'] },
    { line: 'Let n ∈ ℕ', expect: ['Let n ∈ ℕ'] },
    { line: 'why n + 1 > 0', expect: ['n + 1 > 0   [linear arithmetic]', '0 ≤ n   [theorem nat_nonneg]'] },
    { line: 'x^2 + 1 > x^2 ?', expect: ['True'] },
    { line: 'x^2 + 1 > 0 ?', expect: ['True'] },
    { line: 'Let c, d, e, g ∈ ℝ such that c ≤ d and d ≤ e and e ≤ g and g ≤ c', expect: ['Let c, d, e, g'] },
    { line: 'why d = g', expect: ['d = g   [linear arithmetic]', 'd ≤ e   [hypothesis, statement 22]'] },
    { line: 'Assume x < x', error: ['x < x, it is false (linear arithmetic)'] },
  ],
});

scenarios.push({
  name: '9. Linear arithmetic on integers',
  steps: [
    { line: 'Let n, m ∈ ℤ', expect: ['Let n, m ∈ ℤ'] },
    { line: 'Assume n > 2', expect: ['Assume n > 2'] },
    { line: 'why n ≥ 3', expect: ['n ≥ 3   [linear arithmetic on integers]', 'n > 2   [hypothesis, statement 2]', 'n ∈ ℤ   [hypothesis, statement 1]'] },
    { line: '2*n ≠ 1 ?', expect: ['True'] },
    { line: '2*n + 4*m = 3 ?', expect: ['False'] },
    { line: 'Let k ∈ ℤ such that 0 < k and k < 1', error: ['Contradiction', 'linear arithmetic on integers'] },
    { line: 'Let p ∈ ℕ such that p ≠ 3 and 3 ≤ p and p ≤ 4', expect: ['Let p ∈ ℕ'] },
    { line: 'why p = 4', expect: ['p = 4   [linear arithmetic on integers]', 'p ≠ 3', 'p ∈ ℕ'] },
    { line: 'Let r ∈ ℤ such that r ≠ 3 and r ≠ 4 and 3 ≤ r and r ≤ 4', error: ['Contradiction'] },
    { line: 'Let t ∈ ℝ such that t > 2' },
    { line: 't ≥ 3 ?', noOutput: ['True', 'False'] }, // a real: no rounding
    { line: '2*n^2 ≠ 1 ?', expect: ['True'] },
    { line: 'Let i ∈ ℕ such that 2*i ≤ 5' },
    { line: 'why i ≤ 2', expect: ['i ≤ 2   [linear arithmetic on integers]'] },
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
