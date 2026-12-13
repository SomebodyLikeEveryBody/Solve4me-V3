/*
 * The five feasibility scenarios. Run with `npm test`.
 */
import { S4MError } from '../src/core/engine';
import { newEngine } from '../src/core/setup';

declare const process: { exit(code: number): never };

interface Step {
  line: string;
  /** Substrings the output must contain. */
  expect?: string[];
  /** The line must fail with an error containing these substrings. */
  error?: string[];
}

const scenarios: { name: string; steps: Step[] }[] = [
  {
    name: '1. Chaînage et justification',
    steps: [
      { line: 'Let E ∈ 𝒫(ℝ)' },
      { line: 'Let x ∈ E' },
      { line: 'x ∈ ℝ ?', expect: ['True'] },
      { line: 'why x ∈ ℝ', expect: ['théorème member_subset', 'hypothèse, ligne 2', 'théorème powerset_member', 'hypothèse, ligne 1'] },
      { line: 'x ∈ ℕ ?', expect: ['Unknown'] },
    ],
  },
  {
    name: '2. Indépendance avec deux exemples',
    steps: [
      { line: 'Let x ∈ ℝ' },
      { line: 'x > 0 ?', expect: ['Independent', 'vrai pour x = 1', 'faux pour x = 0'] },
      { line: 'Assume x > 2' },
      { line: 'x > 0 ?', expect: ['True'] },
      { line: 'why x > 0', expect: ['théorème lt_trans', 'hypothèse, ligne 3', '0 < 2'] },
      { line: 'Let n ∈ ℕ such that n < 3' },
      { line: 'n ≥ 1 ?', expect: ['Independent', 'vrai pour n = 1', 'faux pour n = 0'] },
      { line: 'n < 5 ?', expect: ['True'] },
      { line: 'n ≥ 3 ?', expect: ['False'] },
    ],
  },
  {
    name: '3. Raisonnement de licence en plusieurs étapes',
    steps: [
      { line: 'Let f ∈ 𝓕_A([0, 1] → ℝ)' },
      { line: 'f is bounded ?', expect: ['Unknown'] },
      { line: 'Assume f is continuous' },
      { line: 'f is bounded ?', expect: ['True'] },
      {
        line: 'why f is bounded',
        expect: ['théorème bounded_image', 'théorème compact_bounded', 'théorème continuous_image_compact', 'théorème compact_segment', '0 ≤ 1', 'théorème image_in_codomain'],
      },
    ],
  },
  {
    name: '4. Contradiction et atomicité',
    steps: [
      { line: 'Let E ∈ 𝒫(ℕ) such that 1/2 ∈ E', error: ['Contradiction', '1/2 ∈ ℕ', 'définition de ℕ', 'Rien n\'a été ajouté'] },
      { line: 'E ∈ 𝒫(ℕ) ?', error: ['E n\'est pas déclaré'] },
      { line: 'Let E ∈ 𝒫(ℕ)' }, // possible again: the failed line left nothing behind
      { line: '1/2 ∈ E ?', expect: ['False'] },
      { line: 'why 1/2 ∈ E', expect: ['par l\'absurde', '1/2 ∈ ℕ'] },
      { line: 'Assume 1/2 ∈ E', error: ['Contradiction'] },
      { line: 'Let E ∈ ℝ', error: ['déjà déclaré'] },
    ],
  },
  {
    name: '5. Calcul formel avec corps explicite',
    steps: [
      { line: 'factor(x^4 - 4) over ℚ', expect: ['(x^2-2)·(x^2+2)'] },
      { line: 'factor(x^4 - 4) over ℝ', expect: ['x-√2', 'x+√2', 'x^2+2'] },
      { line: 'factor(x^4 - 4) over ℂ', expect: ['i·√2'] },
      { line: 'factor(x^30 - 1) over ℚ', expect: ['(x-1)', 'x^8'] },
    ],
  },
];

async function main(): Promise<void> {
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
        if (!(e instanceof S4MError) && !step.error) err = `[inattendu] ${err}`;
      }
      const problems: string[] = [];
      if (step.error) {
        if (err === null) problems.push('une erreur était attendue');
        else for (const s of step.error) if (!err.includes(s)) problems.push(`erreur sans « ${s} »`);
      } else if (err !== null) problems.push(`erreur inattendue : ${err}`);
      for (const s of step.expect ?? []) if (!out.includes(s)) problems.push(`sortie sans « ${s} »`);
      checks++;
      const shown = (err ?? out).split('\n');
      console.log(`  ${problems.length ? '✗' : '✓'} s4m> ${step.line}`);
      for (const l of shown) if (l) console.log(`        ${l}`);
      for (const p of problems) console.log(`        !! ${p}`);
      if (problems.length) failures++;
    }
  }
  console.log(`\n${checks - failures}/${checks} étapes conformes`);
  process.exit(failures ? 1 : 0);
}

void main();
