/** Notebook shown on first start and by the "Example" button. */
export const EXAMPLE_NOTEBOOK: string[] = [
  `# Solving: the solutions among the values the unknown can take
Let s ∈ ℝ
solve s^2 + s - 3 = 1
solve s^2 > 1`,
  `# 1. Chaining and justification
Let E ∈ 𝒫(ℝ)
Let x ∈ E
why x ∈ ℝ`,
  `# 2. Independence: the hypotheses do not settle it
Let y ∈ ℝ
y > 0 ?`,
  `Assume y > 2
why y > 0`,
  `# 3. Multi-step undergraduate reasoning
Let f ∈ 𝓕_A([0, 1] → ℝ)
f is bounded ?
Assume f is continuous
why f is bounded`,
  `# 4. A contradiction is rejected and leaves no trace
Let F ∈ 𝒫(ℕ) such that 1/2 ∈ F`,
  `Let F ∈ 𝒫(ℕ)
why 1/2 ∈ F`,
  `# 5. Evaluation: exact by default, domains checked
Let a := 42
2*a
sqrt(2) * sqrt(8)
approx(sqrt(2))
approx(π, 30)
round(sqrt(2), 3)
floor(π, 4)`,
  `sqrt(-4)`,
  `# 6. Computer algebra (Giac), over an explicit field
factor(t^4 - 4) over ℚ
factor(t^4 - 4) over ℝ
factor(t^4 - 4) over ℂ`,
];
