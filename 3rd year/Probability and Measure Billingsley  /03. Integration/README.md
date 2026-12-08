# Chapter 3. Integration

Selected Lean 4 results from Patrick Billingsley, *Probability and Measure*,
third edition, Chapter 3, printed pp. 199–253.

| Section | Lean coverage |
| --- | --- |
| §15. The integral | Simple-function integral formula, monotonicity and linearity of the nonnegative integral, and zero, positivity, and almost-everywhere finiteness criteria. |
| §16. Properties of the integral | Monotone convergence, Fatou, dominated and bounded convergence, integration of nonnegative series and dominated partial sums, continuity and differentiation under the integral, disjoint set integrals, uniqueness from all set integrals, densities, Scheffé's convergence and setwise bound, pushforwards, and the forward Vitali theorem in (L^1). |
| §17. The integral with respect to Lebesgue measure | Approximation by compactly supported continuous functions, a fundamental theorem of calculus for interval integrals, and Jacobian change of variables on measurable domains. |
| §18. Product measure and Fubini's theorem | Measurable sections, existence and uniqueness of the product measure, and both orders of Tonelli and Fubini with measurability and integrability of the iterated integrands. The file also includes ordinary interval integration by parts. |
| §19. The (L^p) spaces | Hölder's inequality for nonnegative real functions, completeness, simple-function density, and separability under a countably generated σ-algebra and σ-finite measure. |

The bounded-interval step approximation and Riemann comparison in §17,
Stieltjes integration by parts in Theorem 18.4, the converse
uniform-integrability result in §16, and dual representation and sequential
weak compactness in Theorems 19.3 and 19.4 remain outside this formalization.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. Run
`lake env lean /path/to/BillingsleyChapter03.lean` from that Mathlib checkout.
