# Chapter 12 · Markov Chain Monte Carlo

Lean 4 formalization of the finite-state algorithms in Chapter 12 of *Introduction to Probability* by Joseph K. Blitzstein and Jessica Hwang.

| Source | Lean coverage |
| --- | --- |
| Algorithm 12.1.1 | Metropolis–Hastings acceptance rule and transition matrix, including the rejection mass on the diagonal. The matrix is stochastic, satisfies detailed balance, and preserves the target weights. |
| Algorithm 12.2.1 | Bivariate systematic-scan Gibbs kernel. The two conditional updates and their composition are stochastic and preserve the target. |
| Algorithm 12.2.2 and Theorem 12.2.3 | Bivariate random-scan Gibbs kernel. It is reversible and invariant, and Metropolis–Hastings using this proposal leaves it unchanged. Every positive-probability proposal is accepted. |

The target weights are strictly positive. They need only be normalized to interpret them as a probability distribution. Off-diagonal Metropolis–Hastings moves have positive mass exactly when the proposal has positive mass in both directions.

The module establishes invariance. Convergence and mixing, continuous-state samplers, worked applications, simulations, and exercises remain outside its scope.

## Verification

Use Lean 4.34.0 and Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. In that Mathlib checkout run `lake env lean /path/to/BlitzsteinHwangChapter12.lean`.

All declarations were kernel-checked without proof placeholders or added axioms. The axiom audit found only Lean's standard foundations `propext`, `Classical.choice`, and `Quot.sound`.
