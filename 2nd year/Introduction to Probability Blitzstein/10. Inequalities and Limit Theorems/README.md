# Chapter 10 · Inequalities and Limit Theorems

Lean 4 formalization of selected results from *Introduction to Probability* by Joseph K. Blitzstein and Jessica Hwang.

| Source | Lean coverage |
| --- | --- |
| §10.1 | Cauchy–Schwarz, Jensen, Markov, Chebyshev, and the upper-tail Chernoff bound |
| §10.2 | Mean and variance of the sample mean, almost-sure strong law, and weak law with the strict tail event |
| §10.3 | Central limit theorem in standardized centered-sum form, with finite second moment and nonzero variance |
| §10.4 | Chi-square and Student-t laws as pushforwards of product measures, normalization, and Student-t symmetry |

The weak law follows from the strong law in this module. The CLT uses Mathlib's convergence-in-distribution predicate. The chi-square–Gamma identification, the Cauchy special case, the Student-t normal limit, worked examples, simulations, and exercises remain outside this formalization.

## Verification

Lean 4.34.0 and Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. In that Mathlib checkout, run `lake env lean /path/to/BlitzsteinHwangChapter10.lean`.

The module has no proof placeholders or added axioms. Lean's standard foundations are `propext`, `Classical.choice`, and `Quot.sound`.
