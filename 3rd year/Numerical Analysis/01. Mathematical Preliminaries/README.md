# Chapter 1 — Mathematical Preliminaries

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Exercise set | Lean coverage |
| --- | --- |
| 1.1 | The negative-to-positive intermediate-value argument in Problem 1 and the unique real root of the parameterized cubic in Problem 5. |
| 1.2 | All four strict relative-error intervals in Problem 3 and the exact algebra of the cubic Taylor substitution in Problem 12(c). |
| 1.3 | Exact reverse summation, corresponding to Problem 1, and correctness of nested polynomial evaluation by Horner's method, corresponding to Problem 9. |

The Taylor, summation, and Horner results use exact arithmetic. Finite-digit rounding, convergence-rate exercises, and the remaining problems are outside the scope of this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The ten theorems compile without proof placeholders or custom axioms.
