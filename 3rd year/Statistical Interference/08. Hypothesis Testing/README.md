# Chapter 8 — Hypothesis Testing

Selected results from George Casella and Roger L. Berger, *Statistical Inference*,
2nd edition. The Lean module contains 16 public theorems in
`CasellaBerger.Chapter08`.

| Section | Lean coverage |
| --- | --- |
| 8.2.1 | Likelihood-ratio statistics, monotonicity in the null set, and invariance under a sufficient-statistic factorization with a positive multiplier. |
| 8.3.1 | Rejection power for deterministic and randomized tests, uniform level bounds, and exact size when the level is attained at a null parameter. |
| 8.3.2 | The finite Neyman–Pearson lemma with necessity away from likelihood ties, and finite Karlin–Rubin for upper tails with positive masses and nondecreasing sample likelihood ratios in the statistic. |
| 8.3.3 | Level control for intersection–union tests and comparison of union–intersection LRTs with the common LRT at strict cutoffs. |
| 8.3.4 | Composite p-values from the supremum of inclusive upper-tail probabilities, with validity for finite samples including ties. |

For finite probability models the masses are nonnegative and normalized.
The algebraic Neyman–Pearson inequalities also apply to unnormalized weights,
and the UMP statement explicitly constrains the proposed test to take values in
`[0,1]`. Karlin–Rubin assumes positive masses so ordinary real division defines
all sample likelihood ratios. For a composite p-value, its range theorem
assumes the null is nonempty.

Continuous tests, Bayesian and equivariant testing procedures, the asymptotic
exact-size criterion for intersection–union tests, and exercises remain
outside this module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project, run
`lake env lean /path/to/CasellaChapter08.lean`. The `#print axioms` audit of
all 16 public theorems returned only `propext`, `Classical.choice`, and
`Quot.sound`.
