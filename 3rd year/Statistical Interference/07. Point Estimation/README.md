# Chapter 7 — Point Estimation

Selected results from George Casella and Roger L. Berger, *Statistical Inference*,
2nd edition. The eight public theorems are in `CasellaBerger.Chapter07`.

| Section | Lean coverage |
| --- | --- |
| 7.2.2 | MLE invariance for an arbitrary parameter transformation. The induced likelihood is a supremum over the fiber of an attained target value. |
| 7.2.3 | The posterior mean is the unique action minimizing posterior squared loss for a normalized finite posterior. |
| 7.2.4 | A single EM step is monotone in observed likelihood for strictly positive masses on a finite latent space. |
| 7.3.1 | Mean squared error equals variance plus squared bias for a normalized finite mass function. |
| 7.3.2 | Finite Cramér–Rao inequality with positive information, obtained from a centered score bound for a differentiable normalized mass family. |
| 7.3.3 | Rao–Blackwell mean preservation and squared-error decomposition using one parameter-independent conditional law. Finite Lehmann–Scheffé optimality among estimators with the same mean function. |

For Rao–Blackwell and Lehmann–Scheffé, the statistic codomain can be taken
to be its attained values, and the common conditional weights are normalized
on each fiber. The Cramér–Rao theorem uses a real parameter and common finite
support. The method-of-moments examples, continuous models, EM equality and
convergence, uniqueness of best unbiased estimators, and exercises remain
outside this module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/CasellaChapter07.lean`. An independent audit compared
the statements to the chapter. The `#print axioms` audit of the public
theorems found only `propext`, `Classical.choice`, and `Quot.sound`.
