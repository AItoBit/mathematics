# Chapter 11 — Analysis of Variance and Regression

Selected results from George Casella and Roger L. Berger, *Statistical Inference*,
2nd edition. The module contains 22 public theorems in
`CasellaBerger.Chapter11`.

| Section | Lean coverage |
| --- | --- |
| 11.2 | Within- and between-group sum-of-squares decomposition for unequal group sizes, characterization of equal means by zero-sum contrasts, and a sharp upper bound on the squared contrast ratio with explicit attaining weights when the weighted spread is positive. |
| 11.3.1 | The profiled least-squares objective, exact excess RSS, and existence and uniqueness of the fitted slope and intercept for positive predictor sum of squares. |
| 11.3.2 | The slope's linear weights and unbiasedness constraints, minimum weight norm, slope unbiasedness and variance, and the minimum-variance comparison for linear unbiased slope weights under common variance and zero off-diagonal covariance. |
| 11.3 | Total, explained, and residual sums of squares, the centered formula for R², and its bounds for positive response sum of squares. |

The fitting and sums-of-squares identities are deterministic. The slope
moment results use a fixed design and their stated linear-mean or covariance
assumptions. The normal-theory sampling distributions, F and t tests,
simultaneous intervals and confidence bands, and exercises remain outside
the module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/CasellaChapter11.lean`. The theorem statements were
independently checked against the chapter. The dependency audit
(`#print axioms`) found only `propext`, `Classical.choice`, and `Quot.sound`.
