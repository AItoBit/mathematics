# Chapter 12 — Regression Models

Selected results from George Casella and Roger L. Berger, *Statistical Inference*,
2nd edition. The module contains 18 public theorems in
`CasellaBerger.Chapter12`.

| Section | Lean coverage |
| --- | --- |
| 12.2 and 12.6.2 | Structural errors-in-variables predictor variance and predictor–response covariance, the population OLS quotient, strict attenuation-factor bounds, and fixed-line orthogonal projection in equal-scale total least squares. |
| 12.3 | Logistic probability bounds, inverse logit and odds multipliers, derivatives, the grouped log-likelihood kernel, and intercept and slope scores. The grouped kernel omits the parameter-independent binomial combinatorial term. |
| 12.4 | Weighted ratio form of through-origin LAD for nonzero predictors, a paired median minimization result, and a sufficient subgradient criterion permitting ties and zero residuals. |

The population slope is interpreted when observed predictor variance is
positive. The sample OLS probability limit is outside the module, as are
optimization across total least squares lines, EIV confidence sets, general
robust regression asymptotics, and exercises.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/CasellaChapter12.lean`. The theorem statements were
independently checked against the chapter. The dependency audit
(`#print axioms`) found only `propext`, `Classical.choice`, and `Quot.sound`.
