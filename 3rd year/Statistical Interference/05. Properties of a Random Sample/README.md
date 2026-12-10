# Chapter 5 — Properties of a Random Sample

Selected results from George Casella and Roger L. Berger, *Statistical Inference*,
2nd edition. The module contains 16 theorems in `CasellaBerger.Chapter05`.

| Section | Lean coverage |
| --- | --- |
| 5.1 | Product joint law for a finite IID sample. |
| 5.2 | Squared-deviation decomposition and minimization, expectation and variance of the sample mean, unbiasedness of the sample variance, and the IID sum MGF. |
| 5.3 | Normal sample mean law with variance scaled by the sample size. |
| 5.4 | Maximum CDF event and minimum survival event. |
| 5.5 | Strong and weak laws of large numbers, centered central limit theorem, convergence in probability implying convergence in distribution, and the additive case of Slutsky's theorem. |
| 5.6 | Transferring an independent sample through a measurable simulator whose pushforward law is known. |

Samples of size `n` use indices `0` through `n-1`. The sample-mean variance
identity at `n = 0` uses Lean's division-by-zero convention. The minimum and
maximum interpretations apply for nonempty samples. The central limit theorem
uses a centered sum scaled by the inverse square root of the sample size, with
a Gaussian limit of variance equal to the population variance. The LLNs
require integrability, which includes the textbook's finite-variance setting.

The general order-statistic laws, normal mean–variance independence, chi-square,
Student's t and F sampling laws, delta methods, concrete simulation algorithms,
and exercises remain outside this module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/CasellaChapter05.lean`. An independent audit checked
the theorem statements against the chapter. The dependency audit
(`#print axioms`) for all 16 theorems returned only `propext`,
`Classical.choice`, and `Quot.sound`.
