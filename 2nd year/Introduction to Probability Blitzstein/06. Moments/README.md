# Chapter 6 — Moments

Lean 4 formalization of selected results from Joseph K. Blitzstein and Jessica Hwang's *Introduction to Probability*. The module contains 29 declarations in `BlitzsteinHwang.Chapter06`.

| Section | Coverage |
| --- | --- |
| 6.1–6.2 | Squared-loss decomposition and unique minimization at the mean, raw, central and standardized moments, and the variance identity. Standardized moments are interpreted with positive variance and the requisite integrability. |
| 6.3 | Mean and variance of the sample mean, using equal means for the first result and equal variances with pairwise independence for the second. |
| 6.4 | Affine MGF transformation, analyticity and derivatives, products for independent sums, and uniqueness of the law from MGF agreement near zero when exponential moments exist in a neighborhood of zero. |
| 6.5–6.6 | Unit-rate exponential moments, Bernoulli, Gaussian and Poisson MGFs, and the law of the sum of independent Gaussians. |
| 6.7 | PGF values at zero and one, the series representation for integrable powers, the product rule for independent sums, and the Bernoulli PGF. |

Coverage is partial. Remaining topics include median absolute-loss minimization, skewness and kurtosis results beyond the moment definitions, unbiased sample variance, recovery of the PMF from PGF derivatives, further distribution examples, simulations, and exercises. Real integrals use Mathlib's Bochner convention. Interpret the generating functions as ordinary expectations on domains with the required integrability.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib project with the module in its root, run:

```sh
lake env lean BlitzsteinHwangChapter06.lean
```

Lean checked all 29 declarations without warnings. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. An independent review checked the principal statements against the chapter.
