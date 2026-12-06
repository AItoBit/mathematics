# Chapter 7 — Joint Distributions

Lean 4 formalization of selected results from Joseph K. Blitzstein and Jessica Hwang's *Introduction to Probability*. The module contains 35 declarations in `BlitzsteinHwang.Chapter07`.

| Section | Coverage |
| --- | --- |
| 7.1 | Joint laws and CDFs, discrete and continuous marginal formulas, the conditional event-mass ratio, density slice normalization and the Bayes cross-product identity, independence as a product law, and Poisson splitting point-mass identities. |
| 7.2 | Joint LOTUS for arbitrary pushforwards, a countable joint law, and a measurable joint density. Ordinary expectations require integrability. |
| 7.3 | Covariance symmetry, its product-moment formula, independence implying zero covariance, covariance and variance of sums, and the correlation bound for positive variances. |
| 7.4 | Multinomial coefficient weights and a normalized PMF on the finite set of count vectors. |
| 7.5 | Multivariate Gaussian means, covariances, marginals and subvectors, independent Gaussian concatenation, and independence from zero cross-covariances for jointly Gaussian scalars or blocks. |

Coverage is partial. Remaining results include mixed laws, continuous total probability and the conditional-density kernel construction, the random-variable versions of Poisson splitting, identification of the multinomial PMF with independent trial counts and its marginal, lumping, conditioning and covariance results, joint MGFs, and the other examples, simulations and exercises. The conditional event-mass ratio uses Mathlib's zero-extension convention. Ordinary conditioning requires positive probability.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib project with the module in its root, run:

```sh
lake env lean BlitzsteinHwangChapter07.lean
```

Lean checked all 35 declarations without warnings. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. An independent review checked the principal statements against the chapter.
