# Chapter 4 — Expectation

Lean 4 formalization of selected results from Joseph K. Blitzstein and Jessica Hwang's *Introduction to Probability*. The module contains 25 theorems in `BlitzsteinHwang.Chapter04`.

| Section | Coverage |
| --- | --- |
| 4.1–4.2 | Discrete expectation, linearity for integrable variables, and Bernoulli and binomial means. |
| 4.3 | Geometric failure counts, their mean, and the shifted first-success mass formula. |
| 4.4–4.5 | Indicator identities, expectation of indicators and finite counts, the integer survival sum in extended expectation, and LOTUS for countable targets. The module also includes the survival integral for nonnegative integrable real variables. |
| 4.6 | Variance as a centered second moment, the second-moment shortcut, and additivity for independent square-integrable variables. |
| 4.7–4.8 | Poisson masses and mean, the law of a sum of independent Poisson variables, and the pointwise binomial-to-Poisson limit. |

Coverage is partial. Remaining results include negative-binomial laws and moments, specific variance formulas, conditional Poisson splitting, the Shannon coding application, and additional examples, simulations, and exercises.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib project with the module in its root, run:

```sh
lake env lean BlitzsteinHwangChapter04.lean
```

Lean checked all 25 theorems without warnings. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. An independent review checked the principal statements against the chapter.
