# Chapter 8 — Transformations

Lean 4 formalization of selected results from Joseph K. Blitzstein and Jessica Hwang's *Introduction to Probability*. The module contains 21 theorems in `BlitzsteinHwang.Chapter08`.

| Section | Coverage |
| --- | --- |
| 8.1 | Integrated density change of variables in one dimension and in finite dimension, using the derivative or absolute Jacobian determinant of the inverse map. |
| 8.2 | Convolution of independent real laws, the convolution density for measurable densities, and discrete convolution of integer-valued PMFs. |
| 8.3 | Beta density, normalization, and the likelihood-weighted density identity for the beta–binomial update. |
| 8.4–8.5 | Gamma density normalization, CDF, mean, factorial recurrence, the shape-one exponential law, the beta normalizing constant, and the pointwise Beta–Gamma sum/ratio density factorization. |
| 8.6 | Binomial upper tails, the order-statistic CDF given the binomial threshold-count law and event identity, and maximum and minimum formulas for two independent variables. |

Coverage is partial. Remaining topics include general change-of-variables constructions on restricted supports, Gamma sums, the full probabilistic Beta–Gamma independence and posterior results, deriving the binomial threshold count from an iid sample, the order-statistic PDF, further examples, simulations and exercises.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib project with the module in its root, run:

```sh
lake env lean BlitzsteinHwangChapter08.lean
```

Lean checked all 21 theorems without warnings. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. An independent review checked the principal statements against the chapter.
