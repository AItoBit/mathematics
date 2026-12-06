# Chapter 3 — Random Variables and Their Distributions

Lean 4 formalization of selected results from Joseph K. Blitzstein and Jessica Hwang's *Introduction to Probability*. The module contains 33 declarations in `BlitzsteinHwang.Chapter03`.

| Section | Coverage |
| --- | --- |
| 3.1–3.2 | Laws as pushforward measures, probabilities of measurable events, and validity, construction, and singleton interpretation of PMFs. |
| 3.3 | Bernoulli and binomial point masses, the Bernoulli law of an indicator, and binomial success–failure symmetry at the level of point masses. |
| 3.4 | A normalized hypergeometric PMF built from the chapter's weights, with sample size at most the population size and the count index bounded by the sample size. |
| 3.5–3.6 | Finite uniform point masses and CDF bounds, monotonicity, right continuity, limits, interval probabilities, and determination of the law. |
| 3.7–3.8 | Laws under composition, PMFs of functions by summing over fibers, independence via measurable events, and the conditional point-mass ratio. |

Coverage is partial. Remaining results include the identification of the hypergeometric PMF with the urn-sampling law, its tagged-ball symmetry, sums of independent binomials, the conditional binomial-to-hypergeometric result, the hypergeometric limit, and the other examples, simulations, and exercises.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib project with the module in its root, run:

```sh
lake env lean BlitzsteinHwangChapter03.lean
```

Lean checked all 33 declarations without warnings. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. An independent review checked the principal statements against the chapter.
