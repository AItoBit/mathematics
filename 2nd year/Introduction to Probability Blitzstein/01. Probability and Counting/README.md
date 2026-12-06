# Chapter 1 — Probability and Counting

Lean 4 formalization of selected results from Chapter 1 of *Introduction to Probability* by Joseph K. Blitzstein and Jessica Hwang. The module contains 28 declarations in `BlitzsteinHwang.Chapter01`, built on Mathlib.

| Section | Coverage |
| --- | --- |
| 1.2–1.3 | Events as sets and the equiprobable finite counting formula. |
| 1.4 | The multiplication rule, ordered samples with and without replacement, permutations, binomial coefficients, stars and bars, and the birthday problem under the uniform assignment model. |
| 1.5 | Complement symmetry, the team captain identity, Vandermonde's identity, and the partnership factorial identity. |
| 1.6 | Normalization, countable additivity, complement, monotonicity, the two-event union rule, finite inclusion–exclusion for measurable events, and the matching problem's derangement count. |

Coverage is partial. Poker, the full matching-probability calculation, the other worked examples, R simulations, and exercises remain outside the module.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib project with the module in its root, run:

```sh
lake env lean BlitzsteinHwangChapter01.lean
```

Lean checked all 28 declarations without warnings. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. An independent review checked the principal statements against the supplied chapter.
