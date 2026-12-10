# Chapter 2 — Transformations and Expectations

Selected results from George Casella and Roger L. Berger, *Statistical
Inference*, 2nd edition. The declarations are in `CasellaBerger.Chapter02`.

| Section | Lean coverage |
| --- | --- |
| 2.1 | Pushforward event probabilities, the increasing CDF transformation, the inverse-Jacobian density identity for a measurable equivalence, and interior probabilities for the probability integral transform with a continuous strictly increasing CDF. |
| 2.2–2.3 | Expectation under a pushforward, linearity, variance identities, the mean squared-loss formula, affine MGF transformations, and extraction of moments by derivatives at zero, and uniqueness of a law from its MGF near zero. |
| 2.4 | Dominated continuity and differentiation under the integral sign for a fixed measure. |
| 2.6 | Lévy's weak convergence theorem with convergence at every real frequency. |

Mathlib's Bochner integral and MGF are totalized outside their integrability
domains. General nonmonotone density transformations, the probability integral
transform for CDFs with flat intervals, MGF convergence, the
moving-endpoint Leibniz formula, and exercises are outside this module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/CasellaChapter02.lean`.
