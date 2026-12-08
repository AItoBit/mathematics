# Chapter 7 — Stochastic Processes

Selected results from Patrick Billingsley's *Probability and Measure*, Chapter 7
(printed pages 482–535), formalized in Lean 4 using Mathlib. The module
`BillingsleyChapter07.lean` uses the namespace `Billingsley.Chapter07`.

| Section | Formalized results |
| --- | --- |
| 36. Kolmogorov's Existence Theorem | Existence and uniqueness of the measure on real path space, consistency of finite-dimensional laws, determination of the path law (also across distinct sample spaces), invariance under modifications, the two countable-coordinate results of Theorem 36.3, nonmeasurability of continuous paths in the real-indexed cylinder σ-algebra, and the ergodic factor principle. |
| 37. Brownian Motion | Existence of the Gaussian coordinate process, normal marginals and increments, independent increments, covariance, symmetry, scaling, deterministic-time restart, pre-Brownian time inversion, and joint measurability for continuous paths with measurable coordinates. |
| 38. Nondenumerable Probabilities | Indistinguishability of continuous versions agreeing almost surely at every time in a countable dense set, and the measurable-envelope argument for transferring path properties in Theorem 38.2. |

The Gaussian construction establishes **pre-Brownian** existence. The continuous
modification required for Theorem 37.1, nowhere differentiability, the Brownian zero set,
the strong Markov theorem, Skorokhod embedding, the invariance principle, the general
separable-modification theorem, and the exercises remain outside the module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project, run
`lake env lean /path/to/BillingsleyChapter07.lean`.
