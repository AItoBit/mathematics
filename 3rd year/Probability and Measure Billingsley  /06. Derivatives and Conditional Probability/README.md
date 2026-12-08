# Chapter 6 — Derivatives and Conditional Probability

Selected results from Patrick Billingsley's *Probability and Measure*, Chapter 6
(printed pages 400–481), formalized in Lean 4 using Mathlib. The module is
`BillingsleyChapter06.lean` and its declarations are in `Billingsley.Chapter06`.

| Section | Formalized results |
| --- | --- |
| 31. Derivatives | Almost-everywhere differentiation of monotone functions and indefinite integrals, bounds for the integral of the derivative, Stieltjes derivatives and singularity, and the fundamental theorem for absolutely continuous functions. |
| 32. The Radon–Nikodym Theorem | Hahn and Lebesgue decompositions, Radon–Nikodym existence, and almost-everywhere uniqueness of the density. |
| 33. Conditional Probability | Conditional expectation characterized by set integrals, conditional probability bounds, and a real-valued conditional law given an observation. |
| 34. Properties of Conditional Expectation | Uniqueness on a generating π-system containing the whole space, linearity, monotonicity, the tower and pull-out properties, independence, Jensen's inequality, and the L² contraction. |
| 35. Martingales | Martingales from conditional expectations, convex transforms, bounded optional sampling, stopping, the maximal inequality for nonnegative submartingales, upcrossings, almost-sure and L¹ convergence, and Lévy's upward theorem. |

The file uses Mathlib's totalized conditional expectation. In the textbook's
probabilistic interpretation, conditional expectations are taken for integrable random
variables. The chapter's remaining material includes general absolute-continuity
characterizations, statistical sufficiency, reverse martingales, de Finetti's theorem,
martingale central limit theorems, and exercises.

## Verification

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project, run
`lake env lean /path/to/BillingsleyChapter06.lean`.
