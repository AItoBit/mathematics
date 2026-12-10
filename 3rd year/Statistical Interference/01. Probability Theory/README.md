# Chapter 1 — Probability Theory

Selected results from George Casella and Roger L. Berger, *Statistical
Inference*, 2nd edition. The declarations are in `CasellaBerger.Chapter01`.

| Sections | Lean coverage |
| --- | --- |
| 1.1–1.2 | De Morgan's law, the product rule for counting, probability bounds, complements, two-event inclusion–exclusion, and Boole's inequality. |
| 1.3 | Conditional probability, the multiplication rule, total probability and Bayes' rule for countable measurable partitions, and the product criterion for independence. |
| 1.4–1.5 | Event probabilities under a pushforward, the CDF characterization, equality of laws from equality of CDFs, and interval probabilities. |
| 1.6 | Atomic summation on an injectively enumerated set and the event-probability formula for a law with a supplied density. |

The conditional identities use Mathlib's totalized convention at zero-mass
conditioning events. The density identity assumes a supplied density.
The discrete probability construction theorem, independence under complements,
and the exercises remain outside this module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/CasellaChapter01.lean`.
