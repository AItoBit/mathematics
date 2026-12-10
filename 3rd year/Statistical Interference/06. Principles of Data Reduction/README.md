# Chapter 6 — Principles of Data Reduction

Selected results from George Casella and Roger L. Berger, *Statistical Inference*,
2nd edition. The module contains 12 theorems in `CasellaBerger.Chapter06`.

| Section | Lean coverage |
| --- | --- |
| 6.2.1 | Fiber marginals, the characterization by conditional mass, the finite factorization theorem, and sufficiency of the feature sum for a one-feature exponential family with finite sample space. |
| 6.2.2 | The likelihood-ratio criterion for minimal sufficiency on strictly positive support, with competing statistics of arbitrary decidable codomain. |
| 6.2.3–6.2.4 | Ancillarity and completeness on attained statistic values, and finite Basu independence as a joint-mass factorization. |
| 6.3 | Maximizer invariance under proportional likelihoods and the sufficiency-and-conditionality implication in Birnbaum's equal-weight mixture argument. |
| 6.4 | Transport of the maximizer set under prescribed sample and parameter bijections with positive likelihood scaling. |

The factorization, minimal-sufficiency, and Basu results use finite sample
spaces and strictly positive masses. Basu's conclusion uses completeness and
sufficiency, as in the textbook's discrete proof. The Birnbaum argument
uses two tagged finite experiments, with half of each experiment's mass
assigned to its tagged observations. It assumes the evidence equalities
expressing conditionality and sufficiency in the mixture.

Continuous and varying-support models, completeness of general exponential
families, the converse of Birnbaum's implication, identification of induced
parameter actions, and exercises remain outside this module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/CasellaChapter06.lean`. An independent audit checked
the statements against the chapter. The dependency audit
(`#print axioms`) found only the standard foundations `propext`,
`Classical.choice`, and `Quot.sound`.
