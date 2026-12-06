# Chapter 6 — Further Topics in Group Theory

Selected results from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Coverage |
| --- | --- |
| 6.1 | Centers and normal subgroups of finite p-groups, nilpotence and its finite-group characterizations, direct products of Sylow subgroups, the root-count criterion for cyclicity, Frattini's argument, the lower central series class criterion, and solvability under subgroups, quotients, and extensions |
| 6.2 | Proposition 12(1) for permutation subgroups on nontrivial finite domains |
| 6.3 | Reduced-word multiplication, free extension and its uniqueness, uniqueness of the generator-preserving free group isomorphism, Nielsen–Schreier, and the presentation quotient |

The main remaining items are the full ambient-normal subgroup statement in Theorem 1, the class bound for finite p-groups, the comparison with arbitrary solvable series in Theorem 9, the deep solvability criteria in Theorem 11, the remaining medium-order results including the order-168 classification, and the exercises.

The module contains 25 theorems and four definitions. Run `lake env lean /path/to/DummitFooteChapter06.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. The axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`.
