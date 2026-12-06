# Chapter 4 — Group Actions

Selected results from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Formalized results |
| --- | --- |
| 4.1 | Actions as permutation representations, the orbit relation, and orbit–stabilizer |
| 4.2 | The coset action, normal core as its kernel and as an intersection of conjugates, Cayley's theorem, and normality at smallest prime index |
| 4.3 | Conjugacy class cardinality via centralizer index, the class equation, nontrivial centers of finite p-groups, prime-square commutativity, conjugation of cycle factors, and the cycle-type criterion |
| 4.4 | Conjugation on a normal subgroup, conjugate subgroup isomorphisms, the normalizer quotient embedding, and automorphisms of cyclic groups |
| 4.5 | All three parts of Sylow's theorem, including divisibility by the cofactor, Lemma 19, and the equivalence of uniqueness, normality, and characteristicity |
| 4.6 | Simplicity of alternating groups of degree at least five, including the A5 claims in Theorem 12 and Corollary 22 |

Remaining material includes the subset version of Proposition 6, the group classification in Corollary 9, partition counting in Proposition 11, the examples in Proposition 17, the generated-subgroup criterion in Corollary 20, the order-60 results in Propositions 21 and 23, and the exercises.

The module contains 31 theorems and eight definitions or abbreviations. Run `lake env lean /path/to/DummitFooteChapter04.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. The axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`.
