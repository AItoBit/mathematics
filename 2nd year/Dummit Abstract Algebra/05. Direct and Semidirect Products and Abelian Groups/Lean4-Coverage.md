# Chapter 5 — Direct and Semidirect Products and Abelian Groups

Selected formalizations from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Coverage |
| --- | --- |
| 5.1 | Cardinality of a finite family of finite groups, the first projection and its kernel, and the corresponding quotient |
| 5.2 | Existence of a free-plus-elementary-divisor decomposition, finite cyclic factors, primary decomposition via Sylow subgroups, and the two-factor Chinese remainder theorem |
| 5.3 | The table of small groups is outside the module |
| 5.4 | The book's inverse-first commutator, normality and quotient commutativity criteria, abelianization, the factorization count through the intersection, and internal direct product recognition |
| 5.5 | Semidirect multiplication, cardinality, factor embeddings, normality, disjointness and conjugation, the trivial-action criterion, and internal semidirect product recognition |

The main remaining classification results are the invariant-factor divisibility and uniqueness in Theorem 3, the full uniqueness and ordered prime-power classification in Theorem 5, and squarefree cyclicity in Corollary 4. The module also leaves out the general coordinate deletion formulas, the iterated CRT, and the exercises.

The module contains 27 theorems and nine definitions. Run `lake env lean /path/to/DummitFooteChapter05.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. Auditing all 36 declarations reported only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
