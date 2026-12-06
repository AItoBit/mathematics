# Chapter 1 — Introduction to Groups

Selected formalizations from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Formalized results |
| --- | --- |
| 1.1 | Both numbered propositions, including generalized associativity and unique solutions to multiplication equations, plus the element order criterion |
| 1.2 | Dihedral normal forms, rotation powers and order, reflection relations, and cardinality |
| 1.3 | Permutation composition, inverses, and cardinality of the symmetric group |
| 1.4 | Invertibility of a square matrix over a field and the determinant product law |
| 1.5 | Quaternion group cardinality, generator squares and noncommutativity, and the cyclic products of the three units |
| 1.6 | Preservation of inverses and integer powers by homomorphisms, and of element order by isomorphisms |
| 1.7 | The permutation representation of a group action, orbits, and stabilizers |

The chapter exercises, geometric construction of the dihedral group, and general cycle-decomposition algorithm are outside this module's coverage.

Checked with Lean 4.34.0 and Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. Run `lake env lean /path/to/DummitFooteChapter01.lean` from that Mathlib checkout. Auditing all 32 theorems with `#print axioms` reported only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
