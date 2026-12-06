# Chapter 13 — Field Theory

Selected formalizations from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Coverage |
| --- | --- |
| 13.1 | Field characteristic, injectivity of unital field maps, adjoining a root, and the power basis |
| 13.2 | Root embeddings, minimal polynomials, simple extension degrees, finite algebraic generation, the tower law, and compositum degree bounds and coprime equality |
| 13.3 | Straightedge-and-compass constructions remain outside the module |
| 13.4 | Splitting field existence, finiteness and uniqueness over a fixed base, algebraic closures, and algebraic closedness of the complex numbers |
| 13.5 | Repeated roots, derivative criteria, Frobenius, perfect fields, and existence of the inseparable decomposition |
| 13.6 | Cyclotomic monicity, degree, irreducibility over the rationals, and extension degree |

Other remaining items include the factorial splitting-field degree bound, the transport theorem across an arbitrary base-field isomorphism, uniqueness of the inseparable decomposition, and the exercises.

The module contains 38 theorems and four definitions. Run `lake env lean /path/to/DummitFooteChapter13.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. The axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`.
