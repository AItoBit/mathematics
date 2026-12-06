# Chapter 11 — Vector Spaces

Selected formalizations from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Coverage |
| --- | --- |
| 11.1 | Basis existence and extension, cardinal bounds, finite coordinates, quotient dimension, finite rank–nullity, and the equal-dimension injectivity criterion |
| 11.2 | Matrix coordinates and composition, Hom dimension, tensor bases and scalar extension, and the Kronecker formula |
| 11.3 | Dual basis, natural bidual map, dual-map transpose, and row and column ranks |
| 11.4 | Alternating determinant, normalized uniqueness and permutation formula, singularity, multiplicativity, Cramer's rule, cofactor expansion, and adjugate inverse |
| 11.5 | Universal properties of tensor, symmetric, and exterior algebras, word and exterior-algebra bases, symmetric algebra as polynomials, and the exterior-power universal property and dimension |

Remaining items include the ordered replacement theorem, the detailed graded constructions and symmetrization and alternation results, the determinant action on top exterior powers, and the exercises.

The module contains 37 theorems and 16 definitions. Run `lake env lean /path/to/DummitFooteChapter11.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. The axiom audit of all 53 declarations reported only `propext`, `Classical.choice`, and `Quot.sound`.
