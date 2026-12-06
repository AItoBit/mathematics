# Chapter 7 — Introduction to Rings

Selected results from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Coverage |
| --- | --- |
| 7.1 | Ring identities, regular cancellation, and the finite integral-domain field criterion |
| 7.2 | Polynomial degree, units, and the domain property |
| 7.3 | Kernels and images, the quotient multiplication criterion, the first and third isomorphism theorems, the image form of the second, and both subring and ideal correspondences |
| 7.4 | Ideals containing units, field and prime criteria, maximal ideal existence, and injectivity of nonzero field homomorphisms |
| 7.5 | Localization at regular submonoids, representatives, extension and injectivity, and the fraction-field image criterion |
| 7.6 | The finite ideal CRT and prime-power residue ring and unit-group decompositions |

The main remaining items are the general nonunital forms of the ring isomorphism theorems, the explicit `(A + I)/I` formulation of the second isomorphism theorem, the localization formulation for denominator sets that omit one, selected examples, and the exercises.

The module contains 33 theorems and ten definitions. Run `lake env lean /path/to/DummitFooteChapter07.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. Auditing all 43 declarations reported only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
