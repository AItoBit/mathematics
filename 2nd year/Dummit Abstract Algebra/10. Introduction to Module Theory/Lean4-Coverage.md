# Chapter 10 — Introduction to Module Theory

Selected results from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Coverage |
| --- | --- |
| 10.1 | Submodule criterion |
| 10.2 | Quotient operations and kernels, and all four module isomorphism theorems |
| 10.3 | Internal direct sums and unique extension from the generators of a free module |
| 10.4 | Tensor universal property over a commutative base, tensor maps, associativity, symmetry, binary sums, scalar extension and tensor bases, and tensor algebra multiplication |
| 10.5 | Split short exact sequences from a section, both Hom left-exactness statements, projective lifting, injective extension, Baer's criterion, embeddings into injective modules, right exactness of tensoring over a commutative ring, the flatness criterion, and projective tensor products |

The general bimodule tensor theory over noncommutative rings, the full change-of-rings universal property, the short five lemma, some equivalent formulations of projectivity and injectivity, and the exercises remain outside the module.

The module contains 25 theorems and 12 definitions. Run `lake env lean /path/to/DummitFooteChapter10.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. The axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`.
