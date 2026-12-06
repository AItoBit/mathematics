# Chapter 18 — Representation Theory and Character Theory

Lean 4 formalization of selected results from David S. Dummit and Richard M. Foote's *Abstract Algebra*, third edition. The module contains 23 theorems in `DummitFoote.Chapter18` and builds on Mathlib.

| Section | Coverage |
| --- | --- |
| 18.1 Representation theory | Maschke's theorem in group-algebra module form, invariant complements, complete reducibility, semisimplicity of the group algebra, and splitting of equivariant injections. |
| 18.2 Wedderburn's theorem and consequences | Existence of the Artin–Wedderburn decomposition, the finite-dimensional simple-algebra matrix theorem over algebraically closed fields, matrix blocks for the group algebra, the square sum of their sizes, and degree one for irreducibles of abelian groups. |
| 18.3 Character theory and orthogonality | Character values at the identity, conjugacy invariance, invariance under isomorphism, tensor products and duals, integrality, Schur's Hom-space dimension, the character pairing and invariants formulas, row orthogonality, and the norm-one and character-equality criteria for irreducibles. The pairing uses the inverse group element. |

Coverage is partial. The module does not establish the labeling of matrix blocks by all irreducible representations, the count of irreducibles by conjugacy classes, central idempotent formulas, spanning of class functions by irreducible characters, column orthogonality, or the exercises.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib project with the module in its root, run:

```sh
lake env lean DummitFooteChapter18.lean
```

Lean checked all 23 theorems without warnings. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. An independent review compared the principal statements with the source chapter.
