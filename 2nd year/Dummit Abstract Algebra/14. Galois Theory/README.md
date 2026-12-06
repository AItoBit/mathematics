# Chapter 14 — Galois Theory

Companion formalization for Chapter 14 of David S. Dummit and Richard M. Foote's *Abstract Algebra*, third edition. The Lean module exposes 40 declarations in `DummitFoote.Chapter14` and uses Mathlib's field-theory infrastructure.

| Section | Formalized material |
| --- | --- |
| 14.1 | Fixed fields and fixing subgroups, independence of characters and embeddings, Artin's fixed-field degree formula, and the bound on the number of automorphisms |
| 14.2 | Characterizations of finite Galois extensions, the fundamental order-reversing correspondence, degree and subgroup index formulas, normal subgroups, and quotient Galois groups |
| 14.3 | Classification by field order, roots of the finite-field defining polynomial, Frobenius and its order, and Galoisness of finite extensions of finite fields |
| 14.4 | The primitive element theorem and its finite-intermediate-field criterion, plus injectivity of restriction for composita |
| 14.5 | Cyclotomic Galois groups over the rationals |
| 14.6 | Faithful action on roots, transitivity for irreducible polynomials, and the factorial bound for separable splitting fields |
| 14.7 | Splitting over the complex numbers, the cyclic radical-generator criterion with primitive roots of unity, and solvability of Galois groups for binomials and radical elements |
| 14.8 | The general permutation-action results used for Galois group computations appear under §14.6 |
| 14.9 | Existence of a transcendence basis and factorization of the finite extension degree into separable and inseparable degrees |

Coverage is partial. Open items include applications to geometric constructions, a full compositum fiber-product description, the finite subfield lattice, symmetric rational invariants and discriminant criteria, the converse implication from solvable Galois groups to solvability by radicals under the appropriate hypotheses, modular cycle-type and density results, and most exercises.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From the configured Mathlib project, with the module copied into its root, run:

```sh
lake env lean DummitFooteChapter14.lean
```

Lean checked the module. The axiom audit for all 40 declarations found only `propext`, `Classical.choice`, and `Quot.sound`.
