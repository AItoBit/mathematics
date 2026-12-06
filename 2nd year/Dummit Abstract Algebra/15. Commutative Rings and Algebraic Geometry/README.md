# Chapter 15 — Commutative Rings and Algebraic Geometry

Lean 4 formalization of selected results from David S. Dummit and Richard M. Foote's *Abstract Algebra*, third edition. The module contains 44 declarations in the namespace `DummitFoote.Chapter15` and builds on Mathlib.

| Section | Results |
| --- | --- |
| 15.1 Noetherian rings and affine algebraic sets | Ascending chain and finite generation criteria, Noetherian quotients, Hilbert's basis theorem, polynomial zero loci, and coordinate rings |
| 15.2 Radicals and affine varieties | Radical membership and radical powers, prime and primary ideals, existence of minimal primary decompositions, and uniqueness of their associated primes |
| 15.3 Integral extensions and Hilbert's Nullstellensatz | Closure of integral elements under addition and multiplication, transitivity, going up, maximal contraction, Noether normalization including the bound for a polynomial quotient, both forms of the Nullstellensatz, and the correspondence between radical ideals over the base field and their algebraic sets over an algebraically closed extension |
| 15.4 Localization | The universal property, correspondence of primes disjoint from the denominators, and the local ring and maximal ideal at a prime |
| 15.5 The prime spectrum of a ring | Closed points, vanishing ideals, basic opens, spectrum maps, global sections, principal-open localization, stalks, and the ring-map description of morphisms between affine spectra |

Coverage is partial. It includes selected structural theorems. The main outstanding topics include affine algebraic-set morphisms and their coordinate-ring description, Gröbner basis and effective ideal-membership results, irreducible components of affine algebraic sets, uniqueness of the primary component at an isolated prime, several localization and local-global results, and exercises.

## Verification

Use Lean 4.34.0 and Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From the configured Mathlib project with the module copied into its root, run:

```sh
lake env lean DummitFooteChapter15.lean
```

Lean checked all 44 declarations. The `#print axioms` audit found only `propext`, `Classical.choice`, and `Quot.sound`. An independent source review checked the principal statements and the chapter coverage.
