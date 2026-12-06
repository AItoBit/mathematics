# Chapter 19 — Examples and Applications of Character Theory

Lean 4 formalization of selected results from David S. Dummit and Richard M. Foote's *Abstract Algebra*, third edition. The module contains 22 declarations in `DummitFoote.Chapter19` and builds on Mathlib.

| Section | Coverage |
| --- | --- |
| 19.1 Characters of groups of small order | Order-eight dihedral and quaternion examples, a conjugacy-class count for odd dihedral groups, and the degree-one character associated to a scalar homomorphism. |
| 19.2 Theorems of Burnside and Hall | Integrality of character values, closure of algebraic integers under addition and multiplication, solvability of prime-power groups and extensions with prime-power factors, and existence of a complement to a normal Sylow subgroup. |
| 19.3 Induced characters | Frobenius reciprocity on equivariant Hom spaces, transitivity of induction, induction–coinduction for finite-index subgroups, and additivity, vanishing off conjugates, and the identity value of the full-group averaging expression. |

Coverage is partial. Open items include complete character tables, central-character integrality, divisibility of irreducible degrees, Burnside's full two-prime theorem, Hall's characterization, the coset-block and dimension formulas, the identification of the averaging expression with the character of the induced representation, the Frobenius-group applications, and exercises.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib project with the module in its root, run:

```sh
lake env lean DummitFooteChapter19.lean
```

Lean checked all 22 declarations without warnings. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. An independent source review checked the principal statements and their coverage.
