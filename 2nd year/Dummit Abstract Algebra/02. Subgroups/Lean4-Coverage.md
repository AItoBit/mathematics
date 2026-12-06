# Chapter 2 — Subgroups

Selected formalizations from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Coverage |
| --- | --- |
| 2.1 | Proposition 1, including the finite-set criterion in an arbitrary group |
| 2.2 | Membership in centralizers, normalizers, stabilizers, and action kernels |
| 2.3 | Propositions 2–3 and 5–6, generator-preserving cyclic isomorphisms (Theorem 4), and cyclic subgroup results (Theorem 7) |
| 2.4 | Intersections (Proposition 8) and the finite-word characterization of generated subgroups (Proposition 9) |
| 2.5 | Meet and join in the subgroup lattice |

Theorem 7 coverage includes representation by powers, distinct subgroups from distinct nonnegative exponents in the infinite case, and existence and uniqueness at each divisor order in the finite case. The least-positive-exponent formulation, the chapter exercises, and the individual subgroup lattice diagrams remain outside the module.

The module contains 32 theorems and three definitions. Run `lake env lean /path/to/DummitFooteChapter02.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. The axiom audit of all declarations reported only Lean's standard foundations `propext`, `Classical.choice`, and `Quot.sound`.
