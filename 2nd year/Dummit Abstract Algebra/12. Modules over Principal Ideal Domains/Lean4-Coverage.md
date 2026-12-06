# Chapter 12 — Modules over Principal Ideal Domains

Selected formalizations from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Coverage |
| --- | --- |
| 12.1 | Noetherian criteria, rank bound for independent families, diagonal bases for submodule inclusions, torsion-free freeness, splitting off the free quotient, equal-rank cyclic quotients, elementary-divisor existence over a PID, and the primary direct sum |
| 12.2 | The polynomial module associated with an endomorphism, intertwining equivalences, minimal polynomial and annihilator, roots and eigenvalues, conjugacy invariance of the characteristic polynomial, products of characteristic polynomials, and Cayley–Hamilton |
| 12.3 | Squarefree minimal polynomials and semisimplicity, and existence of an eigenbasis over an algebraically closed field |

The diagonal-basis result does not impose the invariant-factor divisibility chain. The full invariant-factor classification, elementary-divisor uniqueness, existence and uniqueness of rational and Jordan canonical forms, the full split-field diagonalizability criterion, and exercises remain outside this module.

The module contains 28 theorems and lemmas and five definitions. Run `lake env lean /path/to/DummitFooteChapter12.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. The axiom audit of all 33 declarations reported only `propext`, `Classical.choice`, and `Quot.sound`.
