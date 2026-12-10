# Chapter 10 — Numerical Solutions of Nonlinear Systems of Equations

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 10.1 | The exact solution (-2,10) of the displayed intersection equations and the fixed point (1,1) with box invariance in Exercise 10.1.5. |
| 10.2 | The exact-inverse Newton step solves an affine system in one iteration. |
| 10.3 | Rank-one actions and the right-inverse action for an identity plus rank-one update. The Broyden update satisfies the secant equation under the nonzero-denominator hypothesis. |
| 10.4 | The displayed quadratic line-search formula is globally minimizing under positive curvature. |
| 10.5 | The linear homotopy endpoint equation and the equivalence of the unit Euler continuation step and the Newton step. |

The proofs use exact arithmetic. General convergence, numerical iteration tables, and the remaining exercises are outside the module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All twelve theorems compile without proof placeholders or custom axioms.
