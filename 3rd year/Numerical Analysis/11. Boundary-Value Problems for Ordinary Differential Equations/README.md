# Chapter 11 — Boundary-Value Problems for Ordinary Differential Equations

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 11.1 | Linear shooting endpoint matching and derivative superposition. The exponential example satisfies the two boundary values and the equation y'' = y. |
| 11.2 | The nonlinear shooting secant formula reaches the desired boundary value in one step when the terminal map is affine with nonzero slope and distinct starting guesses. |
| 11.3 | Exact centered-difference errors for cubic and quartic monomials, the linear tridiagonal row identity, and its strict interior diagonal-dominance bound when q > 0. |
| 11.4 | Boundary-row diagonal dominance under the chapter's derivative bounds. |
| 11.5 | The affine lift homogenizes the endpoints, and a cardinal basis recovers coefficients at the grid nodes. |

The module covers selected proof identities. Convergence of shooting and finite-difference solvers, full Galerkin construction, and the remaining exercises are outside this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All twelve theorems compile without proof placeholders or custom axioms.
