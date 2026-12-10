# Chapter 5 — Initial-Value Problems for Ordinary Differential Equations

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 5.1 | Verification of the quartic initial-value solution in Exercise 5.1.1(d). |
| 5.2, 5.4 | Exact Euler, modified Euler, and classical RK4 table entries. Modified Euler and midpoint agree on affine right-hand sides. RK4 has the fourth-degree Taylor amplification polynomial on the linear test equation. |
| 5.6 | Exact moment checks for four-step Adams–Bashforth. |
| 5.10 | One-step Lipschitz perturbation bound and its geometric iteration. |
| 5.11 | Strict absolute stability of backward Euler and trapezoidal amplification for complex step parameters in the open left half-plane. |

The computations use exact arithmetic. General convergence proofs, adaptive step-size control, systems, and the remaining exercises are outside this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All eleven theorems compile without proof placeholders or custom axioms.
