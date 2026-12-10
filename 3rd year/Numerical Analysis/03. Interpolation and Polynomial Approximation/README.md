# Chapter 3 — Interpolation and Polynomial Approximation

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 3.1 | The Lagrange formula interpolates at every node of a finite set with distinct abscissas. |
| 3.2 | Neville's combination matches its endpoint values. The missing datum in Exercise 3.2.4 is exactly 5. |
| 3.3 | Newton updates preserve values at earlier nodes. The quadratic divided-difference formula interpolates all three nodes. |
| 3.4 | Cubic Hermite interpolation on [0,1] matches both endpoint values and derivatives. |
| 3.5 | The identity function has zero second derivative, as required by the natural boundary condition in Exercise 3.5.1. |
| 3.6 | Cubic Bézier and Hermite formulas agree with converted endpoint tangents. The coordinate polynomials in Exercise 3.6.2(a) are verified exactly. |

The proofs use exact arithmetic. General interpolation remainder bounds, spline uniqueness and construction, and the remaining exercises are outside this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`, without proof placeholders or custom axioms.
