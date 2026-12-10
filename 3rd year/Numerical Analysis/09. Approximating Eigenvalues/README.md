# Chapter 9 — Approximating Eigenvalues

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 9.1–9.2 | Gershgorin inclusion for real eigenvectors, exact verification of the eigenpairs of the matrix reconstructed from Exercise 9.1.1(a), and transport of eigen-equations under a matrix intertwining relation. |
| 9.3 | Powers acting on an eigenvector and the shifted inverse-power relation when a left inverse exists. |
| 9.4–9.5 | Involution of a unit-direction Householder reflection, QR-step similarity under orthogonality, and characteristic-polynomial preservation. |
| 9.6 | SVD transpose identity, invariance of the Gram matrix under orthogonal left multiplication, and exact Gram reconstruction and eigenpairs in Exercise 9.6.5. |

The results use exact arithmetic. Algorithmic convergence, full tridiagonalization, and SVD construction remain outside this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All thirteen theorems compile without proof placeholders or custom axioms.
