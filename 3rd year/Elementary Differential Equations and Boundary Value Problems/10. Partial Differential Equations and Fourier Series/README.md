# Chapter 10 — Partial Differential Equations and Fourier Series

Selected results from Boyce, DiPrima, and Meade, *Elementary Differential Equations
and Boundary Value Problems*, 11th edition. The namespace is `Boyce.Chapter10`.

The module verifies Dirichlet sine and Neumann cosine endpoint conditions,
Fourier parity and orthogonality results, convergence in normalized circle
`L²`, Parseval's identity, and pointwise convergence for continuous circle
functions with summable coefficients. It verifies single separated modes for
the heat, wave, and Laplace equations, including the initial and boundary values
of the Dirichlet heat mode.

The textbook's Fourier jump-average theorem, full boundary-value spectra,
infinite PDE series solutions, and exercises remain outside this module.

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project run
`lake env lean /path/to/BoyceChapter10.lean`.
