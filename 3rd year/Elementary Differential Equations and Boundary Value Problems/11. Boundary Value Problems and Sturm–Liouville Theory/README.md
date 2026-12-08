# Chapter 11 — Boundary Value Problems and Sturm–Liouville Theory

Selected results from Boyce, DiPrima, and Meade, *Elementary Differential Equations
and Boundary Value Problems*, 11th edition. The module uses `Boyce.Chapter11`.

| Sections | Lean coverage |
| --- | --- |
| 11.1–11.2 | Dirichlet sine modes, nontriviality for positive indices, the Lagrange identity, weighted orthogonality for separated Robin conditions, and the Dirichlet energy identity. |
| 11.3 | Necessary resonant forcing compatibility and addition of a homogeneous solution with the same boundary conditions. |
| 11.4–11.5 | Bessel's differential equation in radial divergence form away from the singular endpoint. |
| 11.6 | Mean convergence given a complete orthonormal Hilbert basis. |

Robin conditions are expressed in value and flux variables. The regular-problem
spectral existence, eigenvalue reality and completeness theorems, Fredholm
sufficiency, singular endpoint convergence, and the exercises remain outside
this module.

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project run
`lake env lean /path/to/BoyceChapter11.lean`.
