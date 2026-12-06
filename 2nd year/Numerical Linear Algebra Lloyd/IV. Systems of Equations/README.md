# Part IV · Systems of Equations

Selected formalizations from Lectures 20–23 of *Numerical Linear Algebra* by Lloyd N. Trefethen and David Bau III.

| Lecture | Lean coverage |
| --- | --- |
| 20. Gaussian Elimination | Elementary elimination row operation and inverse, pivot clearing, trailing entry update, two-by-two LU, and reduction of a certified LU solve to triangular systems |
| 21. Pivoting | Existence of a maximum-magnitude pivot in eligible rows, the multiplier bound, and equivalence of original and row-permuted systems |
| 22. Stability of Gaussian Elimination | Single-update growth bound, its iteration under stage maximum bounds, and the residual characterization of a pivoted LU backward-error certificate |
| 23. Cholesky Factorization | Positive-definite Schur complement over the reals, positive definiteness of a nonsingular Gram factor, and exact upper Cholesky factorization with positive diagonal for real symmetric positive-definite two-by-two matrices |

The module covers exact-arithmetic results and conditional error certificates. General LU and Cholesky algorithms, full-dimensional Cholesky existence and uniqueness over the complex numbers, and the floating-point stability guarantees remain outside its scope.

## Verification

With Lean 4.34.0 and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`, run `lake env lean /path/to/TrefethenBauSystemsOfEquations.lean` from the Mathlib checkout. The module has no proof placeholders or added axioms.
