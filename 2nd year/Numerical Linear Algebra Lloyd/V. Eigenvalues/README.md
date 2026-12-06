# Part V · Eigenvalues

Selected Lean 4 results from Lectures 24–31 of *Numerical Linear Algebra* by Lloyd N. Trefethen and David Bau III.

| Lectures | Lean coverage |
| --- | --- |
| 24–25 | Characteristic roots, similarity invariance, Hermitian characteristic factorization, scalar shifts, and block deflation |
| 26 | Hessenberg structure under triangular multiplication and the tridiagonal structure of a symmetric Hessenberg matrix |
| 27 | Rayleigh quotient scaling, its value on an eigenvector, quadratic cancellation, and the reciprocal shifted eigenvalue identity |
| 28–29 | Exact QR invariants, accumulated intertwining, and characteristic polynomial preservation across arbitrary shifts |
| 30 | Supplementary Gershgorin and diagonal-dominance results |
| 31 | Hermitian block embedding of singular vector pairs and the Gram eigenvalue identity |

The proofs use exact arithmetic. Convergence rates, Householder reduction and bidiagonalization algorithms, numerical backward stability, and the Jacobi, bisection and divide-and-conquer algorithms remain outside the module.

## Verification

Use Lean 4.34.0 and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`. In that Mathlib checkout run `lake env lean /path/to/TrefethenBauEigenvalues.lean`. The proofs have no placeholders or added axioms.
