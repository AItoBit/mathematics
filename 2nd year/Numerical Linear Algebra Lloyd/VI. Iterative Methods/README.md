# Part VI · Iterative Methods

Selected Lean 4 results from Lectures 32–40 of *Numerical Linear Algebra* by Lloyd N. Trefethen and David Bau III.

| Lectures | Lean coverage |
| --- | --- |
| 32–33 | Krylov spaces, nesting, the action of the operator on successive spaces, and one Arnoldi projection step |
| 34 | Ritz residual orthogonality, the rank-one residual identity from an Arnoldi factorization, and its norm |
| 35 | Existence via projection and residual minimization on a search space, plus monotonicity for nested spaces |
| 36–37 | Symmetry of the compression and preservation of moments of degree below the Krylov dimension |
| 38 | Galerkin energy minimization, with strict improvement over distinct competitors for positive-definite energy |
| 39 | Coordinate and residual identities for biorthogonal families |
| 40 | Left and right preconditioning equivalences, and preservation of symmetry and nonnegative energy by congruence |

The module leaves full iteration recurrences, no-breakdown and convergence guarantees, the GMRES polynomial bounds, and degree-`2n−1` Gauss quadrature exactness outside its scope.

## Verification

Use Lean 4.34.0 and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`. From the Mathlib checkout run `lake env lean /path/to/TrefethenBauIterativeMethods.lean`. The module has no proof placeholders or added axioms.
