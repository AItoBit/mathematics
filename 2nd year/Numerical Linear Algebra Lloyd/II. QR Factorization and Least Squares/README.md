# Part II · QR Factorization and Least Squares

Selected formalizations from Lectures 6–11 of *Numerical Linear Algebra* by Lloyd N. Trefethen and David Bau III.

| Lecture | Lean coverage |
| --- | --- |
| 6. Projectors | Self-adjoint idempotent characterization, orthogonal decomposition, and the distance-minimizing property |
| 7. QR Factorization | Full rectangular QR in column form, including rank-deficient input, and reduced QR for independent columns |
| 8. Gram–Schmidt Orthogonalization | Classical recurrence, preservation of prefix spans, and orthonormality after normalization |
| 9. MATLAB | Finite-precision experiments are outside the module |
| 10. Householder Triangularization | A single reflection, its formula, isometry and involution laws, and equal-norm target alignment over the reals |
| 11. Least Squares Problems | Equivalence of residual minimization, the normal equations, orthogonality, and the fitted projection. Existence for every design map, with uniqueness exactly when it is injective. |

The module uses exact arithmetic. It does not cover QR uniqueness with positive diagonal, the modified Gram–Schmidt operation counts, the full Householder triangularization algorithm, or the implementations of the three least-squares solvers.

## Verification

With Lean 4.34.0 and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`, run `lake env lean /path/to/TrefethenBauQRLeastSquares.lean` from the Mathlib checkout. The audit checks for proof placeholders and reports the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
