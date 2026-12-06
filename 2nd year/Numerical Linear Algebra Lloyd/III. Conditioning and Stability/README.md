# Part III · Conditioning and Stability

Selected Lean 4 results from Lectures 12–19 of *Numerical Linear Algebra* by Lloyd N. Trefethen and David Bau III.

| Lectures | Lean coverage |
| --- | --- |
| 12 | Relative sensitivity bounds for multiplication and right-hand-side perturbations of invertible linear solves |
| 13 | Abstract relative rounding model, its absolute-error equivalent, and composition of two rounding factors |
| 14–15 | Backward-error certificates, residual equivalence for right-hand-side error, and conversion to forward bounds |
| 16 | QR factorization residual certificate and the exact perturbation expansion for combining stages |
| 17 | Componentwise solve residual bound and preservation of upper triangular sparsity under certified perturbations |
| 18 | Fixed-design sensitivity for the fitted response and for the normal-equation solution, with exact perturbation transfer along the fitted subspace |
| 19 | Spectral norm identity for the Gram matrix |

These results use exact arithmetic and stated perturbation hypotheses. The module leaves the asymptotic stability definitions and norm-independence theorem, IEEE rounding verification, the full Householder, back-substitution and least-squares rounding analyses, and the full table of least-squares condition numbers outside its scope.

## Verification

Use Lean 4.34.0 and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`. From the Mathlib checkout run `lake env lean /path/to/TrefethenBauConditioningStability.lean`.

The module has no proof placeholders or added axioms. The declaration audit found only `propext`, `Classical.choice`, and `Quot.sound`.
