# Part I · Fundamentals

Lean 4 formalization of selected results from the first five lectures of *Numerical Linear Algebra* by Lloyd N. Trefethen and David Bau III.

| Lecture | Formalized results |
| --- | --- |
| 1. Matrix-Vector Multiplication | Column combinations, coordinate vectors, and composition |
| 2. Orthogonal Vectors and Matrices | Orthonormal expansion and preservation of inner products and norms by linear isometries |
| 3. Norms | Submultiplicativity for the induced infinity, Frobenius, and spectral norms; the infinity-norm action bound; Frobenius invariance under adjoint; the spectral-norm Gram identity |
| 4. The Singular Value Decomposition | Right singular basis, forward and adjoint singular-vector identities, orthonormality of the positive-singular-value left family, and the singular-vector expansion |
| 5. More on the SVD | Descending order and the rank characterization by positive singular values |

The singular-vector expansion works over real and complex finite-dimensional inner-product spaces. The formalization uses a full right basis and the left vectors corresponding to positive singular values. A full left orthonormal completion, the uniqueness clauses of Theorem 4.1, low-rank optimality, and the exercises remain outside this module.

## Verification

In a Mathlib checkout at revision `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0, run `lake env lean /path/to/TrefethenBauFundamentals.lean`.

The declaration audit permits the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The module has no proof placeholders or added axioms.
