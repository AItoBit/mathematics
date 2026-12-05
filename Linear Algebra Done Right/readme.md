# Linear Algebra Done Right in Lean 4

Selected results and exercises from Sheldon Axler’s *Linear Algebra Done Right*, fourth edition, formalized in Lean 4 with Mathlib. File names follow the book’s section numbering where available.

## Chapters

| Chapter | Topics covered |
| --- | --- |
| [1. Vector Spaces](01_Vector_Spaces/) | Complex arithmetic, vector space operations, and direct sums |
| [2. Finite-Dimensional Vector Spaces](02_Finite_Dimensional_Vector_Spaces/) | Span, linear independence, basis extension, and dimension formulas |
| [3. Linear Maps](03_Linear_Maps/) | Rank–nullity, matrices, change of basis, quotients, and duality |
| [4. Polynomials](04_Polynomials/) | Roots, division with remainder, factorization, and interpolation |
| [5. Eigenvalues and Eigenvectors](05_Eigenvalues_and_Eigenvectors/) | Minimal polynomials, triangular matrices, Gershgorin’s theorem, and commuting operators |
| [6. Inner Product Spaces](06_Inner_Product_Spaces/) | Cauchy–Schwarz, Bessel’s inequality, Gram–Schmidt, Riesz representation, and orthogonal projection |
| [7. Operators on Inner Product Spaces](../Linear%20Agebra%20Done%20Right/07_Operators_on_Inner_Product_Spaces/) | Adjoints, the self-adjoint spectral theorem, positive operators, isometries, and right singular directions |
| [8. Operators on Complex Vector Spaces](../Linear%20Agebra%20Done%20Right/08_Operators_on_Complex_Vector_Spaces/) | Generalized eigenspaces, nilpotent operators, Cayley–Hamilton, and trace |
| [9. Multilinear Algebra and Determinants](../Linear%20Agebra%20Done%20Right/09_Multilinear_Algebra_and_Determinants/) | Bilinear and alternating forms, determinants, and tensor products |

Chapters 7–9 are stored in the sibling directory named `Linear Agebra Done Right`. The links above point to their existing locations.

## Checking a file

The Lean files were checked with Lean 4.28.0 and Mathlib revision `8f9d9cf`, with no `sorry` or new axioms. From the root of a matching Mathlib project, run:

```sh
lake env lean "/path/to/mathematics/Linear Algebra Done Right/01_Vector_Spaces/AxlerSection1A.lean"
```

For complex inner product spaces, the files follow Mathlib’s convention that the inner product is linear in its second argument. Each file’s declarations give the hypotheses and scope of the results formalized there.
