# Apostol’s Calculus, Volume II — Lean 4 Formalization

This directory contains Lean 4 formalizations of selected results from Tom M. Apostol’s *Calculus, Volume II*. The files follow the book’s 15 chapters and use definitions and theorems from [Mathlib](https://github.com/leanprover-community/mathlib4). Each chapter covers a selection of theorems and examples.

## Chapter index

| Chapter | Topic | Selected coverage |
| --- | --- | --- |
| 01 | [Linear Spaces](01_Linear_Spaces/) | Subspaces, bases, and Euclidean spaces |
| 02 | [Linear Transformations and Matrices](02_Linear_Transformations_and_Matrices/) | Linear maps, matrix representations, and change of basis |
| 03 | [Determinants](03_Determinants/) | Determinant identities and invertibility |
| 04 | [Eigenvalues and Eigenvectors](04_Eigenvalues_and_Eigenvectors/) | Eigenvectors, characteristic polynomials, and diagonalization |
| 05 | [Eigenvalues of Operators Acting on Euclidean Spaces](05_Eigenvalues_of_Operators_Acting_on_Euclidean_Spaces/) | Spectral results and quadratic forms |
| 06 | [Linear Differential Equations](06_Linear_Differential_Equations/) | Integrating factors, the Wronskian, and constant-coefficient equations |
| 07 | [Systems of Differential Equations](07_Systems_of_Differential_Equations/) | Matrix exponentials and variation of constants |
| 08 | [Differential Calculus of Scalar and Vector Fields](08_Differential_Calculus_of_Scalar_and_Vector_Fields/) | Directional derivatives, gradients, and Jacobians |
| 09 | [Applications of Differential Calculus](09_Applications_of_Differential_Calculus/) | Transport equations, implicit differentiation, and constrained extrema |
| 10 | [Line Integrals](10_Line_Integrals/) | Potential differences, closed paths, and path independence |
| 11 | [Multiple Integrals](11_Multiple_Integrals/) | Fubini, Green’s theorem on rectangles, and change of variables |
| 12 | [Surface Integrals](12_Surface_Integrals/) | Oriented area vectors, flux, and Gauss’s theorem for boxes |
| 13 | [Set Functions and Elementary Probability](13_Set_Functions_and_Elementary_Probability/) | Conditional probability, Bayes’ rule, independence, and Bernoulli trials |
| 14 | [Calculus of Probabilities](14_Calculus_of_Probabilities/) | Distribution functions, variance, Chebyshev’s inequality, and the strong law |
| 15 | [Introduction to Numerical Analysis](15_Introduction_to_Numerical_Analysis/) | Interpolation, Chebyshev polynomials, trapezoidal error, and Stirling’s formula |

## Check a Lean file

Use Lean `v4.28.0` and Mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. With both repositories cloned and the Mathlib checkout at that revision, run these commands from the root of the Mathlib checkout. Set `APOSTOL_DIR` to the location of this directory in your clone of `AItoBit/mathematics`.

```bash
lake exe cache get
APOSTOL_DIR="/path/to/mathematics/Calculus Vol2 Tom Apostol"
lake env lean -DwarningAsError=true \
  "$APOSTOL_DIR/15_Introduction_to_Numerical_Analysis/ApostolChapter15NumericalAnalysis.lean"
```

To check another chapter, replace the last path with the corresponding `.lean` file from the index. Lean checks each proof as the file is elaborated. Use `#print axioms` with a theorem’s fully qualified name to inspect its foundational dependencies.
