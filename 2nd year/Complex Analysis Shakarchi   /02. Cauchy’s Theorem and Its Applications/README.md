# Chapter 2 · Cauchy's Theorem and Its Applications

Lean 4 formalization of selected results from Chapter 2 of *Complex Analysis* by Elias M. Stein and Rami Shakarchi.

| Section | Lean coverage |
| --- | --- |
| §§1–2 | Goursat for triangles and rectangles, disk primitives, and vanishing on the boundary circle |
| §3 | The normalized Gaussian Fourier transform example |
| §4 | Cauchy's integral and higher derivative formulas, Cauchy estimates, the Taylor expansion, Liouville's theorem, polynomial root existence, and the identity theorem |
| §5 | Rectangle Morera, locally uniform limits and their derivatives, differentiation of a parameter integral with a jointly continuous derivative, and holomorphicity of the reflected branch |

The second integral example, general path version of disk Cauchy, boundary gluing in Schwarz reflection, Runge approximation, and exercises remain outside this module.

## Verification

Use Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. In that checkout, run `lake env lean /path/to/SteinShakarchiChapter02.lean`.
