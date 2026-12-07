# Chapter 3 · Meromorphic Functions and the Logarithm

Selected Lean 4 results from Chapter 3 of *Complex Analysis* by Elias M. Stein and Rami Shakarchi.

| Topics | Lean coverage |
| --- | --- |
| Zeros and poles | Isolated zeros, positive-order zero factorization, meromorphic local factorization, and divergence at poles |
| Residues | Circle integral of an integer Laurent monomial, and the residue formula on a circle given a finite principal-part decomposition |
| Singularities | Removability of a bounded isolated singularity |
| Logarithmic derivative | Simple poles and the local principal term `n / (z - c)` at a point of finite order `n` |
| Mapping theorems | Open mapping and maximum modulus |
| Logarithms | Existence and derivative of holomorphic branches on simply connected domains; existence and uniqueness of the normalized branch of log |
| Mean values | Circle mean for holomorphic functions and their real parts |

The general contour residue and argument principles, Rouché's theorem, Casorati–Weierstrass, rational classification on the sphere, contour homotopy invariance, and exercises remain outside the module.

## Verification

Use Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that checkout, run `lake env lean /path/to/SteinShakarchiChapter03.lean`.
