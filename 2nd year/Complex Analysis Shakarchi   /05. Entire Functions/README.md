# Chapter 5 · Entire Functions

Selected Lean 4 results from Chapter 5 of *Complex Analysis* by Elias M. Stein and Rami Shakarchi.

| Section | Lean coverage |
| --- | --- |
| §1 | Jensen's formula with divisor multiplicities |
| §2 | Quantitative zero counts and an eventual bound under exponential growth control |
| §3 | Convergence and nonvanishing of products with summable deviations, holomorphic product convergence, and Euler's sine product |
| §4 | Entire primary factors, the genus-one estimate, and construction of an entire function with the specified zero set for sequences escaping bounded sets with summable squared reciprocal norms |
| §5 | Polynomial rigidity under a full-norm polynomial growth bound |

General prescribed multiplicities and unrestricted Weierstrass products, the full Hadamard factorization theorem, the logarithmic-derivative series for products, and exercises remain outside this formalization.

## Verification

Use Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that checkout run `lake env lean /path/to/SteinShakarchiChapter05.lean`.
