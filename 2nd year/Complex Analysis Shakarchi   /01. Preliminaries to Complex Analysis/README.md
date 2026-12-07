# Chapter 1 · Preliminaries to Complex Analysis

Lean 4 formalization of selected results from Chapter 1 of *Complex Analysis* by Elias M. Stein and Rami Shakarchi.

| Chapter section | Lean coverage |
| --- | --- |
| §1 | Completeness of the complex plane, compactness characterizations, and the nested compact intersection theorem |
| §2 | Boundedness and uniform continuity on compact sets, complex derivative rules, Cauchy–Riemann equations and the derivative formula, the Cauchy–Hadamard formula, and convergence, analyticity and smoothness of scalar power series |
| §3 | Linearity, reversal of integration limits, the ML estimate, the primitive theorem for smooth parametrizations and finite chains of smooth pieces, closed-curve cancellation, and constancy on connected open sets when the derivative vanishes |

The explicit Wirtinger and Jacobian formulas, termwise derivative coefficients, general reparametrization independence, and the exercises remain outside this module.

## Verification

With Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`, run `lake env lean /path/to/SteinShakarchiChapter01.lean` from the Mathlib checkout.
