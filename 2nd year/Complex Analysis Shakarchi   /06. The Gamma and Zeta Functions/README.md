# Chapter 6 · The Gamma and Zeta Functions

Selected results from Chapter 6 of *Complex Analysis* by Elias M. Stein and Rami Shakarchi, formalized in Lean 4 using Mathlib.

| Section | Lean coverage |
| --- | --- |
| §1 · The Gamma function | Euler's integral and finite-product limit, holomorphicity away from the poles, recurrence, factorial values, meromorphic continuation, residues at every nonpositive integer, reflection, the beta integral on `(0, 1)`, and the entire reciprocal with simple zeros |
| §2 · The zeta function | Dirichlet-series convergence, the theta–Mellin identity and Gamma factor, continuation and symmetry of completed zeta, its two residues, the simple pole and entire regular part of zeta, the functional equation, trivial zeros, and the Euler product |

The book's `ξ` corresponds to Mathlib's `completedRiemannZeta`, which has poles at 0 and 1. Residue statements use punctured neighborhoods so that the values Lean assigns at the poles play no role.

The half-line integral in Lemma 1.5, reciprocal Gamma growth and its Weierstrass product, the elementary correction-series construction, the vertical growth estimates, and the exercises remain to be formalized.

## Verification

Use Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout run `lake env lean /path/to/SteinShakarchiChapter06.lean`.
