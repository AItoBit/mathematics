# Chapter 7 — Other Algorithms for Linear Programming

Selected results from Hillier and Lieberman, *Introduction to Operations Research*,
9th edition. The Lean module contains 15 theorems.

| Section | Coverage |
| --- | --- |
| 7.1 | Dual simplex ratio feasibility and maximality, an infeasibility certificate from a nonnegative row with a negative RHS, and both exact Wyndor tableau pivots from Table 7.1. |
| 7.2 | Convexity of an attained maximum of parameter-affine objectives on a fixed feasible set, and the three Wyndor regimes from Table 7.2, including both breakpoints. |
| 7.3 | Upper-bound complementation, the largest feasible incoming step, and the objective certificate for the bounded example at (1, 8, 6). |
| 7.4 | Positivity of fractional and scaled interior steps, the exact first unscaled trial point for the inequality example, and the algebra of the half-step recurrence in the equality example. |

The proofs cover the listed steps and worked examples. Full algorithm
termination, convergence, the general parametric RHS algorithm, and exercises
remain outside the module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/HillierChapter07.lean`. The dependency audit found
only `propext`, `Classical.choice`, and `Quot.sound`.
