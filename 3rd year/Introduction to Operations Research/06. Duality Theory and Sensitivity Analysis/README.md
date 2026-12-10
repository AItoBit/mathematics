# Chapter 6 — Duality Theory and Sensitivity Analysis

Selected results from Hillier and Lieberman, *Introduction to Operations Research*,
9th edition. This Lean module contains 15 theorems.

| Section | Coverage |
| --- | --- |
| 6.1–6.3 | The primal–dual gap identity, weak duality, complementary slackness for feasible pairs with equal values, certification of both optima, and both unboundedness–infeasibility implications. |
| 6.4 | Representation of a free variable as the difference of two nonnegative variables. |
| 6.2, 6.6–6.7 | A shadow-price upper bound for RHS changes and exact sensitivity results for the original Wyndor problem. |

For the original Wyndor instance the primal vector is (2, 6), the dual vector
is (0, 3/2, 1), and both objective values are 36. For simultaneous capacity
changes the final basis stays feasible exactly when b₂ ≥ 0, b₃ ≥ b₂, and
b₃ − b₂ ≤ 3b₁. In that region its exact optimal value is 3b₂/2 + b₃.
The module also checks the three one-at-a-time ranges and the simultaneous
objective-coefficient region in which (2, 6) remains optimal.

General strong duality, the dual simplex algorithm, spreadsheet procedures,
and exercises remain outside the module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/HillierChapter06.lean`. The dependency audit found
only `propext`, `Classical.choice`, and `Quot.sound`.
