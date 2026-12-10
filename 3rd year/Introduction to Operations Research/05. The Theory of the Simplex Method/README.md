# Chapter 5 — The Theory of the Simplex Method

Selected results from Hillier and Lieberman, *Introduction to Operations Research*,
9th edition. The Lean module contains 13 theorems.

| Section | Coverage |
| --- | --- |
| 5.1 | A unique optimum of a linear objective cannot be a strict mixture of distinct feasible points. |
| 5.2 | Basic-solution existence and uniqueness for an invertible basis, the matrix dictionary, the reduced-cost objective formula, and the optimality upper bound. |
| 5.3 | Optimality after a right-hand-side change when the updated basic coordinates stay nonnegative and the reduced costs stay nonpositive. Exact Wyndor basis, nonbasic columns, and cost multipliers. |
| 5.4 | The inverse update under an invertible basis exchange, checked exactly for the transition to Wyndor's final basis. |

The objective formula uses the maximization dictionary sign
`c_N − c_B B⁻¹ N`. The example orders its final basis as `(x₃, x₂, x₁)`,
so its basic coordinate vector is `(2, 6, 2)`. The general corner-point
existence and adjacency results, a complete revised simplex solver, and
exercises remain outside the module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/HillierChapter05.lean`. The dependency audit found
only `propext`, `Classical.choice`, and `Quot.sound`.
