# Chapter 8 — The Transportation and Assignment Problems

Selected results from Hillier and Lieberman, *Introduction to Operations Research*,
9th edition. This Lean module contains nine theorems.

| Section | Coverage |
| --- | --- |
| 8.1 | Balanced feasibility for the complete transportation grid with nonnegative real margins and the exact P & T shipping optimum of $152,535. |
| 8.2 | Transportation potential bounds, optimality of a feasible shipment supported on tight cells, and preservation of feasibility under nonnegative zero-margin updates. |
| 8.3–8.4 | Binary entries under integer unit row totals, row and column cost reductions, the zero-cost optimality criterion, and the Job Shop optimum of $29 per hour. |

The Job Shop certificate assumes a penalty M ≥ 13 and permits ties at
equality. The exhibited plan avoids the penalized cell. General integrality of
basic feasible solutions, complete transportation simplex and Hungarian
implementations, and exercises remain outside the module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/HillierChapter08.lean`. The dependency audit found
only `propext`, `Classical.choice`, and `Quot.sound`.
