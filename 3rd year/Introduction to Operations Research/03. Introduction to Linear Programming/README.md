# Chapter 3 — Introduction to Linear Programming

Selected results from Hillier and Lieberman, *Introduction to Operations Research*,
9th edition. The Lean module contains nine theorems.

| Section | Coverage |
| --- | --- |
| 3.1–3.2 | Wyndor Glass, including the unique original optimum (2, 6) with objective 36, the complete optimal edge for the alternate objective, and the unbounded relaxation shown in Figure 3.6. |
| 3.2–3.3 | Standard maximization form with real nonnegative decision variables, closure of feasible and optimal decisions under convex combinations, and an upper bound from nonnegative row multipliers. |
| 3.4 | Union Airways' minimum daily staffing cost of 30,610 and the Southern Confederation of Kibbutzim's exact maximum return of 1,900,000/3. |

The staffing witness has integral coordinates and is optimal even among real
staffing levels. The crop model includes nonnegativity, quotas, land and water
limits, and two independent equations equating all three planted proportions.
The proofs certify the exhibited solutions directly. The complete corner-point
theorem, software tutorials, other applications, and exercises remain outside
this module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/HillierChapter03.lean`. The dependency audit of all nine
theorems returned only `propext`, `Classical.choice`, and `Quot.sound`.
