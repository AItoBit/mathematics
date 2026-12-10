# Chapter 4 — Solving Linear Programming Problems: The Simplex Method

Selected results from Hillier and Lieberman, *Introduction to Operations Research*,
9th edition. The Lean module contains 12 independently reviewed theorems.

| Section | Coverage |
| --- | --- |
| 4.2–4.3 | Nonnegative slack equivalence, the minimum-ratio step and its maximality, feasibility of a ray when no row can leave, and the reduced-cost optimality bound. |
| 4.4 | A tableau pivot that normalizes the pivot column and preserves the system of row equations. Both Wyndor pivots reproduce Table 4.8 over exact rationals. The final objective row certifies the real optimum at (2, 6), with value 36 in thousands of dollars per week. |
| 4.6 | The finite nonnegative artificial-variable sum vanishes exactly when every artificial variable is zero. |

The module checks the selected pivots and their algebraic properties. General
simplex termination, anti-cycling rules, a full Phase I or Big-M algorithm,
software tutorials, and exercises remain outside its scope.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/HillierChapter04.lean`. The dependency audit found
only `propext`, `Classical.choice`, and `Quot.sound`.
