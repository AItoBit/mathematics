# Chapter 1 — Introduction

Selected results from *Elementary Differential Equations and Boundary Value Problems*,
11th edition, by William E. Boyce, Richard C. DiPrima, and Douglas B. Meade.
The module is `BoyceChapter01.lean` and uses the namespace `Boyce.Chapter01`.

| Section | Lean coverage |
| --- | --- |
| 1.1 Some Basic Mathematical Models; Direction Fields | Equilibria and slope signs for linear drag and the affine population model. |
| 1.2 Solutions of Some Differential Equations | General affine solution, global initial-value existence and uniqueness, the zero-coefficient case, the stable limit, and the explicit population, velocity, and distance formulas. |
| 1.3 Classification of Differential Equations | Verification of the sine and cosine solutions of the harmonic equation, nonadditivity of the sine restoring term, and the small-angle limit used for the pendulum linearization. |

The module treats initial-value solutions on the real line. The physical interpretation
of the falling-object formulas applies from release to impact. Direction-field plots,
numerical impact estimates, population extinction time, and the exercise sets are outside
the verified coverage.

## Verification

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project, run
`lake env lean /path/to/BoyceChapter01.lean`.
