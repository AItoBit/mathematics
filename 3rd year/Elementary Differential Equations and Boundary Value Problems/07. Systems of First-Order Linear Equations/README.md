# Chapter 7 — Systems of First-Order Linear Equations

Selected results from *Elementary Differential Equations and Boundary Value Problems*,
11th edition, by William E. Boyce, Richard C. DiPrima, and Douglas B. Meade
(printed pages 281–353). The module `BoyceChapter07.lean` uses the namespace
`Boyce.Chapter07`.

| Sections | Lean coverage |
| --- | --- |
| 7.1–7.4 | Vector form of a solution, unique initial coordinates for a nonsingular matrix, superposition, differences of solutions, and real and imaginary parts of solutions of a real system. |
| 7.5–7.7 | Real eigenvector modes, the derivative and invertibility of the matrix exponential, global existence and uniqueness for constant homogeneous systems, and the initial-value formula from supplied fundamental columns. |
| 7.8 | A length-two generalized-eigenvector mode. |
| 7.9 | Variation of parameters in differential and integral form, assuming continuity of the inverse-weighted forcing in the integral formula. |

The general continuous variable-coefficient initial-value theorem, Abel's trace
formula, full Jordan-chain and phase-portrait classifications, and the exercises
remain outside the module.

## Verification

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project run
`lake env lean /path/to/BoyceChapter07.lean`.
