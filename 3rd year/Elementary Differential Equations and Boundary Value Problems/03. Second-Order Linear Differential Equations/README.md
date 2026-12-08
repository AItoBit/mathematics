# Chapter 3 — Second-Order Linear Differential Equations

Selected results from *Elementary Differential Equations and Boundary Value Problems*,
11th edition, by William E. Boyce, Richard C. DiPrima, and Douglas B. Meade
(printed pages 103–168). The formalization is in `BoyceChapter03.lean` under
`Boyce.Chapter03`.

| Sections | Lean coverage |
| --- | --- |
| 3.1–3.4 | Characteristic-root exponential solutions, superposition, coefficient matching for nonzero Wronskian, Abel's derivative and identity with a supplied primitive, exponentially modulated sine and cosine solutions, and the repeated-root solution. |
| 3.5–3.6 | The difference of particular solutions is homogeneous, a constant trial for constant forcing, and variation of parameters in both differential and integral form. |
| 3.7–3.8 | Undamped harmonic modes and a normalized resonant particular solution. |

`Solves` records velocity explicitly and ties it to position with `HasDerivAt`.
The declarations use whole-line hypotheses. General variable-coefficient initial-value
existence and uniqueness, completeness of the characteristic solution families, reduction
of order for a general known solution, broader vibration analysis, and the exercise sets
are outside the verified coverage.

## Verification

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project run
`lake env lean /path/to/BoyceChapter03.lean`.
