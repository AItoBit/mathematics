# Chapter 5 — Series Solutions of Second-Order Linear Equations

Selected results from *Elementary Differential Equations and Boundary Value Problems*,
11th edition, by William E. Boyce, Richard C. DiPrima, and Douglas B. Meade
(printed pages 189–240). The file `BoyceChapter05.lean` uses the namespace
`Boyce.Chapter05`.

| Sections | Lean coverage |
| --- | --- |
| 5.1–5.3 | Geometric summation, formal coefficient differentiation, the normalized ordinary-point coefficient formula, and formal harmonic and Airy recurrences. |
| 5.4 | Derivatives of real powers on the positive half-line and the Euler indicial equation. |
| 5.5–5.6 | Frobenius coefficient splitting, the indicial condition, the recurrence where its denominator is nonzero, and the nonzero-denominator result for the larger of two distinct real roots. |
| 5.7 | Bessel's indicial polynomial, the formal order-zero recurrence and its converse, and summability of the classical J₀ series at each real argument. |

Formal coefficient identities use Mathlib's formal power series. The general analytic
existence and radius theorems, logarithmic Frobenius branches, proof that the summed
J₀ series satisfies the analytic ODE, and the exercises remain outside the module.

## Verification

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project run
`lake env lean /path/to/BoyceChapter05.lean`.
