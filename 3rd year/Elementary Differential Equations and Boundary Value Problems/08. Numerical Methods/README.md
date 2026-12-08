# Chapter 8 — Numerical Methods

Selected results from *Elementary Differential Equations and Boundary Value Problems*,
11th edition, by William E. Boyce, Richard C. DiPrima, and Douglas B. Meade
(printed pages 354–387). The module `BoyceChapter08.lean` uses namespace
`Boyce.Chapter08`.

| Sections | Lean coverage |
| --- | --- |
| 8.1–8.3 | Forward and backward Euler, Heun's improvement, and classical RK4. Includes the local Euler Taylor remainder and amplification formulas for a scalar linear test equation. |
| 8.4 | Adams–Bashforth 2 and 4, Adams–Moulton 2 and 4, the fourth-order predictor–corrector, and BDF2/BDF4. Includes the fourth-order Adams quadrature moments and BDF consistency on affine solutions with constant forcing. |
| 8.5 | Euler, Heun, and RK4 steps on real modules, with the Euler update specialized to a system coordinate and two exact Euler steps from Example 1. |
| 8.6 | The forward Euler stability interval, decay of its iterates inside that interval, backward Euler amplification for a negative real eigenvalue, and a discrete Grönwall error bound under supplied local defects. |

General order and convergence proofs for RK4 and the multistep methods, floating-point
roundoff, stiffness examples, and exercises remain outside this module.

## Verification

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project run
`lake env lean /path/to/BoyceChapter08.lean`.
