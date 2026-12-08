# Chapter 9 — Nonlinear Differential Equations and Stability

Selected results from Boyce, DiPrima, and Meade, *Elementary Differential Equations
and Boundary Value Problems*, 11th edition. The namespace is `Boyce.Chapter09`.

The module covers the planar characteristic polynomial, constant equilibrium
solutions, competing-species nullclines, predator–prey coexistence and its first
integral, the positive-definiteness criterion for a quadratic form, and Lyapunov
nonincrease and bounds for supplied trajectories. It also verifies the pendulum
energy derivative, the clockwise unit-circle orbit, and the nonzero Lorenz
equilibrium formulas.

General nonlinear linearization and stability theorems, the Bendixson and
Poincaré–Bendixson theorems, chaotic dynamics, and exercises remain outside this
module.

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project run
`lake env lean /path/to/BoyceChapter09.lean`.
