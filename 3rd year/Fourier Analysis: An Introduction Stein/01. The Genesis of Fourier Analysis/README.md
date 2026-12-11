# Chapter 1 — The Genesis of Fourier Analysis

Selected formalizations from Elias M. Stein and Rami Shakarchi's *Fourier Analysis: An Introduction*.

- Section 1.2. D'Alembert's formula in primitive form recovers the initial displacement and velocity under the stated differentiability assumptions. Odd and even periodic reflections ensure both fixed endpoints. Twice differentiable traveling profiles solve the unit-speed wave equation.
- Section 1.3 and Exercise 9. The triangular pluck has the prescribed endpoints and peak. The stated coefficient formula vanishes on the even harmonics at the midpoint and on every third harmonic at one third of the string.
- Section 2.2. Radial powers with integer exponents at least two solve the separated radial Euler equation.

Derivation of the coefficient formula, Fourier-series convergence, and the full Dirichlet problem on the disk are outside this module.

All twelve theorems were checked with Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The dependency audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
