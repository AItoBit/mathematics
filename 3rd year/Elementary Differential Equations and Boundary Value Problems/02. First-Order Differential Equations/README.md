# Chapter 2 — First-Order Differential Equations

Selected results from *Elementary Differential Equations and Boundary Value Problems*,
11th edition, by William E. Boyce, Richard C. DiPrima, and Douglas B. Meade
(printed pages 24–102). The namespace is `Boyce.Chapter02`.

| Sections | Lean coverage |
| --- | --- |
| 2.1–2.2 | Integrating-factor identity and the chain-rule step for separation of variables where the denominator is nonzero. |
| 2.3 | Explicit solutions for the equal-flow salt tank and continuously compounded balance. |
| 2.4, 2.8 | Global existence and uniqueness for continuous linear coefficients on ℝ, equivalence with the integral equation for continuous integrands, quantitative Picard–Lindelöf existence, and local uniqueness under uniform state Lipschitz bounds. |
| 2.5 | Logistic equilibria and direction-field signs. |
| 2.6 | Chain-rule conservation when a differentiable potential is given. |
| 2.7 | Forward Euler recurrence and its closed form for the constant-rate homogeneous test equation. |
| 2.9 | Closed forms for affine first-order difference equations, including multiplier one. |

The exactness criterion based on equality of mixed partials, the broader modeling
examples, the full treatment of population dynamics, and the exercise sets are outside
this module. The nonlinear theorem uses Mathlib's quantitative Lipschitz formulation.
The linear theorem here takes coefficients continuous on all of ℝ.

## Verification

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project, run
`lake env lean /path/to/BoyceChapter02.lean`.
