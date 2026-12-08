# Chapter 4 — Higher-Order Linear Differential Equations

Selected results from *Elementary Differential Equations and Boundary Value Problems*,
11th edition, by William E. Boyce, Richard C. DiPrima, and Douglas B. Meade
(printed pages 169–188). The module `BoyceChapter04.lean` uses the namespace
`Boyce.Chapter04`.

| Section | Lean coverage |
| --- | --- |
| 4.1 General Theory | Linearity, homogeneous superposition, differences of particular solutions, Wronskian matching of initial data, and the spanning argument conditional on IVP uniqueness. |
| 4.2 Constant Coefficients | Real characteristic-root solutions and the shifted derivative identities for exponential monomials. |
| 4.3 Undetermined Coefficients | Nonresonant exponential forcing and the printed resonant cubic particular solution for `(D-1)^3 y = 4 exp(t)`. |
| 4.4 Variation of Parameters | Construction from the Wronskian row equations, with supplied coefficient derivatives or with integrals of supplied continuous row solutions. |

The module uses the monic operator and represents derivatives by explicit components
linked by `HasDerivAt`. General interval IVP existence and uniqueness, completeness
of the characteristic solution families, construction of continuous row solutions
from the Wronskian, and the exercise sets remain outside the module.

## Verification

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project run
`lake env lean /path/to/BoyceChapter04.lean`.
