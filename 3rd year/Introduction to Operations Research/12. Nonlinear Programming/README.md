# Chapter 12 — Nonlinear Programming

Selected formalizations from Hillier and Lieberman's *Introduction to Operations Research*.

| Section | Lean coverage |
| --- | --- |
| 12.2 | The three nonlinear Wyndor models attain optima of 36 at (2, 6), 857 at (8/3, 5), and 198 at (3, 3). |
| 12.6 | A finite-constraint Lagrangian certificate derives a global objective bound from nonnegative multipliers, complementarity, and a Lagrangian maximum. The logarithmic example attains 3 at (0, 3). |
| 12.7 | The quadratic program attains 270 at (12, 9), certified by completing squares and using the active linear constraint. |

The Lagrangian theorem assumes a global maximum of the Lagrangian on the specified domain. Derivation from the full first-order KKT conditions, convergence of the chapter's algorithms, other examples, and exercises remain outside this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The dependency audit for all six theorems reports only `propext`, `Classical.choice`, and `Quot.sound`. The statements and numerical data were independently compared with the supplied chapter.
