# Chapter 12 — Numerical Solutions to Partial Differential Equations

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 12.1 | The five-point Poisson stencil is exact on bivariate quadratics. A discrete harmonic node equals the average of its four neighbors. |
| 12.2 | The explicit heat update preserves local bounds for mesh ratio in [0,1/2]. Its sine-mode multiplier is exact; the Crank–Nicolson multiplier is nonexpansive on nonpositive real modes, and the Richardson heat recurrence has an unstable negative root for a positive mode parameter. |
| 12.3 | At unit squared mesh ratio, the two-traveling-wave formula solves the leapfrog stencil on the unrestricted integer lattice. |
| 12.4 | The basis functions in Exercise 12.4.1 take their prescribed nodal values, sum to one on both triangles, and agree along the common edge. |

The results cover selected stencil identities and amplification bounds. Full convergence, finite-grid wave boundary conditions, finite-element assembly, and the remaining exercises are outside this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All eleven theorems compile without proof placeholders or custom axioms.
