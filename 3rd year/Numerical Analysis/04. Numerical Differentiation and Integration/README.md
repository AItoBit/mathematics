# Chapter 4 — Numerical Differentiation and Integration

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 4.1–4.2 | The forward-difference table value 0.9140, the centered cubic error, exact differentiation of quartics by the five-point stencil, and Richardson cancellation of the fourth-order term. |
| 4.3–4.4 | Simpson's rule on monomials through degree three, its exact quartic error, and the error after subdividing the panel into two halves. |
| 4.5–4.6 | The one-panel Romberg/Simpson identity and exact adaptive Simpson correction for fourth powers. |
| 4.7 | Two- and three-node Gauss–Legendre moment checks through degrees three and five respectively, and the nonzero two-node quartic error. |

The quadrature checks use actual interval integrals. The finite differences use exact arithmetic. General analytic error bounds, improper and multiple integrals, and the remaining exercises are outside this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All twelve theorems compile without proof placeholders or custom axioms.
