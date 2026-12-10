# Chapter 2 — Solutions of Equations of One Variable

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 2.1 | A bisection step preserves an ordered sign bracket, halves its width, and contains a zero for a continuous function. The midpoint error is bounded by half the width. |
| 2.2 | A geometric error bound under contraction toward an existing fixed point. Exact quartic rearrangement from Exercise 2.2.1(d) and the fourth square-root iterate from Exercise 2.2.9. |
| 2.3–2.4 | Exact Newton error identities for a square-root equation and a double root. |
| 2.5 | Exact Aitken acceleration of geometric errors and the first three accelerated partial sums from Exercise 2.5.17(b). |
| 2.6 | The synthetic-division remainder identity used in deflation. |

The bisection model uses a nonpositive left endpoint and a nonnegative right endpoint. The proofs use exact arithmetic. General convergence guarantees for Newton, secant, and Müller iterations and the remaining exercises are outside this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The eleven theorems compile without proof placeholders or custom axioms.
