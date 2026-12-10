# Chapter 14 — Game Theory

Selected formalizations from Hillier and Lieberman's *Introduction to Operations Research*.

| Section | Lean coverage |
| --- | --- |
| 14.1–14.2 | Finite zero-sum payoff tables and pure saddle conditions. The first two political-campaign games have saddle values 1 and 0. The third has no pure saddle, and its third row is strictly dominated by its second row. |
| 14.3–14.4 | Finite mixed strategies and expected payoffs. The full third campaign game has value 2/11, certified by the row strategy (7/11, 4/11, 0) and the column strategy (0, 5/11, 6/11). |
| 14.5 | Pure-response inequalities extend to mixed guarantees and imply weak duality for the two game LP bounds. |

The example is checked against the full payoff matrix, including the dominated row. The general minimax existence theorem, full equivalence with LP optimality, extensions, and exercises remain outside the module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All thirteen theorems compile without proof placeholders or custom axioms. The dependency audit reports only `propext`, `Classical.choice`, and `Quot.sound` where applicable.
