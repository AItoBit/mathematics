# Chapter 18 — Inventory Theory

Selected formalizations from Hillier and Lieberman's *Introduction to Operations Research*.

| Section | Lean coverage |
| --- | --- |
| 18.3 | The basic economic order quantity is the unique global cost minimizer for positive setup, holding, and demand parameters. The loudspeaker example has exact order quantity √640000000. |
| 18.3 | Completing the square reduces the planned-shortage objective to an EOQ problem with effective holding rate hp/(h+p). The resulting batch and stock levels minimize the original cost globally. |
| 18.7 | The bicycle example has exact critical fractile 25/36. The order level −10000 log(11/36) maximizes the closed-form no-fixed-cost exponential-demand profit objective. |

The bicycle proof starts from the closed-form expected-profit function. Its derivation by integration, quantity discounts, periodic and multiechelon models, stochastic continuous review, revenue management, and exercises remain outside the module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All seven theorems compile without proof placeholders or custom axioms. The dependency audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
