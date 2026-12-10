# Chapter 15 — Decision Analysis

Selected formalizations from Hillier and Lieberman's *Introduction to Operations Research*.

| Section | Lean coverage |
| --- | --- |
| 15.2 | Drilling without a survey is optimal at the textbook prior. It is at least as good as selling when the prior oil probability is at least 19/80. |
| 15.3–15.4 | Exact posterior probabilities, optimal actions after the survey, and exhaustive comparison of the four deterministic follow-up policies. The optimal policy earns 123 thousand dollars net. Perfect information is worth 142.5 thousand dollars; sample information adds 53 thousand dollars before fees and 23 thousand dollars after fees. |
| 15.5 | Exact policy thresholds 17/101 and 61/198, with ties at the thresholds. |
| 15.6 | The displayed utility values in Table 15.7 give optimal expected utility 0.3555 for the survey policy. |

All monetary amounts in the Lean model are in thousands of dollars. The utility calculation uses the textbook's displayed decimal values as exact rationals. A generic pointwise bound also proves the upper-bound property of perfect information for fixed actions. General decision-tree algorithms, additional sensitivity analyses, utility elicitation, and the exercises remain outside the module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All eleven theorems compile without proof placeholders or custom axioms. The audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
