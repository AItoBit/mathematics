# Chapter 11 — Integer Programming

Selected formalizations from Hillier and Lieberman's *Introduction to Operations Research*.

| Section | Lean coverage |
| --- | --- |
| 11.1 | The California Manufacturing Co. model has a unique binary optimum of 14 million dollars, obtained by building both factories and neither warehouse. |
| 11.1 and 11.3 | Equivalences for contingent decisions, pairwise mutual exclusion, and the either-or big-M formulation when the relaxed inequalities are valid. |
| 11.5 and 11.6 | Exact rational optima for the California LP relaxation and both branches on the first decision variable. The values are 33/2 at the root, 9 in the zero branch, and 81/5 in the one branch. A generic fathoming lemma uses an LP bound below the next integer to rule out improvement. |
| 11.8 | An illustrative valid cut for the California model excludes a rational point with a positive Los Angeles warehouse variable. |

The binary optimum is checked by exhaustive enumeration of four Boolean choices. The LP bounds follow from linear combinations of the relaxation inequalities and are attained by explicit points. The module covers the stated results; the remaining examples, full algorithms, and exercises are outside its scope.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All nine theorems compile without proof placeholders or new axioms. The dependency audit reports only standard Lean axioms where needed.
