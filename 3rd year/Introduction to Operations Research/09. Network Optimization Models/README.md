# Chapter 9 — Network Optimization Models

Lean 4 formalization of selected results from Hillier and Lieberman's *Introduction to Operations Research*.

| Section | Verified result |
| --- | --- |
| 9.3 Shortest path | Feasible vertex labels bound every walk's cost. Both Seervada Park routes given in the text cost 13 miles, and every walk from O to T costs at least 13 miles. |
| 9.5 Maximum flow | The flow in Figure 9.8 is feasible. Conservation across the cut in Figure 9.10 bounds every feasible flow by 14, and the figure's flow attains 14. |
| 9.6 Minimum-cost flow | The distribution example has minimum cost $490. The proof gives an explicit feasible flow and derives a lower bound from node balances and arc capacities. |

Remaining coverage includes minimum spanning trees, general algorithm correctness, the network simplex method, project scheduling, and chapter exercises.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The module introduces no axioms or proof placeholders. The theorem audit reported only standard Lean axioms where dependencies were present.
