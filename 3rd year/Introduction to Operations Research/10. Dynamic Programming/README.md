# Chapter 10 — Dynamic Programming

Selected formalizations from Hillier and Lieberman's *Introduction to Operations Research*.

| Section | Lean coverage |
| --- | --- |
| 10.1 | Exact enumeration of the stagecoach routes. Three routes attain the minimum cost of 11. |
| 10.2 | Bellman lower-bound and attainment certificates for finite-horizon trajectories with additive natural-number costs and zero terminal cost. |
| 10.3 | World Health Council allocation (1, 3, 1), yielding 170,000 additional person-years, and Government Space Project allocation (1, 0, 1), yielding failure probability 0.060 in the textbook's product model. |
| 10.4 | Las Vegas example evaluated with an exact integer recurrence. The value from three chips with three rounds remaining has numerator 20 over 27, and one chip is the unique optimal first stake in the recurrence. |

Coverage is limited to these results. The Las Vegas calculation directly checks the recurrence and first decision. A theorem connecting the recurrence to a separate stochastic policy model, the other worked examples, and the exercises are outside this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The module adds no axioms or proof placeholders. The Bellman theorems have no axiom dependencies. The finite example theorems depend only on Lean's `propext`.

The tables, index mappings, and recurrence were independently compared with the supplied chapter.
