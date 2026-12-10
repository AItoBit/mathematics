# Chapter 19 — Markov Decision Processes

Selected formalizations from Hillier and Lieberman's *Introduction to Operations Research*.

| Section | Lean coverage |
| --- | --- |
| 19.1–19.2 | Admissible machine-maintenance actions, rational transition probabilities and costs, and the preferred policy's exact stationary distribution. |
| 19.3–19.4 | Average-cost Bellman inequalities and a stationary-average certificate. The preferred policy attains 5/3 thousand dollars per week and minimizes cost over admissible stationary deterministic policies with a stationary distribution. |
| 19.5 | Exact discounted Bellman equations at discount 9/10. A finite-state comparison theorem certifies the preferred policy against admissible stationary deterministic policies with values satisfying their fixed-policy equations. |

The preferred policy does nothing in states 0 and 1, overhauls in state 2, and replaces in state 3. Its exact discounted value vector in thousands of dollars is (30510, 33190, 38035, 39705)/2041.

The formalization covers the rational stationary and discounted certificates. Policy-iteration termination, convergence of value iteration, existence of stochastic-process value representations, and exercises remain outside the module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All eight theorems compile without proof placeholders or custom axioms. The dependency audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
