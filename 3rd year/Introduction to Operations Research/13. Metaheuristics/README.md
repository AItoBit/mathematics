# Chapter 13 — Metaheuristics

Selected formalizations from Hillier and Lieberman's *Introduction to Operations Research*.

| Section | Lean coverage |
| --- | --- |
| 13.1 | The continuous objective in Figure 13.1 attains a global maximum of 4,400,000 at x = 20 on [0, 31]. |
| 13.2 | The minimization incumbent never worsens. A tabu move is admissible by aspiration only if it strictly improves the incumbent. Table 13.3 uniquely selects the cost-70 move. |
| 13.3 | The maximization acceptance rule accepts every nonworsening move, stays in (0, 1] at positive temperature, and accepts worsening moves with strictly smaller probability at lower positive temperatures. |
| 13.4 | Matching parental genes are inherited before mutation. The integer objective has a unique optimum at x = 20, and the first generation in Table 13.7 contains this optimum. |

The continuous optimum follows from a polynomial factorization and sign bounds. The integer optimum and selected tabu move use exact finite verification. The full search algorithms, convergence guarantees, and exercises are outside the module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All eleven theorems compile without proof placeholders or custom axioms.
