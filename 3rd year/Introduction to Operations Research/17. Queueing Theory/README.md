# Chapter 17 — Queueing Theory

Selected results from Hillier and Lieberman's *Introduction to Operations Research*.

- For M/M/1, the occupancy distribution is nonnegative, normalized by a geometric series, and satisfies adjacent-state detailed balance. The occupancy and queue-length expectations are proved using convergent sums.
- Little's identities are verified for the explicit M/M/1 formulas.
- County Hospital calculations reproduce the one- and two-doctor cases of Table 17.2, including mean queue waits of 2/3 and 1/24 hour, respectively.
- The zero-variance specialization of the Pollaczek–Khinchine formula halves the mean queue length relative to M/M/1 at the same rates.

The two-server and M/G/1 calculations use the chapter's formulas. General Little's law, stochastic convergence, priority queues, queueing networks, and exercises are outside the module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All ten theorems compile without proof placeholders or custom axioms. The dependency audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
