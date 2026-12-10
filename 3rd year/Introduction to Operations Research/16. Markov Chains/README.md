# Chapter 16 — Markov Chains

Selected results from Hillier and Lieberman's *Introduction to Operations Research*.

- Composition preserves stochasticity. The weather example's two-step matrix is verified exactly.
- The weather transition matrix has unique stationary distribution (3/4, 1/4) in dry/rain order. The displayed pair on printed page 739 is reversed relative to its own balance equations and the transition matrix.
- The two gambling absorption systems give 4/5 and 1/5 from an initial fortune of two dollars. The proof solves the first-step equations.
- The two-machine repair model has unique normalized generator balance (2/5, 2/5, 1/5).

General convergence, measure-theoretic hitting probabilities, first-passage times, and exercises are outside the module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All ten theorems compile without proof placeholders or custom axioms. The dependency audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
