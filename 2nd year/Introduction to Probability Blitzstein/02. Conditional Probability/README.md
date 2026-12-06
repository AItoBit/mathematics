# Chapter 2 — Conditional Probability

Lean 4 formalization of selected results from Joseph K. Blitzstein and Jessica Hwang's *Introduction to Probability*. The module contains 22 declarations in `BlitzsteinHwang.Chapter02`.

| Section | Coverage |
| --- | --- |
| 2.2 | Conditional probability as a ratio and the probability-measure property after conditioning on a non-null event. |
| 2.3 | Multiplication and chain rules, Bayes' rule in extended nonnegative and real values, odds, finite and countable total probability, and the exact posterior in the diagnostic-test example. |
| 2.4 | Repeated conditioning, Bayes' rule with extra conditioning, and total probability with extra conditioning. |
| 2.5 | Independence of events, conditioning that leaves probability unchanged, independence of complements, mutual independence, and independence given an event. |

The measure-theoretic formulas use Mathlib's zero measure for conditioning on a null event. For ordinary textbook ratios, the conditioning events and ratio denominators must be positive. The chain rule needs positive prefix probabilities for that interpretation.

Coverage is partial. Other worked examples, recursive applications, simulations, and exercises remain.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib project with the module in its root, run:

```sh
lake env lean BlitzsteinHwangChapter02.lean
```

The module compiled without warnings. The axiom audit found only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` dependencies. An independent source review checked the principal formulas.
