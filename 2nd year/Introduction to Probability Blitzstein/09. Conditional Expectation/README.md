# Chapter 9 · Conditional Expectation

Lean 4 formalization of core results from Chapter 9 of *Introduction to Probability* by Joseph K. Blitzstein and Jessica Hwang.

| Sections | Lean coverage |
| --- | --- |
| 9.1 | Expectation under a normalized event restriction and the law of total expectation over a finite measurable partition, including zero-mass cells |
| 9.2 | Conditional expectation given a random variable as the mean of its conditional distribution kernel |
| 9.3 | Independence, measurable factors, linearity, integration over known events, the tower property, and residual orthogonality |
| 9.4 | Least-squares prediction via orthogonal projection in L² |
| 9.5 | Conditional second-moment formula and the law of total variance |

The worked probabilistic models, simulations, and exercises remain outside this module. Conditional expectations and conditional variance identities use the almost-everywhere interpretation where appropriate.

## Verification

Use Lean 4.34.0 and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib checkout, pass the path to the chapter file to:

```sh
lake env lean BlitzsteinHwangChapter09.lean
```

There are no proof placeholders or added axioms. The declaration audit uses Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
