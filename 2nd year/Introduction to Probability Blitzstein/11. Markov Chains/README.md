# Chapter 11 · Markov Chains

Lean 4 formalization of selected results from *Introduction to Probability* by Joseph K. Blitzstein and Jessica Hwang.

| Source | Lean coverage |
| --- | --- |
| §11.1 | Homogeneous Markov property in joint-probability form, stochastic matrix powers, Chapman–Kolmogorov, the marginal law, and the rainy–sunny example |
| §11.2 | Recurrence on a positive-mass starting event, irreducibility, periods, and aperiodicity at a state with a self-loop |
| §11.3 | Stationary marginals, existence by Cesàro averaging, strict positivity under irreducibility, and uniqueness for irreducible chains |
| §11.4 | Detailed balance implies stationarity, and doubly stochastic chains have a uniform stationary distribution |

The geometric return count, recurrence of all states in an irreducible chain, general convergence to stationarity, the mean return-time formula, PageRank, and the remaining applications, simulations, and exercises are outside the module.

## Verification

Use Lean 4.34.0 and Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib checkout, run `lake env lean /path/to/BlitzsteinHwangChapter11.lean`.

The chapter contains no proof placeholders or added axioms. The declaration audit uses Lean's standard foundations `propext`, `Classical.choice`, and `Quot.sound`.
