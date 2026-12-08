# Chapter 1. Probability

Selected results from Patrick Billingsley, *Probability and Measure*, third
edition, Chapter 1, printed pp. 1–157.

| Section | Lean coverage |
| --- | --- |
| §1. Borel's normal number theorem | The Bernoulli digit-frequency theorem gives the probabilistic step for an independent fair digit sequence. The dyadic digit map on Lebesgue space remains to be formalized. |
| §2. Probability measures | Continuity from below and above, countable subadditivity, and the length formula for subintervals of the unit interval with its restricted Lebesgue probability measure. |
| §3. Existence and extension | Theorem 3.1 gives existence and uniqueness of the probability extension of a premeasure on a field of sets. A set ring containing the universe represents the field. Theorem 3.2 gives the π–λ theorem. |
| §4. Denumerable probabilities | Independence extends from π-systems to their generated σ-algebras. Both Borel–Cantelli lemmas and the tail zero–one law are stated for Mathlib's filter limsup. |
| §5. Simple random variables | Almost-sure convergence implies convergence in probability. Independent variables with prescribed laws exist. Bounded almost-sure convergence gives convergence of expectations, and Chebyshev's inequality controls deviations. The prescribed-law theorem does not assert pointwise finite range. |
| §6. The law of large numbers | Strong and weak laws for identically distributed independent integrable real variables, the Bernoulli frequency example, and uniform Bernstein approximation. |
| §7. Gambling systems | The fair gambler's-ruin success formula follows from the boundary recurrence. Deriving the recurrence from hitting events and analyzing biased play remain pending. |
| §8. Markov chains | Powers of a finite stochastic matrix and the finite-state Chapman–Kolmogorov identity. Path-law construction, recurrence, and convergence to stationarity remain pending. |
| §9. Large deviations and the law of the iterated logarithm | The exponential moment upper-tail bound. The exact large-deviation limit and the iterated-logarithm theorem remain pending. |

The proofs reuse Mathlib for standard measure-theoretic and probabilistic
results. The chapter includes no new axioms or placeholder proofs.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib checkout,
run `lake env lean /path/to/BillingsleyChapter01.lean`.
