# Chapter 20 — Simulation

Selected formalizations from Hillier and Lieberman's *Introduction to Operations Research*.

| Section | Lean coverage |
| --- | --- |
| 20.1 | The fixed-time queue trace in Table 20.1 and the first two completed services and first three arrivals from the next-event example in Table 20.2. General FCFS timing lemmas verify service-start constraints and waiting time. |
| 20.3 | The mixed congruential recurrence stays below its modulus, and the Table 20.4 example first returns to its seed after eight steps. Midpoint scaling places each output inside its interval and reproduces Table 20.5 exactly. |
| 20.4 | The exponential inverse transform produces a nonnegative value and inverts the CDF for a positive rate and an input in [0, 1). |

The queue examples use the printed thresholds and event times as exact inputs. The module covers deterministic trace replay and pointwise CDF inversion. Statistical quality of pseudorandom sequences, distributional correctness for random inputs, full simulation studies, spreadsheets, and exercises remain outside its scope.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All nine theorems compile without proof placeholders or custom axioms. The dependency audit reports only `propext`, `Classical.choice`, and `Quot.sound` where used.
