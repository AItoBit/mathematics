# Chapter 9 · An Introduction to Elliptic Functions

Selected results from Chapter 9 of *Complex Analysis* by Elias M. Stein and Rami Shakarchi, formalized in Lean 4 with Mathlib.

| Source | Lean coverage |
| --- | --- |
| §1.1, Proposition 1.1 and Theorem 1.2 | Lattice coordinates, unique reduction to a half-open fundamental parallelogram, and constancy of entire doubly periodic functions |
| §1.2, Lemma 1.5 and Theorem 1.6 | Absolute and locally uniform convergence of the Weierstrass series, termwise differentiation, periodicity, parity, double poles of ℘, and triple poles of ℘′ |
| §1.2 and §2.1 | Vanishing of ℘′ at half-periods, the Laurent expansion with even powers, and the cubic equation with coefficients 60E₄ and 140E₆ |
| §2.1, Theorem 2.1 | Identification of the raw lattice sums with the book's normalization, absolute convergence and holomorphicity, odd-weight vanishing, and the full modular transformation law |
| §2.2, Lemma 2.4 through Corollary 2.6 | Lipschitz summation, the divisor-sum Fourier expansion, and the weight-two iterated sum with its change under reversal of the summation order |

Pole assertions are expressed using meromorphic order. The coefficient-form cubic equation is stated away from the period lattice. At weight two, the Lean summation filters retain the order of the iterated limits.

The general pole and zero counts, the factorization by the three half-period values, rational generation by ℘ and ℘′, and the exercises and problems remain outside this formalization.

## Verification

Use Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout, run `lake env lean /path/to/SteinShakarchiChapter09.lean`.
