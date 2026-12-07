# Chapter 7 · The Zeta Function and Prime Number Theorem

Selected results from Chapter 7 of *Complex Analysis* by Elias M. Stein and Rami Shakarchi, formalized in Lean 4 using Mathlib.

| Source | Lean coverage |
| --- | --- |
| §1 | Euler product, classification of zeros outside the strip, nonvanishing on the line Re(s) = 1 away from the pole, the coefficient Dirichlet series for the logarithm, and the three-point inequality |
| §2, equation (5) | Negative logarithmic derivative as the von Mangoldt Dirichlet series |
| §2, Propositions 2.1 and 2.2 | Reduction from prime counting to Chebyshev's ψ, and reduction from ψ to the integrated ψ₁ via monotone secants |
| Chapter's main theorem | Unconditional prime number theorem π(x) ∼ x/log(x), using Mathlib's Wiener–Ikehara theorem to obtain ψ(x) ∼ x |
| §3, Exercise 3(a) | Möbius Dirichlet series for the reciprocal of zeta |

The prime/exponent double sum in Lemma 1.3, the reciprocal growth bound in Proposition 1.6, the contour-integral steps in Propositions 2.3 and Lemma 2.4 and the subsequent contour-shift argument, and the remaining exercises and problems are outside this formalization.

## Verification

Use Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that checkout run `lake env lean /path/to/SteinShakarchiChapter07.lean`.
