# Chapter 4 · The Fourier Transform

Selected Lean 4 results from Chapter 4 of *Complex Analysis* by Elias M. Stein and Rami Shakarchi.

| Section | Lean coverage |
| --- | --- |
| §1 | Horizontal strips and the strip class, moderate decrease on the real axis, and integrability |
| §2 | The uniform Fourier bound, inversion and Poisson summation assuming moderate decrease of the function and its transform, and the half-line Laplace integral |
| §3 | Holomorphic strip extension under weighted integrability, the forward Paley–Wiener implication with an exponential-type bound, and the quadrant Phragmén–Lindelöf estimate |

The contour-shift deduction of exponential decay from strip membership, the reverse Paley–Wiener implication, the upper-half-plane equivalence, and the exercises remain outside the module.

## Verification

Use Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that checkout, run `lake env lean /path/to/SteinShakarchiChapter04.lean`.
