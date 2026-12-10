# Chapter 8 — Approximation Theory

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 8.1 | The two normal equations certify global optimality for finite affine least squares. |
| 8.2 | The first nonconstant shifted Gram–Schmidt polynomial is orthogonal to the constant polynomial on [0,1]. |
| 8.3 | The cubic Chebyshev polynomial satisfies the cosine identity, vanishes at the three stated interpolation nodes, and is bounded by one on [-1,1]. |
| 8.4 | Exact Padé coefficient matching for the [1/1] approximation to exp(2x) and [2/3] approximation to exp(x). |
| 8.5–8.6 | Sine–cosine orthogonality on symmetric intervals, exact samples of Exercise 8.6.1(d), and the DFT polynomial-evaluation identity. |

The module covers these selected statements. General minimax approximation, FFT correctness and complexity, and the remaining exercises are outside its scope.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All eleven theorems compile without proof placeholders or custom axioms.
