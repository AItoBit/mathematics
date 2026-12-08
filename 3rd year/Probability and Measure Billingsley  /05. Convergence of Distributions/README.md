# Chapter 5. Convergence of Distributions

Selected Lean 4 results from Patrick Billingsley, *Probability and Measure*,
third edition, Chapter 5, printed pp. 327–399.

| Section | Lean coverage |
| --- | --- |
| §25. Weak convergence | The CDF criterion in both directions, Portmanteau criteria, the almost-everywhere continuous mapping theorem, probability and distribution convergence, Slutsky's theorem, tightness implying subsequence existence, and the lower bound for the first absolute moment under weak convergence. |
| §26. Characteristic functions | Uniqueness of the law, the Riemann–Lebesgue decay theorem for densities, normalization and the norm bound, and both directions of Lévy's continuity theorem. |
| §27. The central limit theorem | The IID scalar CLT, including standardization to variance one when the variance is positive. |
| §28. Infinitely divisible distributions | Convolution of Gaussian laws and explicit Gaussian convolution roots at every positive integer order. |
| §29. Limit theorems in Euclidean space | The Portmanteau, mapping, tight-subsequence, and characteristic-function results specialize to Euclidean space. Cramér–Wold and the IID multivariate CLT are stated on finite-dimensional Euclidean spaces. |
| §30. The method of moments | The derivatives of the moment-generating function at zero equal the moments under exponential integrability near zero. |

Skorohod representation, Helly selection, the remaining expectation convergence
criteria, characteristic-function inversion, the triangular-array and mixing
CLTs, the general infinitely divisible representation, and the full method
of moments remain outside this formalization.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. Run
`lake env lean /path/to/BillingsleyChapter05.lean` from that Mathlib checkout.
