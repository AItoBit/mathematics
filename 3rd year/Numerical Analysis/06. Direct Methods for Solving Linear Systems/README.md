# Chapter 6 — Direct Methods for Solving Linear Systems

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 6.1–6.2 | Row replacement, one nonzero-pivot elimination step, and invariance of the solution set under row permutations. |
| 6.3 | The real block system in Exercise 6.3.18(b) has unique solution (-6/5, 1, 3/5, -1). |
| 6.4–6.5 | Determinant invariance under row replacement, LU and pivoted-LU solve certificates, and exact reconstruction of the Exercise 6.5.5(a) matrix from its printed factors. The reconstructed matrix has determinant -36. |
| 6.6 | The exact LDLᵀ reconstruction from Exercise 6.6.3(a) and strict positivity of its quadratic form for nonzero rational triples. |

The proofs use exact arithmetic. Floating-point pivot selection, full factorization algorithms, and the remaining exercises are outside the module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All eleven theorems compile without proof placeholders or custom axioms.
