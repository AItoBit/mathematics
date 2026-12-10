# Chapter 7 — Iterative Techniques in Matrix Algebra

Selected results from the ninth-edition *Numerical Analysis* instructor's solutions manual by Richard L. Burden and J. Douglas Faires.

| Section | Lean coverage |
| --- | --- |
| 7.1–7.2 | Matrix row-sum bound and the two exact eigenpairs in Exercise 7.2.1(a), using the matrix reconstructed from those eigenpairs. |
| 7.3 | Geometric error bound for a linear error recurrence and Jacobi row contraction under strict diagonal dominance. In Exercise 7.3.10 the printed Jacobi matrix cubes to zero, while the Gauss–Seidel matrix has eigenvalue 2. |
| 7.4 | The SOR coordinate update equals Gauss–Seidel at weight one, and its scalar energy factor is positive for weights between zero and two. |
| 7.5–7.6 | Exact inverse-residual identity and conjugate-gradient line-search orthogonality with a nonzero denominator. |

Full convergence theorems, floating-point effects, preconditioning, and the remaining exercises are outside this module.

Checked with Lean v4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All ten theorems compile without proof placeholders or custom axioms.
