# Chapter 2. Measure

Lean 4 formalization of selected results from Patrick Billingsley,
*Probability and Measure*, third edition, Chapter 2, printed pp. 158–198.

| Section | Lean coverage |
| --- | --- |
| §10. General measures | Trace of a generated σ-algebra, continuity from above and below, countable subadditivity, countability of disjoint positive-measure sets, and uniqueness from a generating π-system with a countable finite-measure cover. |
| §11. Outer measure | Carathéodory restriction, extension of premeasures and semiring contents, and approximation in symmetric difference by a finite disjoint family of semiring sets for finite measures. |
| §12. Measures in Euclidean space | Lebesgue translation invariance, measurability and determinant scaling of nonsingular linear images, rectangle volumes, open and closed approximation, compact inner regularity, and the existence and uniqueness of one-dimensional Stieltjes measures. |
| §13. Measurable functions and mappings | Generator and coordinate criteria, composition, continuous mappings, pointwise limits and convergence loci, extended-real extrema, sign-preserving monotone simple-function approximation, and pushforward on measurable sets. |
| §14. Distribution functions | Existence and uniqueness of the law of a Stieltjes CDF, equivalence of continuity at a point and zero mass there, and CDF convergence at continuity points under weak convergence. |

The general σ-finite semiring approximation theorem (11.4), the
multidimensional Stieltjes construction (12.5), the converse CDF convergence
criterion, and the convergence-of-types and extremal-distribution theorems
(14.2 and 14.3) remain outside this formalization.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. Run
`lake env lean /path/to/BillingsleyChapter02.lean` from that Mathlib checkout.
The proofs use no placeholders or new axioms.
