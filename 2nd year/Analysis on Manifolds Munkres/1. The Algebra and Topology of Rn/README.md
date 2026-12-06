# Chapter 1 — The Algebra and Topology of ℝⁿ

*Analysis on Manifolds* by James R. Munkres.

[MunkresChapter01.lean](MunkresChapter01.lean) contains selected formal results
from all four sections. The proofs use Mathlib's definitions and libraries.

| Section | Coverage |
| --- | --- |
| §1 Review of Linear Algebra | Basis cardinality, the dimension bound for subspaces, the entrywise matrix product estimate, the unique linear extension from a basis, and rank invariance under transpose and reversible row operations. |
| §2 Matrix Inversion and Determinants | One-sided and two-sided inverses, rank constraints for rectangular inverses, elementary determinant identities, Cramer's rule, the adjugate formula, and Laplace expansion. |
| §3 Review of Topology | Open and closed sets, the subspace topology, closure and limit points, restriction and composition, coordinate continuity, punctured limits, and arithmetic of real limits. |
| §4 Compact and Connected Subspaces | Compact intervals and rectangles, Heine–Borel, extrema, uniform neighborhoods and continuity, connected images, and the intermediate-value property. |

The source uses the finite function type `Fin n → ℝ` with Mathlib's sup metric
for Heine–Borel. The entrywise matrix estimate is stated for arbitrary upper
bounds on the absolute values of the entries. This file does not include the
full exercise sets, an explicit Gauss–Jordan reduction trace, the uniqueness
argument for the determinant from the reduction rules, or a comparison of
the Euclidean and sup metrics.

## Verification

The file was checked with Lean `v4.34.0` and Mathlib commit
`5ed2965256430c3649e86755f9576b54eca72435`. From a checkout of that version
of Mathlib, copy the Lean file into the checkout and run:

```sh
lake exe cache get
lake env lean MunkresChapter01.lean
```

The proofs contain no placeholders or custom axioms. The audited declarations
use only the standard Lean foundations `propext`, `Classical.choice`, and
`Quot.sound`.
