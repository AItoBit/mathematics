# Chapter 8. Baire Spaces and Dimension Theory

Lean 4 formalization of selected results from James R. Munkres, *Topology*,
second edition, Chapter 8, printed pp. 294–320.

| Section | Formalized results |
| --- | --- |
| §48 Baire Spaces | The dense-open and nowhere-dense formulations, the Baire category theorem for compact Hausdorff and complete metric spaces, the nested closed-set theorem, open subspaces, and density of continuity points of pointwise limits |
| §50 Introduction to Dimension Theory | Finite-cover covering dimension, monotonicity for closed subspaces, the dimension-zero bound for finite discrete spaces, and the clopen basis consequence for dimension-zero T1 spaces |

The dimension predicate uses finite indexed covers and counts indices in
the multiplicity bound. For compact spaces the file proves that the bound
also supplies a finite refinement of any open cover. The nested closed-set
theorem assumes bounded sets so that the real-valued diameter represents a
finite diameter.

The nowhere-differentiable approximation theorem (§49), the closed-union
dimension theorem, the Euclidean and manifold dimension and embedding
theorems, and the examples and exercises remain outside this formalization.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter08.lean`.
