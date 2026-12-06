# Chapter 4 — Change of Variables

*Analysis on Manifolds* by James R. Munkres.

[MunkresChapter04.lean](MunkresChapter04.lean) formalizes selected results
from §§16–20.

| Section | Coverage |
| --- | --- |
| §16 Partitions of Unity | Smooth functions positive exactly on an open set, and a smooth partition subordinate to an open cover of a closed set. |
| §17 Change of Variables | Oriented interval substitution, the Jacobian formula, and the corresponding integrability equivalence in the Bochner model. |
| §18 Reduction to the Primitive Case | Images of null sets under differentiable maps, the interior and frontier identities on a partial homeomorphism, and preservation of null frontiers for compact subsets. |
| §19 Proof of the Change of Variables Theorem | The integrability implications and formula follow from Mathlib's Jacobian theorem. |
| §20 Applications | Linear volume scaling including singular maps, parallelepiped volume relative to a reference basis, the determinant identity for orientation, orthogonal matrix products, and volume preservation by linear isometry equivalences. |

The file uses Bochner integration and Haar measure for the multidimensional
theorems. The bridge to Munkres's extended integral is separate. The exact
compactly supported partition construction, local factorization into
primitive diffeomorphisms, the full classification of Euclidean isometries,
and the exercises are outside this file.

## Verification

Checked with Lean `v4.34.0` and Mathlib commit
`5ed2965256430c3649e86755f9576b54eca72435`. Place the source in that Mathlib
checkout and run:

```sh
lake exe cache get
lake env lean MunkresChapter04.lean
```

The axiom audit found only standard Lean foundations.
