# Chapter 2 — Differentiation

*Analysis on Manifolds* by James R. Munkres.

[MunkresChapter02.lean](MunkresChapter02.lean) formalizes selected results
from all five sections using Mathlib's Fréchet derivative.

| Section | Coverage |
| --- | --- |
| §5 Derivative | Directional derivatives, continuity from a derivative, coordinate partial derivatives, and the componentwise derivative criterion. |
| §6 Continuously Differentiable Functions | The scalar mean-value theorem and symmetry of the second derivative. |
| §7 Chain Rule | The chain rule on subsets, smooth composition, the mean-value identity along a segment, and the derivative identity for a local left inverse. |
| §8 Inverse Function Theorem | The local lower Lipschitz bound, a local inverse of the same smoothness at the base point, and open neighborhoods with a C¹ inverse throughout the target. |
| §9 Implicit Function Theorem | The derivative identity along an implicit graph, local smooth solvability, uniqueness near the base point, and the derivative formula. |

The invertibility assumptions are expressed using continuous linear maps
and equivalences. This file leaves out the proof from continuous partial
derivatives in Theorem 6.2, the global inverse theorem in Theorem 8.2, the
whole-neighborhood uniqueness argument for Theorem 9.2, and the exercises.

## Verification

Checked with Lean `v4.34.0` and Mathlib commit
`5ed2965256430c3649e86755f9576b54eca72435`. In a checkout of that version of
Mathlib, copy the Lean file into the checkout and run:

```sh
lake exe cache get
lake env lean MunkresChapter02.lean
```

The proofs contain no placeholders or custom axioms. The axiom audit
found only Lean's standard foundations.
