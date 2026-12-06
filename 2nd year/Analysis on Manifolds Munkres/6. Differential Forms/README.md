# Chapter 6 — Differential Forms

*Analysis on Manifolds* by James R. Munkres.

[MunkresChapter06.lean](MunkresChapter06.lean) formalizes selected results from
§§26–32.

| Section | Coverage |
| --- | --- |
| §26 Tensors | Tensor addition, basis extensionality, and tensor product evaluation on two blocks of slots. |
| §27 Alternating Tensors | Vanishing on repeated arguments, the permutation sign rule, basis extensionality on distinct tuples, and linear pullback. |
| §28 Wedge Products | The normalized shuffle wedge, bilinearity, and compatibility with linear pullback. |
| §29 Differential Forms | The chain rule on subsets and smoothness of linear combinations of forms. |
| §30 The Differential Operator | Exterior differentiation of 0-forms, additivity, homogeneity, the alternating sum formula, and the identity `d² = 0` for C² forms. |
| §31 Differential Operators | The correspondence between the differential of a scalar field and its gradient. |
| §32 Pullbacks | Additivity, reverse-order composition, pullback of coordinate covectors, and commutation with the exterior derivative, also in the within-set formulation. |

The wedge is constructed for algebraic alternating maps. Exterior differentiation
uses Mathlib's continuous alternating maps. The file does not supply the full
wedge algebra and smooth wedge-product theory, the graded Leibniz and uniqueness
claims for exterior differentiation, the coordinate curl and divergence diagrams,
or the Jacobian-minor pullback expansion. Exercises are outside this file.

## Verification

Checked with Lean `v4.34.0` and Mathlib commit
`5ed2965256430c3649e86755f9576b54eca72435`. Place the source in that checkout and run:

```sh
lake exe cache get
lake env lean MunkresChapter06.lean
```

The axiom audit found only standard Lean foundations.
