# Chapter 7 — Stokes' Theorem

*Analysis on Manifolds* by James R. Munkres.

[MunkresChapter07.lean](MunkresChapter07.lean) formalizes selected results
from §§33–38 using Mathlib.

| Section | Coverage |
| --- | --- |
| §33 Integrating Forms over Parametrized-Manifolds | Signed change of parameters and integrability equivalence for the top-degree chart coefficient in the Bochner model. |
| §34 Orientable Manifolds | Determinant sign criteria for frame orientations. |
| §§35–36 Integrating Forms and Geometric Interpretation | Linearity of chart integrals and the determinant formula for evaluation of a top-degree alternating form. |
| §37 The Generalized Stokes' Theorem | Signed box boundary integral, equality with the integral of the top-degree coefficient of the exterior derivative, a single-lower-face specialization, and the oriented interval formula. |
| §38 Applications to Vector Analysis | The rectangle form of Green's theorem, divergence on a box, and the gradient theorem along a parametrized path. |

In `stokes_box`, the coordinate omitted from a face is indexed from zero.
The upper face has coefficient sign `(-1)^i`, and the lower face has the
opposite sign. The proof identifies the top-degree coefficient of the
exterior derivative with a coordinate divergence and then applies
Mathlib's box divergence theorem.

The file does not construct a global integral of forms on oriented manifolds
or the induced orientation of an embedded boundary. Theorem 37.2 on an
arbitrary compact oriented manifold, its global divergence and curl
consequences, and the exercises are outside the completed coverage.

## Verification

Checked with Lean `v4.34.0` and Mathlib commit
`5ed2965256430c3649e86755f9576b54eca72435`. Place the source in that checkout and run:

```sh
lake exe cache get
lake env lean MunkresChapter07.lean
```

The axiom audit found only standard Lean foundations.
