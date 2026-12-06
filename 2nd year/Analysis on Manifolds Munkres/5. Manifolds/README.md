# Chapter 5 — Manifolds

*Analysis on Manifolds* by James R. Munkres.

[MunkresChapter05.lean](MunkresChapter05.lean) proves selected results from
§§21–25.

| Section | Coverage |
| --- | --- |
| §21 The Volume of a Parallelopiped | Gram volume, positivity for independent vectors, vanishing for dependent vectors, orthonormal normalization, and invariance under linear isometries. |
| §22 The Volume of a Parametrized-Manifold | Change of frame for the Gram matrix and its induced volume scaling. |
| §23 Manifolds in Euclidean Space | Smoothness within a set from local extensions, uniqueness of the derivative on domains with unique derivatives, and the topological chart restriction step. |
| §24 The Boundary of a Manifold | Chartwise intrinsic boundary classification, closedness, the interior–boundary partition, interval endpoints, and analytic sphere and tangent-space results. |
| §25 Integrating a Scalar Function over a Manifold | Linearity of a weighted integral in a single parametrization and its reparametrization given the density transformation. |

Mathlib's abstract manifold charts are used for the boundary statements.
The smoothness result for local extensions yields `ContDiffOn`. It does not
construct a single ambient extension. The module does not construct embedded
boundary or regular superlevel-set charts, prove the boundary of the closed
ball is the sphere, or glue the weighted integrals into a global surface
integral. Exercises are outside this file.

## Verification

Checked with Lean `v4.34.0` and Mathlib commit
`5ed2965256430c3649e86755f9576b54eca72435`. Place the source in that Mathlib
checkout and run:

```sh
lake exe cache get
lake env lean MunkresChapter05.lean
```

The axiom audit found only standard Lean foundations.
