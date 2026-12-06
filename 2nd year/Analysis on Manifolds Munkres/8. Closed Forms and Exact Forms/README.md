# Chapter 8 — Closed Forms and Exact Forms

*Analysis on Manifolds* by James R. Munkres.

[MunkresChapter08.lean](MunkresChapter08.lean) formalizes selected results
from §§39–40 using Mathlib's exterior derivative and curve integral.

| Topic | Coverage |
| --- | --- |
| Differentiation under the integral | A dominated interval-integral derivative rule related to Theorem 39.1. |
| Closed and exact forms | Smooth exact forms on open sets are closed, and closedness of a one-form implies symmetry of the derivative of its covector field. |
| Poincaré lemma | A closed smooth one-form on an open star-convex set has a smooth scalar primitive (the degree-one case of Theorem 39.3). |
| Uniqueness of primitives | Scalar primitives differ by a constant on preconnected open sets (the scalar case of Theorem 39.4). |
| Degree zero on punctured spaces | Constancy in dimension greater than one, and a unique jump coefficient modulo constants on the punctured real line. |

For the star-convex result, integrate along the segment from a fixed center
to the variable endpoint. Near each endpoint, the convex hull of the center
and a small ball stays inside the domain. Mathlib's convex-set segment lemma
then gives the derivative there. In degree zero, constants are treated as
exact in accordance with the book's reduced convention.

The general homotopy operator, higher-degree Poincaré lemma, Mayer–Vietoris
step, higher-degree punctured-space groups, and sphere-period criterion
remain outside this file. The punctured-line result uses unique
representatives modulo constants rather than a bundled cohomology quotient.

## Verification

Checked with Lean `v4.34.0` and Mathlib commit
`5ed2965256430c3649e86755f9576b54eca72435`. Place the source in that checkout
and run:

```sh
lake exe cache get
lake env lean MunkresChapter08.lean
```

The axiom audit found only standard Lean foundations.
