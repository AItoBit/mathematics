# Chapter 12. Classification of Surfaces

Lean 4 formalization of selected results from James R. Munkres, *Topology*,
second edition, Chapter 12.

| Section | Formalized results |
| --- | --- |
| §74 Fundamental groups of surfaces | Paired-edge quotient construction, compactness, path connectedness for a path-connected source, the quotient universal property, and the standard torus-type and projective-plane-type relator words |
| §75 Homology of surfaces | Abelianization of a quotient and of a presentation, integer coordinates for the orientable presentations, integer coordinates and an order-two factor for the nonorientable presentations, and separation of the presentation families |
| §76 Cutting and pasting | Homeomorphism of paired-edge quotients under reindexing |

The group calculations apply to the presentations defined in the file.
For the orientable presentation with genus parameter `n`, its abelianization
is free abelian of rank `2n`. For the nonorientable presentation with `n + 1`
crosscaps, it is the product of `ℤ^n` and `ℤ/2ℤ`.

The geometric computation identifying these presentations with surface
fundamental groups, general cutting and pasting, the classification theorem,
the triangulation reduction, and the exercises remain outside this formalization.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter12.lean`.
