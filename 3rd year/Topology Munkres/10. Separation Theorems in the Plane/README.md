# Chapter 10. Separation Theorems in the Plane

Lean 4 formalization of selected results from James R. Munkres, *Topology*,
second edition, Chapter 10. The plane is represented by `ℂ`.

| Section | Formalized results |
| --- | --- |
| §61 Jordan separation | Path connectedness of the exterior of a disk and uniqueness of the unbounded component of the complement of a compact planar set |
| §§65–66 Winding number | Radial homotopy equivalence of the punctured plane and circle, the lift formula, free-loop homotopy invariance, constancy along paths off a loop, and vanishing in the unbounded complementary component |
| §66 Cauchy integral formula | The round-circle specialization, with and without the normalization factor |

The general Jordan separation and curve theorems, invariance of domain,
graph non-embeddability, the bounded-component winding-number calculation for
arbitrary simple curves, the general contour formula, and the exercises
remain outside this formalization.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter10.lean`.
