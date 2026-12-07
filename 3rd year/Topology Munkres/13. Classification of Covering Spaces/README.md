# Chapter 13. Classification of Covering Spaces

Lean 4 formalization of selected results from James R. Munkres, *Topology*,
second edition, Chapter 13.

| Section | Formalized results |
| --- | --- |
| §79 Equivalence of covering spaces | The two-way lifting criterion, uniqueness of lifts, injectivity of the induced fundamental-group map, closed lifts and the induced subgroup, and the pointed-cover equivalence criterion |
| §80 The universal covering space | Pointed uniqueness of a universal cover, the unique continuous lift from a universal cover to another cover, and semilocal simple connectivity as a necessary condition |
| §81 Covering transformations | Deck evaluation, the deck group of a universal cover, orbit-space identification for a fiber-transitive deck action, and covering projections for orbit quotients |
| §82 Existence of covering spaces | The necessary condition for universal-cover existence and the quotient projection by a subgroup of deck transformations of an existing cover |

The deck-group isomorphism uses inversion to account for Mathlib's
endomorphism multiplication convention. The continuous lift in §80 is
proved as a map over the base. Its covering-map conclusion, classification
of unpointed covers by conjugacy, the general normalizer-quotient formula,
construction of universal covers and realization of all subgroups over
the base remain outside this formalization, as do the exercises.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter13.lean`.
