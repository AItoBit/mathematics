# Chapter 3. Connectedness and Compactness

Lean 4 formalization of selected results from James R. Munkres, *Topology*,
second edition. The file follows the chapter's section numbering and reuses
Mathlib's definitions and proofs.

| Section | Formalized results |
| --- | --- |
| §23 Connected Spaces | Clopen characterization, unions with a common point, sets between a connected set and its closure, continuous images, and products |
| §24 Connected Subspaces of the Real Line | Order-connected subsets of linear continua, real closed intervals, the intermediate value theorem, and connectedness of path-connected sets |
| §25 Components and Local Connectedness | Maximal connected and path-connected components, local characterizations by openness of components, and equality of components under local path connectedness |
| §26 Compact Spaces | Open covers and the finite intersection property, closed subspaces, compact sets in Hausdorff spaces, point–compact set separation, continuous images, compact-to-Hausdorff homeomorphisms, products, the tube lemma, and nested intersections |
| §27 Compact Subspaces of the Real Line | Compact real intervals, Euclidean Heine–Borel, the extreme value theorem, the Lebesgue number lemma, and uniform continuity |
| §28 Limit Point Compactness | Accumulation points of infinite subsets and the metric equivalences with compactness and sequential compactness |
| §29 Local Compactness | Compact neighborhoods and existence and uniqueness of the one-point extension, with density in the noncompact case |

Mathlib separates preconnectedness from connectedness with a nonemptiness
condition. The clopen characterization uses `PreconnectedSpace` and applies
to the empty space as well. The Lebesgue number statement uses nonempty
subsets, avoiding a choice of covering index for an empty space and empty
cover. The chapter's long-line examples, uncountability results, exercises,
and supplementary material on nets are outside this formalization.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter03.lean`.
