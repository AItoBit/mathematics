# Chapter 4. Countability and Separation Axioms

Lean 4 formalization of selected results from James R. Munkres, *Topology*,
second edition. The file uses Mathlib's definitions and establishes the
countable cube embedding and the finite-dimensional manifold embedding in
addition to exposing the relevant library results.

| Section | Results |
| --- | --- |
| §30 Countability | First-countable sequential criteria, countable bases, countable subcovers, countable dense subsets, and inheritance by subspaces and countable products |
| §31 Separation | Neighborhood shrinking in regular and normal spaces, and inheritance of Hausdorffness and regularity |
| §32 Normal spaces | Normality of second-countable regular spaces, compact Hausdorff spaces, metric spaces, linearly ordered spaces with the order topology, and closed subspaces of normal spaces |
| §33 Urysohn lemma | Separation by a continuous real-valued function, rescaling to an interval, and complete regularity |
| §34 Urysohn metrization | Separating families and cube embeddings, the countable cube indexed by pairs of naturals, and metrization |
| §35 Tietze extension | Real-valued and closed-interval-valued extensions |
| §36 Embeddings of manifolds | Finite subordinate partitions of unity and embeddings of compact Hausdorff topological manifolds into a positive finite-dimensional real coordinate space |

Mathlib's `T3Space`, `T4Space`, and `T35Space` encode the point-separation
conventions for regular, normal, and completely regular spaces used here.
The manifold proof uses closed chart shrinks, Tietze extensions, and
Urysohn marker functions. Its manifold hypothesis requires topological charts.
The exercises, counterexamples, and some
converse statements are outside the coverage of this file.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter04.lean`.
