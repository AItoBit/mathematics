# Chapter 14. Applications to Group Theory

Selected results from Chapter 14 of James R. Munkres, *Topology*, second edition.

| Source | Lean 4 coverage |
| --- | --- |
| §83, Theorem 83.4 | `covering_arc_component` proves that each path component of the inverse image of an arc projects homeomorphically onto that arc. The underlying proof works for any simply connected, locally path-connected subspace. |
| §84, trees and maximal trees | `extend_to_spanning_tree`, `spanning_tree_exists`, and `tree_unique_paths` give combinatorial statements for Mathlib simple graphs. |
| §85, Theorem 85.1 | `subgroup_of_free_is_free` proves Nielsen–Schreier for arbitrary free groups and subgroups. It uses Mathlib's action-groupoid and spanning-tree proof. |
| §85, Lemma 85.2 | `tree_edge_count` and `complementary_edge_count` prove the finite graph edge counts behind the Euler characteristic argument. |
| §85, counting step of Theorem 85.3 | `complementary_edge_count_of_scaled_counts` derives the complementary-edge count from the edge and vertex scaling identities. |
| §85, finite-index consequences | `finite_index_subgroup_is_finitely_generated` and `finite_index_subgroup_rank_bound` record finite generation and the bound `rank(H) ≤ [G : H] * rank(G)`. |
| §85, Exercise 2 | `first_generator_has_infinite_index` proves the claim for a free group on two generators. Mathlib encodes infinite subgroup index by zero. |

The topological linear-graph structure of a covering total space, the
compact-subgraph and normality results of §83, and the topological
fundamental-group basis theorem of §84 remain to be formalized here.
The edge count does not establish the fundamental-group rank in Lemma 85.2.
The exact finite-index formula `rank(H) = 1 + k * n` of Theorem 85.3
for index `k` and ambient rank `n + 1` also remains pending.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter14.lean`.
