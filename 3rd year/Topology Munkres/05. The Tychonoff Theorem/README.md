# Chapter 5. The Tychonoff Theorem

Lean 4 formalization of the main results of James R. Munkres, *Topology*,
second edition, §§37–38.

| Textbook result | Lean declaration |
| --- | --- |
| §37.1 Maximal extension of a family with the finite intersection property | `exists_maximal_fip` |
| §37.2 Finite intersections and membership in a maximal family | `maximal_fip_rules` |
| §37.3 Arbitrary products of compact spaces are compact | `tychonoff`, `compact_product_of_compact_sets` |
| §38.1 Compactification induced by an embedding into a compact Hausdorff space | `closure_compactification`, `closure_compactification_unique` |
| §38.2 Stone–Čech compactification and bounded real extensions | `stone_cech_compact_hausdorff`, `stone_cech_dense_embedding`, `stone_cech_bounded_real_extension` |
| §38.3 Uniqueness of continuous extensions into a Hausdorff space | `dense_extension_unique` |
| §38.4 Extension from real-valued functions to compact Hausdorff targets | `compact_target_extension_of_interval_extension` |
| §38.5 Uniqueness of the Stone–Čech compactification | `stone_cech_characterization` |

The product proof uses coordinatewise ultrafilter convergence. It covers
arbitrary index sets and compact factors without a Hausdorff assumption.
Mathlib constructs Stone–Čech using ultrafilters. Its canonical map is a
dense embedding for `T35Space`, the completely regular separation
convention used in the book. The compact-target extension proof needs only
extensions of functions with values in the real unit interval.

Examples and exercises are outside this formalization. The file was checked
with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter05.lean`.
