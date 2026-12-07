# Chapter 6. Metrization Theorems and Paracompactness

Lean 4 formalization of selected results from James R. Munkres, *Topology*,
second edition, §§39–42.

| Section | Formalized results |
| --- | --- |
| §39 Locally finite collections | Subfamilies, closures, closure of unions, and locally finite open refinements of covers of metrizable spaces |
| §40 Nagata–Smirnov metrization | Closed exhaustions of open sets, normality and the closed-set Gδ property, and the full metrization equivalence |
| §41 Paracompactness | Normality of paracompact Hausdorff spaces, closed subspaces, paracompactness of metrizable and regular Lindelöf spaces, the shrinking lemma, and subordinate partitions of unity |
| §42 Smirnov metrization | The full equivalence between metrizability and being paracompact, Hausdorff, and locally metrizable |

The Nagata–Smirnov proof groups locally finite families of separating
functions into uniform-metric spaces, then takes their countable product.
Smirnov's theorem uses locally finite open refinements of shrinking balls
from metrizable charts. Local metrizability uses open neighborhoods,
which is equivalent to the textbook's neighborhood convention by restriction
to an open subset. Mathlib's `T3Space` and `T4Space` include the separation
conditions used for regularity and normality.

The stand-alone zero-set lemma (40.2), Michael's four-way refinement
criterion (41.3), the positive minorant theorem (41.8), and chapter
examples and exercises are outside this formalization.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter06.lean`.
