# Chapter 2. Topological Spaces and Continuous Functions

Lean 4 formalization of selected definitions and results from James R. Munkres,
*Topology*, second edition, Chapter 2.

| Sections | Coverage in `MunkresTopologyChapter02.lean` |
| --- | --- |
| §§12–16 | Cofinite topology, bases and subbases, order topology, finite products, and subspaces |
| §§17–18 | Closure, separation, continuity, homeomorphisms, and pasting |
| §19 | Product and box topologies, their comparison, and coordinatewise closure |
| §§20–21 | Bounded metrics, the weighted product metric, topology comparisons on real sequences, and sequential convergence |
| §22 | Quotient maps, the continuity criterion, descent and factorization, and restrictions with open or closed saturated preimages |

For the weighted product metric on real sequences, Lean indexes coordinates
from zero. Coordinate `n` has weight `1 / (n + 1)`. The file also proves that
the box, uniform, and product topologies on real sequences are strictly ordered.

The lower-limit and K-topology examples, the full product-of-subspaces
comparison for box topologies, and the exercise set remain outside this coverage.

The file was checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout, run
`lake env lean /path/to/MunkresTopologyChapter02.lean`.
