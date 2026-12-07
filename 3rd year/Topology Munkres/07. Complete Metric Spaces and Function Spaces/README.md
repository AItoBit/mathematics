# Chapter 7. Complete Metric Spaces and Function Spaces

Lean 4 formalization of selected results from James R. Munkres, *Topology*,
second edition, §§43–47.

| Section | Formalized results |
| --- | --- |
| §43 Complete metric spaces | Cauchy sequences, Euclidean and maximum metrics, completely metrizable countable products, dense isometric completion and extension, completeness in uniform convergence, and closedness of continuous and bounded function classes |
| §44 A space-filling curve | A continuous surjection from the closed unit interval onto the unit square |
| §45 Compactness in metric spaces | Compactness versus completeness and total boundedness, finite ball covers, sequential compactness, and classical Ascoli for Euclidean targets |
| §46 Pointwise and compact convergence | Pointwise convergence, implications between the three convergence notions, compactly generated continuity, the compact-open characterization and completeness, evaluation, and the exponential law |
| §47 Ascoli's theorem | Relative compactness under equicontinuity and pointwise relative compactness, and the converse on locally compact domains |

The Peano curve proof uses a Cantor-set surjection onto the square and
extends its two coordinates to the interval via the Tietze theorem.
The general Ascoli proof takes the closure in the product topology before
returning to compact convergence.

The intermediate total-boundedness lemmas of §45, the discrete-domain
equality of convergence topologies, and chapter examples and exercises
are outside this file.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter07.lean`.
