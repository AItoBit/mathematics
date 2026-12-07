# Chapter 9. The Fundamental Group

Lean 4 formalization of selected results from James R. Munkres, *Topology*,
second edition, Chapter 9.

| Section | Formalized results |
| --- | --- |
| §§51–52 | Path homotopy, concatenation and its laws up to homotopy, change of basepoint, and null-homotopic loops in simply connected spaces |
| §§53–54 | The circle covering, discrete fibers, unique path and homotopy lifting, lifted endpoints, and the circle fundamental group and winding number |
| §55 | Induced homomorphisms and retractions, no retraction of the disk onto the circle, and Brouwer's fixed-point theorem for the disk |
| §56 | Existence of a root for each complex polynomial of positive degree |
| §58 | Fundamental-group invariance under homotopy equivalence |
| §60 | Fundamental groups of products and the torus |

Mathlib uses the categorical endomorphism convention for group
multiplication, so `a * b` follows the path for `b` and then the path
for `a`. The path-concatenation statements use the textbook order.
The fundamental theorem of algebra uses Mathlib's Liouville proof.

The Borsuk–Ulam theorem and polygonal bisection (§57), the union theorem
(§59), the remaining surface calculations, and the exercises are outside
the coverage of this file.

Checked with Lean `4.37.0-rc2` and Mathlib commit
`4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that Mathlib checkout,
run `lake env lean /path/to/MunkresTopologyChapter09.lean`.
