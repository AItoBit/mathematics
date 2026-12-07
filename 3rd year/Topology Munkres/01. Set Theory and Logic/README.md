# Chapter 1 · Set Theory and Logic

Selected results from Chapter 1 of James R. Munkres's *Topology*, second edition, formalized in Lean 4 using Mathlib.

| Sections | Lean coverage |
| --- | --- |
| §§1–5 | Set identities, images and preimages, left and right inverses, equivalence classes, well-ordering and induction on the naturals, least upper bounds, and Cartesian products |
| §§6–7 | Cardinality of proper finite subsets, finite and countable characterizations by maps, countable unions and finite products, uncountability of binary sequences, Cantor's theorem, and Schröder–Bernstein |
| §§8–9 | Least-unused enumeration of an infinite subset of the naturals, recursion using all earlier values, choice functions, and equivalences between infinitude, a natural-number embedding, and a bijection with a proper subset |
| §§10–11 | Finite linear orders as initial segments, well-ordering, the first uncountable ordinal and its countable subsets, transfinite induction, the Hausdorff maximum principle, Zorn's lemma, and the Kuratowski and Tukey lemmas |
| Supplementary exercises | General well-founded recursion with uniqueness |

`Fin n` and `ℕ` give zero-based versions of the book's finite and infinite positive-integer sections. The chapter uses standard Lean foundations, including classical choice where needed.

Most exercises, the separate finite-approximation lemmas for recursive enumeration, and the supplementary proofs of equivalence between the choice and maximality principles are outside this formalization.

## Verification

Use Lean 4.37.0-rc2 and Mathlib commit `4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699`. From that checkout, run `lake env lean /path/to/MunkresTopologyChapter01.lean`.
