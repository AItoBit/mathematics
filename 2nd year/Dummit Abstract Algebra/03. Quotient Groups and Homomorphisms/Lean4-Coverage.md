# Chapter 3 — Quotient Groups and Homomorphisms

Selected results from *Abstract Algebra*, 3rd edition, by David S. Dummit and Richard M. Foote.

| Section | Formalized results |
| --- | --- |
| 3.1 | Homomorphism powers, left fibers, quotient operations, the coset relation, normality criteria and kernels |
| 3.2 | Lagrange, prime-order cyclicity, index-two normality, Cauchy, Sylow existence, and subgroup products (Propositions 13–14 and Corollary 15) |
| 3.3 | All four isomorphism theorems, the kernel criteria in Corollary 17, and relative index and normality under the subgroup correspondence |
| 3.4 | The prime-order result used in Proposition 21, via the stronger Cauchy theorem |
| 3.5 | Multiplicativity and surjectivity of sign, transpositions, parity of the number of even-length cycles, and alternating group cardinality |

Jordan–Hölder (Theorem 22), the subsequent classification and solvability discussions, and the exercises remain outside the module. Sections 3.1–3.2 use selected statements and omit some subsidiary formulations and examples.

The module contains 34 theorems and five definitions. Run `lake env lean /path/to/DummitFooteChapter03.lean` from Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435` with Lean 4.34.0. Auditing all 39 declarations with `#print axioms` reported only `propext`, `Classical.choice`, and `Quot.sound`.
