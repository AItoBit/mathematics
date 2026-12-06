# Chapter 16 — Artinian Rings, Discrete Valuation Rings, and Dedekind Domains

Lean 4 formalization of selected results from David S. Dummit and Richard M. Foote's *Abstract Algebra*, third edition. The module contains 38 declarations in `DummitFoote.Chapter16`, built on Mathlib.

| Section | Coverage |
| --- | --- |
| 16.1 Artinian rings | Jacobson radical unit criterion, nilradical containment, Nakayama's lemma, well-foundedness of ideals, the Noetherian and dimension criterion, finiteness of maximal ideals, and product decompositions of Artinian rings and their reduced quotients |
| 16.2 Discrete valuation rings | Equivalent local algebra criteria for a DVR, uniformizers, normal forms in the ring and fraction field, order on ideals, valuation identities, and cotangent dimension |
| 16.3 Dedekind domains | Invertibility of nonzero fractional ideals, the local DVR criterion, PIDs and number-field integers, prime-ideal factorization, the Chinese remainder theorem, two generators for ideals, the class-number-one criterion when the class group is finite, primary torsion decomposition, and projectivity of finitely generated torsion-free modules |

Coverage is partial. The module leaves open the geometric results about affine curves, the general height-one localization result for normal Noetherian domains, the equivalence of invertibility and projectivity of fractional ideals over general domains, the full Steinitz and cyclic-factor classification of finitely generated modules, and exercises.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From the configured Mathlib project with the module in its root, run:

```sh
lake env lean DummitFooteChapter16.lean
```

The module compiled without warnings. The axiom audit of all 38 declarations found only `propext`, `Classical.choice`, and `Quot.sound`. An independent review compared the principal statements with the source chapter.
