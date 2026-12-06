# Chapter 17 — Introduction to Homological Algebra and Group Cohomology

Lean 4 formalization of selected results from David S. Dummit and Richard M. Foote's *Abstract Algebra*, third edition. The module contains 30 declarations in `DummitFoote.Chapter17` built on Mathlib.

| Section | Coverage |
| --- | --- |
| 17.1 Homological algebra | Maps on cohomology, connecting maps and degreewise exactness, lifts of maps to projective resolutions, additive Ext–Hom equivalence in degree zero, positive Ext vanishing for projective first arguments, covariant and contravariant Ext exactness, and the Ext class of a short exact sequence. For modules over a commutative ring, Tor in degree zero is tensor product and positive Tor vanishes for a projective argument in the resolved variable. |
| 17.2 Group cohomology | Ext and projective resolution descriptions, invariants in degree zero, degreewise exactness, dimension shifting, Shapiro's lemma for coinduction, and even and odd cohomology of finite cyclic groups. |
| 17.3 Crossed homomorphisms and first cohomology | The zero-class criterion, the trivial-action isomorphism with homomorphisms, and Hilbert 90 in cohomological and cyclic norm-one forms. |
| 17.4 Group extensions, factor sets, and second cohomology | The degree-two zero-class criterion, the multiplication defect of a section, split extensions as semidirect products, and the complement-existence statement of Schur–Zassenhaus. |

Coverage is partial. Outstanding topics include Tor balance and its long exact sequence, classification of module extensions by Ext¹, transfer and finite-group order annihilation, the conjugacy classification of complements by H¹, the classification of group extensions by H², crossed products and the Brauer group, and exercises. The Hilbert 90 declarations here use fields in universe zero.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From the configured Mathlib project with the module in its root, run:

```sh
lake env lean DummitFooteChapter17.lean
```

The module compiled without warnings. The axiom audit of all 30 declarations found only `propext`, `Classical.choice`, and `Quot.sound`. An independent source review checked the selected statements and identified the coverage gaps.
