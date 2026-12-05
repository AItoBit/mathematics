# Spivak's *Calculus* in Lean 4

This directory contains an ongoing formalization of Michael Spivak's *Calculus* in Lean 4 and Mathlib. It follows the book's chapter and exercise numbering so you can read the text alongside the formal definitions, examples, and proofs.

## Available chapters

| Chapter | Topics | Lean source |
| --- | --- | --- |
| 1. Basic Properties of Numbers | Field and order properties, absolute value, and inequalities | [Chapter01.lean](Chapter01.lean) |
| 2. Numbers of Various Sorts | Induction, finite sums, binomial coefficients, irrationality, and classical inequalities | [Chapter02.lean](Chapter02.lean) |
| 3. Functions | Domains and composition, Lagrange interpolation, inverse functions, and ordered pairs | [Chapter03.lean](Chapter03.lean) |

| 4. Graphs | Intervals, lines, circles, ellipse equivalence, vectors, conic sections, and polar coordinates | [Chapter04.lean](Chapter04.lean) |

| 5. Limits | Epsilon–delta limits, algebraic laws, squeeze theorem, one-sided and infinite limits, oscillation, polynomial ratios | [Chapter05.lean](Chapter05.lean) |

| 6. Continuous Functions | Algebra of continuity, composition, extensions, one-sided continuity, Thomae's function, removable discontinuities | [Chapter06.lean](Chapter06.lean) |

| 7. Three Hard Theorems | IVT, extreme values, roots and polynomial ranges, Darboux functions, horizontal chords, exact fiber cardinalities | [Chapter07.lean](Chapter07.lean) |

| 8. Least Upper Bounds | Suprema, infima, bisection, completeness, and uniform continuity | [Chapter08.lean](Chapter08.lean) |
| 9. Derivatives | Difference quotients, tangent lines, derivative rules, higher derivatives, and nondifferentiability | [Chapter09.lean](Chapter09.lean) |

| 10. Differentiation | Differentiation rules, Schwarzian, Leibniz formula, Hermite interpolation, reciprocal powers, oscillatory derivatives | [Chapter10.lean](Chapter10.lean) |

Chapter 10 is kernel-checked with 130 theorem declarations. The nine principal rules and all 33 exercise groups are represented. Exercise 9 has inconsistent printed real-domain conditions; Exercise 24 is stated with degree at most 2n−1, not exact degree. Some existence-of-higher-derivative statements use stronger Mathlib smoothness hypotheses and some results use library theorems rather than the prescribed textbook proof strategy. Independent source-fidelity auditing is pending.

Chapter 9 is kernel-checked with 92 theorem declarations. The principal theorem and all 30 numbered exercise groups are represented, with the notation-only exercises covered by the corresponding mathematical identities. The formalization does not reproduce every diagram or every prescribed proof strategy; an independent source-fidelity audit is pending.

Chapter 8 is a checked partial formalization with 104 theorem declarations; some polygon-area, explicit limsup/liminf, and uniform-continuity examples remain incomplete.

Chapter 7 is kernel-checked with 125 theorem declarations. All eleven principal theorems and all twenty exercise groups are represented by proved results, including the general odd/even exact-fiber classification in Exercise 20. The positive-degree assumptions in the polynomial range and power-perturbation results are explicit. Independent source-fidelity audit is pending.

Chapter 6 is kernel-checked with 86 theorem declarations. All three principal theorems and exercises 1 and 3–16 are represented by proofs; Exercise 2 includes the six floor-function classifications on their ordinary domains and the first two decimal digit classifications. The remaining four decimal-expansion continuity classifications are defined but not fully solved.

Chapter 5 is kernel-checked with 153 theorem declarations. It covers the core limit theory and most numbered exercises, but is not exhaustive: full decimal-function and floor-composition classifications, the Thomae example, and the necessity argument of Exercise 23(c) remain incomplete. Some quantitative exercises use existential witnesses rather than an explicit closed-form delta.

Chapter 4 includes the main chapter and all three appendices. It is a checked partial formalization: graph sketch exercises use exact loci, but not every requested geometric characterization is proved. In particular, the hyperbola equivalence is a statement only, and some geometric tangency and symmetry arguments remain.

## Checking the proofs

The files were checked with **Lean 4.28.0** and **Mathlib v4.28.0**. From a Mathlib checkout at that version, run the following commands with the path to your local clone of this repository.

```sh
lake exe cache get
lake env lean /path/to/mathematics/calculus/Chapter01.lean
lake env lean /path/to/mathematics/calculus/Chapter02.lean
lake env lean /path/to/mathematics/calculus/Chapter03.lean
lake env lean /path/to/mathematics/calculus/Chapter04.lean
lake env lean /path/to/mathematics/calculus/Chapter05.lean
lake env lean /path/to/mathematics/calculus/Chapter06.lean
lake env lean /path/to/mathematics/calculus/Chapter07.lean
lake env lean /path/to/mathematics/calculus/Chapter08.lean
lake env lean /path/to/mathematics/calculus/Chapter09.lean
lake env lean /path/to/mathematics/calculus/Chapter10.lean
```

The published chapters contain no `sorry` placeholders and introduce no new axioms. Where a printed statement needs a clarification or correction, the corresponding Lean file documents it.
