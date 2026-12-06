# Chapter 3 — Integration

*Analysis on Manifolds* by James R. Munkres.

[MunkresChapter03.lean](MunkresChapter03.lean) formalizes selected results from
§§10–15. The rectangle results use Mathlib's tagged Riemann integral on
nondegenerate boxes. The evaluation and set-integral results specify the
Mathlib integral used in each statement.

| Section | Formalized coverage |
| --- | --- |
| §10 The Integral over a Rectangle | Tagged-sum Cauchy criterion, constants, uniqueness, linearity, and subdivision additivity. |
| §11 Existence of the Integral | Null subsets and countable unions, Riemann integrability of continuous functions, and the sufficient direction of the a.e.-continuity criterion for bounded functions. |
| §12 Evaluation of the Integral | The interval antiderivative formula and the Bochner version of the Fubini equality for product sets. |
| §13 The Integral over a Bounded Set | Bochner integral identities for zero extension, linearity, and comparison. |
| §14 Rectifiable Sets | A null frontier implies Riemann integrability of the indicator on a box. |
| §15 Improper Integrals | Bochner absolute-integrability criterion on an a.e. cover and convergence along increasing measurable exhaustions. |

The file does not establish equivalence with the chapter's Darboux definitions,
necessity in the Riemann discontinuity criterion, the full rectifiability
and simple-region results, or existence of the compact rectifiable exhaustion
from Lemma 15.1. The Bochner versions do not by themselves establish the
full Riemann or extended-integral statements. Exercises are outside this file.

## Verification

Checked with Lean `v4.34.0` and Mathlib commit
`5ed2965256430c3649e86755f9576b54eca72435`. Place the source in that Mathlib
checkout and run:

```sh
lake exe cache get
lake env lean MunkresChapter03.lean
```

The proofs use Mathlib and the standard Lean foundations.
