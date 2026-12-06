# Chapter 5 — Continuous Random Variables

Lean 4 formalization of selected results from Joseph K. Blitzstein and Jessica Hwang's *Introduction to Probability*. The module contains 24 declarations in `BlitzsteinHwang.Chapter05`.

| Section | Coverage |
| --- | --- |
| 5.1 | Density normalization, event and CDF formulas, and continuous LOTUS for a measurable density finite almost everywhere. Signed integrals use Mathlib's Bochner convention and agree with ordinary expectations under integrability. |
| 5.2 | Uniform interval law, its density and piecewise CDF, and its mean. |
| 5.3 | Inverse-transform sampling and the probability integral transform with explicit measurable quantile and almost-everywhere inverse hypotheses. |
| 5.4 | Gaussian density and CDF formulas, mean and variance, affine transformation of the standard normal, and CDF standardization for positive scale. |
| 5.5 | Exponential density, CDF, mean, survival, and memorylessness for strict survival events. |
| 5.6 | Poisson-to-waiting-time survival formula under the zero-count event identity. |

Coverage is partial. Remaining topics include uniform variance, deriving the quantile hypotheses from the chapter's assumptions, the numerical Gaussian coverage rule, exponential variance and the converse memorylessness characterization, the full Poisson process development, ranking and records, simulations, and exercises.

## Verification

Use Lean 4.34.0 with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435`. From that Mathlib project with the module in its root, run:

```sh
lake env lean BlitzsteinHwangChapter05.lean
```

Lean checked all 24 declarations without warnings. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. An independent review checked the principal statements against the chapter.
