# Chapter 6 — The Laplace Transform

Selected results from *Elementary Differential Equations and Boundary Value Problems*,
11th edition, by William E. Boyce, Richard C. DiPrima, and Douglas B. Meade
(printed pages 241–280). The module `BoyceChapter06.lean` uses the namespace
`Boyce.Chapter06`.

| Sections | Lean coverage |
| --- | --- |
| 6.1–6.2 | Exponential-order integrability, convergence of finite truncations, linearity, transforms of constants and exponentials, first and second derivative formulas, and the transformed second-order initial-value equation. |
| 6.3–6.4 | Step transform, frequency shift, and the causal time-delay formula used for discontinuous inputs. |
| 6.5 | Transform of a unit point mass, represented by a Dirac measure. |
| 6.6 | One-sided convolution theorem under absolute integrability of the weighted inputs. |

The derivative formulas assume absolute integrability of the weighted derivatives.
They do not cover merely conditionally convergent improper transforms. Inversion and
uniqueness, the impulse approximation by shrinking rectangles, the worked
discontinuous-forcing solutions, and the exercise sets remain outside the module.

## Verification

Use Lean `v4.37.0-rc2` with Mathlib at
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the pinned Mathlib project run
`lake env lean /path/to/BoyceChapter06.lean`.
