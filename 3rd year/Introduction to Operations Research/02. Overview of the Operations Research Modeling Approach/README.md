# Chapter 2 — Overview of the Operations Research Modeling Approach

Lean 4 companion to Hillier and Lieberman, *Introduction to Operations Research*,
9th edition. The chapter describes a modeling workflow. This module develops
11 theorems that make selected mathematical aspects of that workflow precise.

| Section | Lean coverage |
| --- | --- |
| 2.2 | Decision feasibility, maximization, objective shifts, and certificates from nonnegative resource multipliers. |
| 2.3 | Objective-gap certificates, minimum performance targets, budget relaxation, slack under constraint perturbations, and a 2ε objective-error guarantee on a common feasible set. |
| 2.4 | A worst-error certificate on the observations actually checked. |

The production example uses invented coefficients and allows real decisions.
The certified optimum (5, 3) achieves 21 and is also feasible if nonnegativity
is imposed. The error certificate is an arithmetic check and leaves empirical
model validation, the reported case studies, and reading exercises outside the
module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/HillierChapter02.lean`. The statements were independently
reviewed. The dependency audit found only `propext`, `Classical.choice`, and
`Quot.sound`.
