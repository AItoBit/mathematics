# Chapter 9 — Interval Estimation

Selected results from George Casella and Roger L. Berger, *Statistical Inference*,
2nd edition. The module contains 16 public theorems in `CasellaBerger.Chapter09`.

| Section | Lean coverage |
| --- | --- |
| 9.2.1 | Inversion between acceptance regions and confidence sets, with the equivalence between test level and coverage. |
| 9.2.2 | Exact coverage from a pivot with a common distribution. |
| 9.2.3 | Exact closed-band and interval coverage for continuous CDFs at interior probability levels, with both parameter monotonicity directions. Conservative finite-discrete coverage from the two inclusive tails, including an interval criterion that permits boundary-clamped endpoints. |
| 9.3.2 | The power-to-false-coverage comparison and Pratt's identity for expected size and expected interval length, including exclusion of the true parameter from the Lebesgue integral. |
| 9.3.3 | Minimum reference volume for a posterior density superlevel set at its attained posterior mass and a positive finite cutoff. |

The continuous endpoint results assume that the two endpoint equations have
solutions at the prescribed levels. The discrete interval result assumes the
two tail-exclusion implications. The probability integral transform follows the
same argument as the repository's Chapter 2 module, keeping this module
standalone.

Worked interval constructions, general shortest-pivot interval optimization,
and exercises remain outside this module. The HPD theorem takes the density
cutoff as given.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/CasellaChapter09.lean`. The theorem statements were
independently checked against the chapter. The `#print axioms` audit of all
16 public theorems found only the standard Lean foundations `propext`,
`Classical.choice`, and `Quot.sound`.
