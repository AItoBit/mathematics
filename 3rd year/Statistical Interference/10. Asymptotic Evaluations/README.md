# Chapter 10 — Asymptotic Evaluations

Selected results from George Casella and Roger L. Berger, *Statistical Inference*,
2nd edition. The module contains 12 public theorems in
`CasellaBerger.Chapter10`.

| Section | Lean coverage |
| --- | --- |
| 10.1 | The variance-plus-squared-bias identity, pointwise consistency from vanishing variance and bias for varying observation spaces, consistency under affine perturbations on a common space, and the asymptotic relative efficiency comparison. |
| 10.2 | Exact change in the sample mean after one observation is replaced, and the clipping and central-region properties of the Huber score. |
| 10.3.1 | The scalar likelihood-ratio reduction from a Gaussian limit, multiplicative information consistency, and a vanishing quadratic remainder. The standard-normal square is identified with the defining pushforward for the one-degree-of-freedom chi-square law. |
| 10.4.1 | Studentization, continuity-set probability convergence, and pointwise Wald coverage with a positive consistent relative scale and a Gaussian cutoff. |

The likelihood-ratio reduction takes the quadratic approximation as a
hypothesis. The Wald limit is the Gaussian central probability at the selected
cutoff. It equals the nominal coverage when that cutoff is calibrated
accordingly. General MLE regularity theory, the composite Wilks theorem,
robust estimator asymptotic distributions, and exercises remain outside the
module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/CasellaChapter10.lean`. The theorem statements were
independently checked against the chapter. The dependency audit
(`#print axioms`) found only `propext`, `Classical.choice`, and `Quot.sound`.
