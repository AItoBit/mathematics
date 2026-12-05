# Geometry: Euclid and Beyond in Lean 4

This directory formalizes selected definitions, propositions, and proofs from Robin Hartshorne’s *Geometry: Euclid and Beyond* using Lean 4 and Mathlib. The files follow the book’s section numbering. Many use Cartesian coordinates or isolate the algebraic step of a geometric argument.

## Contents

| Sections | Directory | Topics |
| --- | --- | --- |
| 1–5 | [Euclid’s Geometry](Euclids%20Geometry/) | Selected propositions from Euclid’s *Elements* |
| 6–12 | [Hilbert’s Axioms](Hilberts%20Axioms/) | Incidence, order, and congruence |
| 13–18 | [Geometry over Fields](Geometry%20over%20Fields/) | Cartesian planes and coordinate geometry over fields |
| 19–21 | [Segment Arithmetic](Segment%20Arithmetic/) | Addition and multiplication of segments, and related coordinate identities |
| 22–27 | [Area](Area/) | Area, dissection, circle squaring, and volume |
| 28–32 | [Construction Problems and Field Extensions](Construction%20Problems%20and%20Field%20Extensions/) | Classical construction problems, Gauss periods, marked rulers, and field extensions |
| 33–43 | [Non-Euclidean Geometry](Non-Euclidean%20Geometry/) | Angular defect, circular inversion, the Poincaré model, and hyperbolic trigonometry |
| 44–47 | [Polyhedra](Polyhedra/) | Platonic-solid counts, Euler and Cauchy counting arguments, and symmetry groups |

## Checking a section

Open a file such as `Polyhedra/HartshorneSection44.lean` in a Lean project with Mathlib. The validation environment used Lean 4.28.0 and Mathlib revision `8f9d9cf`. From the root of that Mathlib project, check a file with:

```sh
lake env lean "/path/to/mathematics/Geometry: Euclid and Beyond   Robin Hartshorne/Polyhedra/HartshorneSection44.lean"
```

Each file’s opening comment describes its scope. The directory is a companion to the book and covers selected results from each section. For arguments formalized in coordinates, the Lean statements specify the hypotheses on the model or on the algebraic data.
