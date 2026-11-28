# Spivak's *Calculus* in Lean 4

This directory contains an ongoing formalization of Michael Spivak's *Calculus* in Lean 4 and Mathlib. It follows the book's chapter and exercise numbering so you can read the text alongside the formal definitions, examples, and proofs.

## Available chapters

| Chapter | Topics | Lean source |
| --- | --- | --- |
| 1. Basic Properties of Numbers | Field and order properties, absolute value, and inequalities | [Chapter01.lean](Chapter01.lean) |
| 2. Numbers of Various Sorts | Induction, finite sums, binomial coefficients, irrationality, and classical inequalities | [Chapter02.lean](Chapter02.lean) |
| 3. Functions | Domains and composition, Lagrange interpolation, inverse functions, and ordered pairs | [Chapter03.lean](Chapter03.lean) |

## Checking the proofs

The files were checked with **Lean 4.28.0** and **Mathlib v4.28.0**. From a Mathlib checkout at that version, run the following commands with the path to your local clone of this repository.

```sh
lake exe cache get
lake env lean /path/to/mathematics/calculus/Chapter01.lean
lake env lean /path/to/mathematics/calculus/Chapter02.lean
lake env lean /path/to/mathematics/calculus/Chapter03.lean
```

The published chapters contain no `sorry` placeholders and introduce no new axioms. Where a printed statement needs a clarification or correction, the corresponding Lean file documents it.
