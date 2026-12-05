# Mathematical Language, Sets, and Numbers in Lean 4

This directory formalizes definitions, theorems, and exercises from *Lenguaje matemático, conjuntos y números* (2010) by Miguel Delgado Pineda and María José Muñoz Bouzo. The files follow the book's chapter order and identify exercise results by number. Where a printed statement is false as written, the corresponding file records a correction or proves a counterexample.

## Chapter guide

| File | Topics |
| --- | --- |
| [Chapter 1](Chapter01.lean) | Propositional logic, truth values, connectives, and rules of inference |
| [Chapter 2](Chapter02.lean) | Sets, membership, inclusion, set operations, and indexed families |
| [Chapter 3](Chapter03.lean) | Relations, equivalence classes, quotient sets, functions, orders, and cardinality |
| [Chapter 4](Chapter04.lean) | Binary operations, groups, rings, ideals, fields, and homomorphisms |
| [Chapter 5](Chapter05.lean) | Natural numbers, induction, counting, the construction of the integers, and divisibility |
| [Chapter 6](Chapter06.lean) | Rational and real numbers, decimal expansions, completeness, intervals, and Dedekind cuts |
| [Chapter 7](Chapter07.lean) | Complex numbers, polar form, roots of unity, Gaussian integers, and polynomial factorization |
| [Chapter 8](Chapter08.lean) | The book's symbol list and alphabetical index, adapted as a Lean notation guide |

## Checking the files

Check each chapter as a standalone file with the toolchain indicated below.

### Chapters 1–2

From the root of this repository, use Lean 4.19.0. These files use the standard library.

```sh
lean +leanprover/lean4:v4.19.0 mathematical_language/Chapter01.lean
lean +leanprover/lean4:v4.19.0 mathematical_language/Chapter02.lean
```

### Chapters 3–8

Use a separate [Mathlib checkout at tag `v4.28.0`](https://github.com/leanprover-community/mathlib4/tree/v4.28.0) with its pinned Lean version. Run the following commands from that checkout, replacing `/path/to/mathematics` with the location of this repository.

```sh
lake exe cache get
lake env lean /path/to/mathematics/mathematical_language/Chapter03.lean
```

Use the same `lake env lean` command with `Chapter04.lean` through `Chapter08.lean` to check the remaining files.
