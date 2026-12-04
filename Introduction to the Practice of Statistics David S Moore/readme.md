# Introduction to the Practice of Statistics in Lean 4

This directory contains Lean 4 and Mathlib formalizations based on the sixth edition of *Introduction to the Practice of Statistics* by David S. Moore, George P. McCabe, and Bruce A. Craig. Each module develops selected definitions, proofs, and worked examples. Chapters 15–17 also include solutions to selected numbered exercises.

## Chapter index

| Chapter | Topic | Lean file |
| --- | --- | --- |
| 00 | Preliminaries | [Chapter00.lean](Chapter00.lean) |
| 01 | Looking at Data—Distributions | [Chapter01.lean](Chapter01.lean) |
| 02 | Looking at Data—Relationships | [Chapter02.lean](Chapter02.lean) |
| 03 | Producing Data | [Chapter03.lean](Chapter03.lean) |
| 04 | Probability: The Study of Randomness | [Chapter04.lean](Chapter04.lean) |
| 05 | Sampling Distributions | [Chapter05.lean](Chapter05.lean) |
| 06 | Introduction to Inference | [Chapter06.lean](Chapter06.lean) |
| 07 | Inference for Distributions | [Chapter07.lean](Chapter07.lean) |
| 08 | Inference for Proportions | [Chapter08.lean](Chapter08.lean) |
| 09 | Analysis of Two-Way Tables | [Chapter09.lean](Chapter09.lean) |
| 10 | Inference for Regression | [Chapter10.lean](Chapter10.lean) |
| 11 | Multiple Regression | [Chapter11.lean](Chapter11.lean) |
| 12 | One-Way Analysis of Variance | [Chapter12.lean](Chapter12.lean) |
| 13 | Two-Way Analysis of Variance | [Chapter13.lean](Chapter13.lean) |
| 14 | Logistic Regression | [Chapter14.lean](Chapter14.lean) |
| 15 | Nonparametric Tests | [Chapter15.lean](Chapter15.lean) |
| 16 | Bootstrap Methods and Permutation Tests | [Chapter16.lean](Chapter16.lean) |
| 17 | Statistics for Quality Control and Capability | [Chapter17.lean](Chapter17.lean) |

## Checking a module

The modules were checked with Lean **4.28.0** and Mathlib at revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. From a compatible Mathlib checkout, run:

```bash
lake env lean "/path/to/mathematics/Introduction to the Practice of Statistics David S Moore/Chapter17.lean"
```

Replace the absolute path and chapter number as needed. The modules contain no `sorry` placeholders or added axioms. Proofs can depend on Lean's standard foundations, including `propext`, `Classical.choice`, and `Quot.sound`.

## Scope

The modules cover selected material from each chapter. Several inference modules take tabulated critical values or reference-law assumptions as inputs. Exact finite calculations, such as the rank and permutation tails in Chapters 15 and 16, are checked directly.
