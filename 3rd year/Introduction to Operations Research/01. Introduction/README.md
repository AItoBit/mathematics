# Chapter 1 — Introduction

Lean 4 companion to Frederick S. Hillier and Gerald J. Lieberman,
*Introduction to Operations Research*, 9th edition.

Section 1.2 describes searching for an optimum of a model and allowing multiple
optimal decisions. This module makes that discussion precise for a nonempty
finite feasible set and a linearly ordered objective. It proves existence,
upper-bound certification, equality of optimal values, preservation of
optimality under ties, and monotonicity under feasibility-set inclusion.

The delivery-budget example is inspired by the logistics discussion in §1.3.
Its four plans and numerical values are invented. Two plans tie at budget 7,
and express service attains the upper bound at budget 9. The certificates
apply to these model inputs. Empirical model validation and the chapter's
article-reading exercises are outside the module.

## Verification

Use Lean `v4.37.0-rc2` and Mathlib commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. From that Mathlib project run
`lake env lean /path/to/HillierChapter01.lean`. All nine theorem statements
were independently reviewed. The axiom audit found only `propext`,
`Classical.choice`, and `Quot.sound`.
