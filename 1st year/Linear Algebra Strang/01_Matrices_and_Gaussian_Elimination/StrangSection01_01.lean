import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.Basic

/-!
# Strang §1.1 — Introduction

Gilbert Strang, *Linear Algebra and Its Applications*, fourth edition, §1.1,
pp. 1–4. The file follows the opening system, its determinant calculation,
the displayed LU factorization, and the singular variants in Figure 1.1.
The last section contains original exercises with solutions.
-/

namespace Strang.Section01_01

open Matrix
open scoped Matrix

/-- Equations (1)–(3): one row subtraction and back substitution. -/
theorem elimination (x y : ℝ) :
    (x + 2 * y = 3 ∧ 4 * x + 5 * y = 6) ↔ x = -1 ∧ y = 2 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have reduced : -3 * y = -6 := by linarith only [h₁, h₂]
    have hy : y = 2 := by linarith only [reduced]
    exact ⟨by linarith only [h₁, hy], hy⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The two-by-two Cramer formulas, with a nonzero determinant. -/
theorem cramer_coordinates (a b c d p q x y : ℝ)
    (hdet : a * d - b * c ≠ 0)
    (h₁ : a * x + b * y = p) (h₂ : c * x + d * y = q) :
    x = (p * d - b * q) / (a * d - b * c) ∧
    y = (a * q - p * c) / (a * d - b * c) := by
  constructor
  · apply (eq_div_iff hdet).2
    linear_combination d * h₁ - b * h₂
  · apply (eq_div_iff hdet).2
    linear_combination a * h₂ - c * h₁

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ

def coefficients : Mat2 := !![1, 2; 4, 5]
def lower : Mat2 := !![1, 0; 4, 1]
def upper : Mat2 := !![1, 2; 0, -3]
def eliminate : Mat2 := !![1, 0; -4, 1]

/-- Equations (4)–(5), evaluated with the actual Mathlib determinant. -/
theorem determinant_ratios :
    let replaceFirst : Mat2 := !![3, 2; 6, 5]
    let replaceSecond : Mat2 := !![1, 3; 4, 6]
    coefficients.det = -3 ∧
    replaceFirst.det / coefficients.det = -1 ∧
    replaceSecond.det / coefficients.det = 2 := by
  norm_num [Matrix.det_fin_two, coefficients]

/-- The elimination matrix acts on the coefficients and right-hand side together. -/
theorem elimination_matrix :
    eliminate * coefficients = upper ∧
    eliminate *ᵥ ![3, 6] = ![3, -6] := by
  decide +kernel

/-- Equation (6), including the triangular shape and unit diagonal of L. -/
theorem lu_factorization :
    lower * upper = coefficients ∧
    lower 0 1 = 0 ∧ lower 0 0 = 1 ∧ lower 1 1 = 1 ∧ upper 1 0 = 0 := by
  decide +kernel

/-- A certificate for the inverse of the coefficient matrix. -/
theorem inverse_certificate :
    let inv : Mat2 := !![-5 / 3, 2 / 3; 4 / 3, -1 / 3]
    coefficients * inv = 1 ∧ inv * coefficients = 1 := by
  decide +kernel

/-- Figure 1.1 with a variable second right-hand side. -/
theorem singular_family (x y r : ℝ) :
    (x + 2 * y = 3 ∧ 4 * x + 8 * y = r) ↔ r = 12 ∧ x = 3 - 2 * y := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hr, hx⟩
    exact ⟨by linarith, by linarith⟩

/-- The parallel lines in Figure 1.1 have no common point. -/
theorem parallel_lines :
    ¬ ∃ x y : ℝ, x + 2 * y = 3 ∧ 4 * x + 8 * y = 6 := by
  rintro ⟨x, y, h⟩
  have impossible := ((singular_family x y 6).mp h).1
  norm_num at impossible

/-- Every real parameter gives a solution when the second equation is redundant. -/
theorem coincident_lines (t : ℝ) :
    (3 - 2 * t) + 2 * t = 3 ∧ 4 * (3 - 2 * t) + 8 * t = 12 :=
  (singular_family _ _ _).mpr ⟨rfl, rfl⟩

theorem solution_parameter_injective :
    Function.Injective (fun t : ℝ => (3 - 2 * t, t)) := by
  intro s t h
  exact congrArg Prod.snd h

/-- Number of trailing coefficient updates in dense forward elimination.
After the first pivot of an (n+1)-by-(n+1) system there are n² trailing
entries to update, followed by the updates in the remaining n-by-n system. -/
def trailingUpdates : ℕ → ℕ
  | 0 => 0
  | n + 1 => n ^ 2 + trailingUpdates n

/-- Exact count for the multiplication-subtraction pairs used on trailing
coefficients. The formula does not count pivot divisions or RHS updates. -/
theorem trailingUpdates_formula (n : ℕ) :
    6 * trailingUpdates (n + 1) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [trailingUpdates, Nat.mul_add, ih]
    ring1

section Exercises

/-- Exercise 1. Change both right-hand sides and solve the same nonsingular system. -/
theorem new_right_hand_side (x y : ℝ) :
    (x + 2 * y = 7 ∧ 4 * x + 5 * y = 16) ↔ x = -1 ∧ y = 4 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Exercise 2. Recover L by undoing the elimination operation on the identity. -/
theorem undo_elimination : eliminate * lower = 1 ∧ lower * eliminate = 1 := by
  decide +kernel

/-- Exercise 3. Classify consistency as the second right-hand side varies. -/
theorem singular_consistency (r : ℝ) :
    (∃ x y : ℝ, x + 2 * y = 3 ∧ 4 * x + 8 * y = r) ↔ r = 12 := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ((singular_family x y r).mp h).1
  · rintro rfl
    exact ⟨3 - 2 * 0, 0, coincident_lines 0⟩

end Exercises

end Strang.Section01_01
