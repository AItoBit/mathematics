import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.Basic

/-!
# Strang §1.3 — An Example of Gaussian Elimination

Gilbert Strang, *Linear Algebra and Its Applications*, fourth edition.
The augmented matrices use exact rational arithmetic. The equation
equivalences describe the same row operations over the reals.
-/

namespace Strang.Section01_03

open Matrix
open scoped Matrix

abbrev Aug3 := Matrix (Fin 3) (Fin 4) ℚ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

def original : Aug3 := !![2, 1, 1, 5; 4, -6, 0, -2; -2, 7, 2, 9]
def afterFirstPivot : Aug3 := !![2, 1, 1, 5; 0, -8, -2, -12; 0, 8, 3, 14]
def triangular : Aug3 := !![2, 1, 1, 5; 0, -8, -2, -12; 0, 0, 1, 2]

/-- First subtract twice row one from row two and add row one to row three.
Then add the new row two to row three. Both stages act on the RHS column. -/
theorem augmented_steps :
    (!![1, 0, 0; -2, 1, 0; 1, 0, 1] : Mat3) * original = afterFirstPivot ∧
    (!![1, 0, 0; 0, 1, 0; 0, 1, 1] : Mat3) * afterFirstPivot = triangular := by
  decide +kernel

theorem forward_elimination (u v w : ℝ) :
    (2*u + v + w = 5 ∧ 4*u - 6*v = -2 ∧ -2*u + 7*v + 2*w = 9) ↔
      (2*u + v + w = 5 ∧ -8*v - 2*w = -12 ∧ w = 2) := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have h₂' : -8*v - 2*w = -12 := by linear_combination h₂ - 2*h₁
    have h₃' : 8*v + 3*w = 14 := by linear_combination h₃ + h₁
    exact ⟨h₁,h₂',by linear_combination h₂' + h₃'⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,by linarith,by linarith⟩

theorem back_substitution (u v w : ℝ) :
    (2*u + v + w = 5 ∧ 4*u - 6*v = -2 ∧ -2*u + 7*v + 2*w = 9) ↔
      (u = 1 ∧ v = 1 ∧ w = 2) := by
  rw [forward_elimination]
  constructor
  · rintro ⟨h₁,h₂,hw⟩
    have hv : v = 1 := by linarith only [h₂, hw]
    exact ⟨by linarith only [h₁, hv, hw], hv, hw⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

/-- Example 1: the zero second pivot is repaired by swapping rows two and three. -/
theorem pivot_rescue :
    let A : Mat3 := !![1, 1, 1; 2, 2, 5; 4, 6, 8]
    let E : Mat3 := !![1, 0, 0; -2, 1, 0; -4, 0, 1]
    let P : Mat3 := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
    P * (E * A) = !![1, 1, 1; 0, 2, 4; 0, 0, 3] := by
  decide +kernel

/-- Example 2 after the first pivot. Consistent data leave one free variable. -/
theorem singular_reduced (p q r u v w : ℝ) :
    (u + v + w = p ∧ 3*w = q ∧ 4*w = r) ↔
      (3*r = 4*q ∧ w = q / 3 ∧ u = p - v - q / 3) := by
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

/-- One division and n trailing updates per target row in a stage of size n+1. -/
def forwardCost : ℕ → ℕ
  | 0 => 0
  | n + 1 => n * (n + 1) + forwardCost n

/-- The textbook count (n³ − n)/3, written without truncated subtraction. -/
theorem forward_cost_formula (n : ℕ) : 3 * forwardCost n + n = n^3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      3 * forwardCost (n+1) + (n+1) =
          (3 * forwardCost n + n) + (3*n*(n+1) + 1) := by
            rw [forwardCost]
            ring1
      _ = (n+1)^3 := by rw [ih]; ring1

def rhsForwardCost : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + rhsForwardCost n

def backCost : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) + backCost n

theorem rhs_cost_formula (n : ℕ) : rhsForwardCost n + backCost n = n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      rhsForwardCost (n+1) + backCost (n+1) =
          (rhsForwardCost n + backCost n) + (2*n + 1) := by
            rw [rhsForwardCost, backCost]
            ring1
      _ = (n+1)^2 := by rw [ih]; ring1

section Exercises

/-- Exercises 1–2: the multiplier is 5, and the pivots are independent of the RHS. -/
theorem exercise01_02 (f g x y : ℝ) :
    (2*x + 3*y = f ∧ 10*x + 9*y = g) ↔
      (2*x + 3*y = f ∧ -6*y = g - 5*f) := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by linarith⟩

theorem exercise02_solutions (x y : ℝ) :
    ((2*x + 3*y = 1 ∧ 10*x + 9*y = 11) ↔ x = 2 ∧ y = -1) ∧
    ((2*x + 3*y = 4 ∧ 10*x + 9*y = 44) ↔ x = 8 ∧ y = -4) := by
  constructor <;> constructor <;> rintro ⟨h₁,h₂⟩ <;>
    exact ⟨by linarith,by linarith⟩

/-- Exercise 4: elimination over an arbitrary field with a nonzero first pivot. -/
theorem exercise04 {K : Type*} [Field K] (a b c d f g x y : K) (ha : a ≠ 0) :
    (a*x + b*y = f ∧ c*x + d*y = g) ↔
      (a*x + b*y = f ∧ (d - (c/a)*b)*y = g - (c/a)*f) := by
  have hc : (c/a)*a = c := div_mul_cancel₀ _ ha
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,?_⟩
    linear_combination h₂ - (c/a)*h₁ + x*hc
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,?_⟩
    linear_combination h₂ + (c/a)*h₁ - x*hc

theorem exercise04_missing_pivot {K : Type*} [Field K] (a b c d : K) (ha : a ≠ 0) :
    d - (c/a)*b = 0 ↔ a*d = b*c := by
  rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff ha]
  simp only [mul_comm d a, mul_comm c b]

/-- Exercises 5 and 9: consistency and the complete family for each RHS. -/
theorem exercise05 (x y g : ℝ) :
    (3*x + 2*y = 10 ∧ 6*x + 4*y = g) ↔ g = 20 ∧ x = (10 - 2*y)/3 := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

theorem exercise09 (x y p q : ℝ) :
    (3*x - 2*y = p ∧ 6*x - 4*y = q) ↔ q = 2*p ∧ x = (p + 2*y)/3 := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

/-- Exercise 10: subtract twice row one from row two, then add twice
the new row two to row three. The resulting pivots are 2, 1, and 8. -/
theorem exercise10_triangular :
    (!![1, 0, 0; -2, 1, 0; -4, 2, 1] : Mat3) *
      (!![2, 3, 1, 8; 4, 7, 5, 20; 0, -2, 2, 0] : Aug3) =
      !![2, 3, 1, 8; 0, 1, 3, 4; 0, 0, 8, 8] := by
  decide +kernel

theorem exercise10_solution (x y z : ℝ) :
    (2*x + 3*y + z = 8 ∧ 4*x + 7*y + 5*z = 20 ∧ -2*y + 2*z = 0) ↔
      x = 2 ∧ y = 1 ∧ z = 1 := by
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;>
    exact ⟨by linarith,by linarith,by linarith⟩

/-- Exercise 18: two distinct solutions give a third;
the reflection 2y−x gives a point distinct from both. -/
theorem exercise18 {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (x y : n → ℝ) (hx : A *ᵥ x = b) (hy : A *ᵥ y = b) (hne : x ≠ y) :
    ∃ z : n → ℝ, A *ᵥ z = b ∧ z ≠ x ∧ z ≠ y := by
  refine ⟨y + y - x, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_add, hx, hy, add_sub_cancel_right]
  · intro h
    apply hne
    funext i
    have hi := congrFun h i
    change y i + y i - x i = x i at hi
    linarith
  · intro h
    apply hne
    funext i
    have hi := congrFun h i
    change y i + y i - x i = y i at hi
    linarith

end Exercises
end Strang.Section01_03
