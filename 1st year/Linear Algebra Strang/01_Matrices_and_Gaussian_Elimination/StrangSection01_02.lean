import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strang §1.2 — The Geometry of Linear Equations

Gilbert Strang, *Linear Algebra and Its Applications*, fourth edition.
The row picture is expressed as simultaneous equations over the reals.
The column picture uses matrix - vector multiplication. The exercise numbers
refer to Problem Set 1.2.
-/

namespace Strang.Section01_02

open Matrix
open scoped Matrix

/-- Figure 1.2: the intersection of the two lines. -/
theorem two_line_intersection (x y : ℝ) :
    (2 * x - y = 1 ∧ x + y = 5) ↔ x = 2 ∧ y = 3 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Figure 1.3: parameterize the intersection of the first two planes. -/
theorem first_two_planes (u v w : ℝ) :
    (2 * u + v + w = 5 ∧ 4 * u - 6 * v = -2) ↔
      u = (14 - 3 * w) / 8 ∧ v = (6 - w) / 4 := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Equation (1): the third plane cuts the line in exactly one point. -/
theorem three_plane_intersection (u v w : ℝ) :
    (2 * u + v + w = 5 ∧ 4 * u - 6 * v = -2 ∧ -2 * u + 7 * v + 2 * w = 9) ↔
      u = 1 ∧ v = 1 ∧ w = 2 := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- Figures 1.5–1.6: the dependent third row restricts the right - hand side. -/
theorem singular_solution_set (u v w p q r : ℝ) :
    (u + v + w = p ∧ 2 * u + 3 * w = q ∧ 3 * u + v + 4 * w = r) ↔
      r = p + q ∧ u = (q - 3 * w) / 2 ∧ v = p - u - w := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The coefficient matrix of equations (3)–(4). -/
def singularMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1; 2, 0, 3; 3, 1, 4]

theorem singular_mulVec (u v w : ℝ) :
    singularMatrix *ᵥ ![u, v, w] = ![u + v + w, 2 * u + 3 * w, 3 * u + v + 4 * w] := by
  funext i
  unfold singularMatrix
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · change 1 * u + 1 * v + 1 * w = u + v + w
    simp
  · change 2 * u + 0 * v + 3 * w = 2 * u + 3 * w
    simp
  · change 3 * u + 1 * v + 4 * w = 3 * u + v + 4 * w
    simp

/-- The column space is exactly the plane with third coordinate p + q. -/
theorem column_plane (p q r : ℝ) :
    (∃ u v w : ℝ, singularMatrix *ᵥ ![u, v, w] = ![p, q, r]) ↔ r = p + q := by
  constructor
  · rintro ⟨u, v, w, h⟩
    rw [singular_mulVec] at h
    have h₀ : u + v + w = p := congrFun h 0
    have h₁ : 2 * u + 3 * w = q := congrFun h 1
    have h₂ : 3 * u + v + 4 * w = r := congrFun h 2
    linarith
  · intro h
    refine ⟨q / 2, p - q / 2, 0, ?_⟩
    rw [singular_mulVec]
    funext i
    fin_cases i <;> simp <;> linarith

/-- Page 10 gives the null direction (3, -1, -2). -/
theorem null_direction : singularMatrix *ᵥ ![3, -1, -2] = 0 := by
  rw [singular_mulVec]
  funext i
  fin_cases i
  · change (3 : ℝ) + -1 + -2 = 0
    norm_num
  · change (2 : ℝ) * 3 + 3 * (-2) = 0
    norm_num
  · change (3 : ℝ) * 3 + -1 + 4 * (-2) = 0
    norm_num

section Exercises

/-- Exercise 1: intersection of the two given lines. -/
theorem exercise01 (x y : ℝ) :
    (x + y = 4 ∧ 2 * x - 2 * y = 4) ↔ x = 3 ∧ y = 1 := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Exercise 2: back substitution for an arbitrary right - hand side. -/
theorem exercise02 (u v w p q r : ℝ) :
    (u - v - w = p ∧ v + w = q ∧ w = r) ↔
      u = p + q ∧ v = q - r ∧ w = r := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, h₃⟩

/-- Exercise 3: the intersection is a line with free coordinate u. -/
theorem exercise03 (u v w z : ℝ) :
    (u + v + w + z = 6 ∧ u + w + z = 4 ∧ u + w = 2) ↔ v = 2 ∧ w = 2 - u ∧ z = 2 := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Exercise 3, continued: one fourth plane cuts the line at a point,
whereas the fourth equation v = 0 is incompatible with the system. -/
theorem exercise03_fourth (u v w z : ℝ)
    (h₁ : u + v + w + z = 6) (h₂ : u + w + z = 4) (h₃ : u + w = 2) :
    (u = -1 ↔ (u,v,w,z) = (-1,2,3,2)) ∧ v ≠ 0 := by
  obtain ⟨hv,hw,hz⟩ := (exercise03 u v w z).mp ⟨h₁,h₂,h₃⟩
  constructor
  · constructor
    · intro hu
      have hw' : w = 3 := by linarith
      rw [hu,hv,hw',hz]
    · intro h
      exact congrArg Prod.fst h
  · linarith

/-- Exercise 4: the criterion for three given lines to share a point. -/
theorem exercise04 (p q r : ℝ) :
    (∃ x y : ℝ, x + 2 * y = p ∧ x - y = q ∧ y = r) ↔ p = q + 3 * r := by
  constructor
  · rintro ⟨x,y,h₁,h₂,h₃⟩
    linarith
  · intro h
    exact ⟨q + r,r,by linarith,by linarith,rfl⟩

/-- Exercise 5: the line has coordinates (x, 1 - x, 0, 0). -/
theorem exercise05 (x y z t : ℝ) :
    (t = 0 ∧ z = 0 ∧ x + y + z + t = 1) ↔ t = 0 ∧ z = 0 ∧ y = 1 - x := by
  constructor <;> rintro ⟨ht,hz,h⟩ <;> exact ⟨ht,hz,by linarith⟩

/-- Exercise 6: a second solution in addition to (1, 0, 1). -/
theorem exercise06 : singularMatrix *ᵥ ![4, -1, -1] = ![2, 5, 7] := by
  rw [singular_mulVec]
  funext i
  fin_cases i <;> norm_num [Matrix.cons_val]

/-- Exercise 7: two right - hand sides inside the column plane and two outside. -/
theorem exercise07 :
    (∃ u v w : ℝ, singularMatrix *ᵥ ![u,v,w] = ![0,0,0]) ∧
    (∃ u v w : ℝ, singularMatrix *ᵥ ![u,v,w] = ![1,2,3]) ∧
    (¬ ∃ u v w : ℝ, singularMatrix *ᵥ ![u,v,w] = ![0,0,1]) ∧
    (¬ ∃ u v w : ℝ, singularMatrix *ᵥ ![u,v,w] = ![1,2,4]) := by
  rw [column_plane, column_plane, column_plane, column_plane]
  norm_num

/-- Exercise 8: consistency requires that the third right - hand side be -1. -/
theorem exercise08 (b : ℝ) :
    (∃ u v w : ℝ, u + v + w = 2 ∧ u + 2 * v + 3 * w = 1 ∧ v + 2 * w = b) ↔ b = -1 := by
  constructor
  · rintro ⟨u,v,w,h₁,h₂,h₃⟩
    linarith
  · intro h
    exact ⟨3,-1,0,by norm_num,by norm_num,by linarith⟩

/-- Exercise 9: all homogeneous solutions, with w as the free parameter. -/
theorem exercise09 (u v w : ℝ) :
    (u + v + w = 0 ∧ u + 2 * v + 3 * w = 0 ∧ v + 2 * w = 0) ↔ u = w ∧ v = -2 * w := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Exercise 10: equal first differences characterize collinearity here. -/
theorem exercise10 (y₁ y₂ y₃ : ℝ) :
    (∃ m b : ℝ, y₁ = b ∧ y₂ = m + b ∧ y₃ = 2 * m + b) ↔ y₁ + y₃ = 2 * y₂ := by
  constructor
  · rintro ⟨m,b,h₁,h₂,h₃⟩
    linarith
  · intro h
    exact ⟨y₂ - y₁,y₁,rfl,by linarith,by linarith⟩

/-- Exercise 17–18: varying the third plane changes the consistency condition. -/
theorem exercise17_18 (x y z c : ℝ) :
    (x + y + z = 2 ∧ x + 2 * y + z = 3 ∧ 2 * x + 3 * y + 2 * z = c) ↔ c = 5 ∧ y = 1 ∧ z = 1 - x := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Exercise 20: coordinates in the four given columns. -/
theorem exercise20 (x y z t : ℝ) :
    (x + y + z + t = 3 ∧ y + z + t = 3 ∧ z + t = 3 ∧ t = 2) ↔
      x = 0 ∧ y = 0 ∧ z = 1 ∧ t = 2 := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, h₄⟩

/-- Exercise 22: from proportional rows to proportional columns. -/
theorem exercise22 (a b c d k : ℝ) (ha : a = k * c) (hb : b = k * d) (hd : d ≠ 0) :
    ∃ t : ℝ, a = t * b ∧ c = t * d := by
  have h : (c / d) * d = c := div_mul_cancel₀ _ hd
  refine ⟨c / d, ?_, h.symm⟩
  rw [ha, hb, mul_left_comm, h]

/-- Exercise 23: selecting the third column gives the given right - hand side. -/
theorem exercise23 :
    (!![6,7,8; 4,5,9; 2,-2,7] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0,0,1] =
      ![8,9,7] := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · change (6 : ℝ) * 0 + 7 * 0 + 8 * 1 = 8
    norm_num
  · change (4 : ℝ) * 0 + 5 * 0 + 9 * 1 = 9
    norm_num
  · change (2 : ℝ) * 0 + (-2) * 0 + 7 * 1 = 7
    norm_num

end Exercises
end Strang.Section01_02
