import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §2.2 — Solving Ax = 0 and Ax = b
Fourth edition. Particular solutions, homogeneous solutions, and free variables.
-/
namespace Strang.Section02_02
open Matrix
open scoped Matrix

/-- Every solution is a particular solution plus a vector in the nullspace. -/
theorem solution_family {K m n : Type*} [Ring K] [Fintype n]
    (A : Matrix m n K) (b : m → K) (p x : n → K) (hp : A *ᵥ p = b) :
    A *ᵥ x = b ↔ ∃ z, A *ᵥ z = 0 ∧ x = p + z := by
  constructor
  · intro hx
    exact ⟨x - p, by rw [Matrix.mulVec_sub, hx, hp, sub_self],
      by rw [add_comm, sub_add_cancel]⟩
  · rintro ⟨z, hz, rfl⟩
    rw [Matrix.mulVec_add, hp, hz, add_zero]

/-- Exercise 1. An underdetermined system can still be incompatible. -/
theorem exercise01 (p q : ℝ) :
    (∃ x y z : ℝ, x + y + z = p ∧ 2*x + 2*y + 2*z = q) ↔ q = 2*p := by
  constructor
  · rintro ⟨x, y, z, h₁, h₂⟩
    linarith
  · rintro rfl
    exact ⟨p, 0, 0, by simp, by simp⟩

/-- Exercise 2. For A, z and t are free. -/
theorem exercise02_A (x y z t : ℝ) :
    (x + 2*y + t = 0 ∧ y + z = 0 ∧ x + 2*y + t = 0) ↔
      x = 2*z - t ∧ y = -z := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith,by linarith⟩

/-- Exercise 2. For B, the last coordinate determines all others. -/
theorem exercise02_B (x y z : ℝ) :
    (x + 2*y + 3*z = 0 ∧ 4*x + 5*y + 6*z = 0 ∧ 7*x + 8*y + 9*z = 0) ↔
      x = z ∧ y = -2*z := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith,by linarith⟩

theorem exercise02_echelon :
    (!![1, 0, 0; 0, 1, 0; -1, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *
      (!![1, 2, 0, 1; 0, 1, 1, 0; 1, 2, 0, 1] : Matrix (Fin 3) (Fin 4) ℚ) =
      !![1, 2, 0, 1; 0, 1, 1, 0; 0, 0, 0, 0] ∧
    (!![1, 0, 0; -4, 1, 0; 1, -2, 1] : Matrix (Fin 3) (Fin 3) ℚ) *
      !![1, 2, 3; 4, 5, 6; 7, 8, 9] = !![1, 2, 3; 0, -3, -6; 0, 0, 0] := by
  decide +kernel

end Strang.Section02_02
