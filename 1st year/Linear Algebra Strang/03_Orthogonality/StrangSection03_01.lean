import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §3.1 — Orthogonal Vectors and Subspaces
Fourth edition. Dot products, orthogonality and selected problems.
-/
namespace Strang.Section03_01
open Matrix
open scoped Matrix

variable {n m : Type*} [Fintype n]

theorem pythagoras (x y : n → ℝ) (h : x ⬝ᵥ y = 0) :
    (x+y) ⬝ᵥ (x+y) = x ⬝ᵥ x + y ⬝ᵥ y := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x, h]
  simp

/-- A solution of Ax = 0 is orthogonal to every linear combination of rows. -/
theorem null_orthogonal_to_row_combinations [Fintype m] (A : Matrix m n ℝ)
    (x : n → ℝ) (c : m → ℝ) (hx : A *ᵥ x = 0) :
    (c ᵥ* A) ⬝ᵥ x = 0 := by
  rw [← Matrix.dotProduct_mulVec, hx]
  simp

/-- Exercise 1. Squared lengths and cross inner product. -/
theorem exercise01 :
    let x : Fin 4 → ℚ := ![1, 4, 0, 2]
    let y : Fin 4 → ℚ := ![2, -2, 1, 3]
    x ⬝ᵥ x = 21 ∧ y ⬝ᵥ y = 18 ∧ x ⬝ᵥ y = 0 := by
  decide +kernel

/-- Exercise 4. Off-diagonal entries of B times its right inverse vanish. -/
theorem exercise04 [DecidableEq n] (B C : Matrix n n ℝ) (h : B*C = 1)
    (i j : n) (hij : i ≠ j) : B i ⬝ᵥ (fun k => C k j) = 0 := by
  change (B*C) i j = 0
  rw [h, Matrix.one_apply_ne hij]

/-- Exercise 6. The common perpendiculars form the line (t,t,-2t). -/
theorem exercise06 (x y z : ℝ) :
    (x+y+z = 0 ∧ x-y = 0) ↔ y = x ∧ z = -2*x := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

end Strang.Section03_01
