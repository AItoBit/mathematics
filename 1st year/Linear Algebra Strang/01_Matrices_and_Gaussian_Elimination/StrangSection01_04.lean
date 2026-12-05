import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §1.4 — Matrix Notation and Matrix Multiplication
Fourth edition. Dot products, column combinations, and selected problems.
-/

namespace Strang.Section01_04
open Matrix
open scoped Matrix

section Identities

variable {R m n p q : Type*} [CommSemiring R]

/-- A matrix-vector product is the sum of its scaled columns, entry by entry. -/
theorem column_combination [Fintype n] (A : Matrix m n R) (x : n → R) (i : m) :
    (A *ᵥ x) i = ∑ j, x j * A i j := by
  simp only [Matrix.mulVec, dotProduct, mul_comm]

/-- Column j of AB is A times column j of B. -/
theorem product_column [Fintype n] (A : Matrix m n R) (B : Matrix n p R) (j : p) :
    (fun i => (A * B) i j) = A *ᵥ (fun k => B k j) := rfl

/-- Each product is also a sum of outer products, one for each inner index. -/
theorem outer_product_sum [Fintype n] (A : Matrix m n R) (B : Matrix n p R) :
    A * B = ∑ k, (fun i j => A i k * B k j : Matrix m p R) := by
  ext i j
  simp [Matrix.mul_apply]

theorem product_associative [Fintype n] [Fintype p]
    (A : Matrix m n R) (B : Matrix n p R) (C : Matrix p q R) :
    (A * B) * C = A * (B * C) := Matrix.mul_assoc A B C

end Identities

/-- Exercise 1, all three column products. -/
theorem exercise01 :
    (!![4, 0, 1; 0, 1, 0; 4, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ![3, 4, 5] =
      ![17, 4, 17] ∧
    (1 : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ![5, -2, 3] = ![5, -2, 3] ∧
    (!![2, 0; 1, 3] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![1, 1] = ![2, 4] := by
  decide +kernel

/-- Exercise 2, multiplying one column at a time. -/
theorem exercise02 :
    (!![4, 1; 5, 1; 6, 1] : Matrix (Fin 3) (Fin 2) ℚ) *ᵥ ![1, 3] = ![7, 8, 9] ∧
    (!![1, 2, 3; 4, 5, 6; 7, 8, 9] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ![0, 1, 0] =
      ![2, 5, 8] ∧
    (!![4, 3; 6, 6; 8, 9] : Matrix (Fin 3) (Fin 2) ℚ) *ᵥ ![1/2, 1/3] =
      ![3, 5, 7] := by
  decide +kernel

/-- Exercise 3, the two inner products and the outer product. -/
theorem exercise03 :
    (![(1 : ℚ), -2, 7] ⬝ᵥ ![1, -2, 7]) = 54 ∧
    (![(1 : ℚ), -2, 7] ⬝ᵥ ![3, 5, 1]) = 0 ∧
    (!![1; -2; 7] : Matrix (Fin 3) (Fin 1) ℚ) * (!![3, 5, 1] : Matrix (Fin 1) (Fin 3) ℚ) =
      !![3, 5, 1; -6, -10, -2; 21, 35, 7] := by
  decide +kernel

/-- Exercise 5, all solutions. The third row adds no restriction. -/
theorem exercise05 (x y z : ℝ) :
    (3*x - 6*y = 0 ∧ 2*y - 2*z = 0 ∧ x - y - z = 0) ↔
      x = 2*y ∧ z = y := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith, by linarith⟩

end Strang.Section01_04
