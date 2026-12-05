import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring.RingNF

/-! # Strang §5.1 — Introduction
Fourth edition. The eigenvector equation and the two-by-two characteristic equation.
-/
namespace Strang.Section05_01
open Matrix
open scoped Matrix

theorem shifted_eigenvector {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (v : n → K) (s l : K) :
    (A - s • (1 : Matrix n n K)) *ᵥ v = (l-s) • v ↔ A *ᵥ v = l • v := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul, sub_left_inj]

/-- Characteristic determinant in dimension two, in the convention det(A−λI). -/
theorem characteristic_two {K : Type*} [Field K] (a b c d l : K) :
    (!![a-l, b; c, d-l] : Matrix (Fin 2) (Fin 2) K).det =
      l^2 - (a+d)*l + (a*d-b*c) := by
  rw [Matrix.det_fin_two_of]
  ring

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ
def exampleMatrix : Mat2 := !![1, -1; 2, 4]

/-- Exercise 1. Eigenvectors, trace and determinant. -/
theorem exercise01 :
    exampleMatrix *ᵥ ![1, -1] = (2 : ℚ) • (![1, -1] : Fin 2 → ℚ) ∧
    exampleMatrix *ᵥ ![1, -2] = (3 : ℚ) • (![1, -2] : Fin 2 → ℚ) ∧
    exampleMatrix.trace = 2+3 ∧ exampleMatrix.det = 2*3 := by
  decide +kernel

theorem exercise01_all_roots (l : ℚ) :
    (!![1-l, -1; 2, 4-l] : Mat2).det = 0 ↔ l = 2 ∨ l = 3 := by
  have h : (!![1-l, -1; 2, 4-l] : Mat2).det = (l-2)*(l-3) := by
    rw [Matrix.det_fin_two_of]
    ring
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Exercise 3. The shift by seven preserves these eigenvectors. -/
theorem exercise03 :
    (exampleMatrix - (7 : ℚ) • (1 : Mat2)) *ᵥ ![1, -1] =
      (-5 : ℚ) • (![1, -1] : Fin 2 → ℚ) ∧
    (exampleMatrix - (7 : ℚ) • (1 : Mat2)) *ᵥ ![1, -2] =
      (-4 : ℚ) • (![1, -2] : Fin 2 → ℚ) := by
  decide +kernel

end Strang.Section05_01
