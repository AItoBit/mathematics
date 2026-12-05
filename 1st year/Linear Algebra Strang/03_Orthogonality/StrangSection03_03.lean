import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Strang §3.3 — Projections and Least Squares
Fourth edition. Normal equations, optimality, and selected least-squares fits.
-/
namespace Strang.Section03_03
open Matrix
open scoped Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

def squaredLength {i : Type*} [Fintype i] (v : i → ℝ) := v ⬝ᵥ v

theorem squaredLength_nonnegative {i : Type*} [Fintype i] (v : i → ℝ) :
    0 ≤ squaredLength v := Finset.sum_nonneg (fun j _ => mul_self_nonneg (v j))

theorem normal_equations_iff (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b ↔ Aᵀ *ᵥ (b - A *ᵥ x) = 0 := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero, eq_comm]

theorem squaredLength_sub_of_orthogonal (r v : m → ℝ) (h : r ⬝ᵥ v = 0) :
    squaredLength (r-v) = squaredLength r + squaredLength v := by
  have h' : v ⬝ᵥ r = 0 := (dotProduct_comm v r).trans h
  simp [squaredLength, sub_dotProduct, dotProduct_sub, h, h']

/-- A perpendicular residual gives the squared-error decomposition. -/
theorem error_decomposition (A : Matrix m n ℝ) (b : m → ℝ) (x d : n → ℝ)
    (h : Aᵀ *ᵥ (b - A *ᵥ x) = 0) :
    squaredLength (b - A *ᵥ (x+d)) =
      squaredLength (b - A *ᵥ x) + squaredLength (A *ᵥ d) := by
  have hz : (b - A *ᵥ x) ⬝ᵥ (A *ᵥ d) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose A, Matrix.vecMul_transpose]
    simp only [transpose_transpose, h]
    simp
  rw [Matrix.mulVec_add, ← sub_sub]
  exact squaredLength_sub_of_orthogonal _ _ hz

theorem normal_solution_minimizes (A : Matrix m n ℝ) (b : m → ℝ) (x y : n → ℝ)
    (h : (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b) :
    squaredLength (b - A *ᵥ x) ≤ squaredLength (b - A *ᵥ y) := by
  have he := error_decomposition A b x (y-x) ((normal_equations_iff A b x).mp h)
  rw [add_comm x, sub_add_cancel] at he
  rw [he]
  exact le_add_of_nonneg_right (squaredLength_nonnegative _)

/-- Exercise 1. The minimum squared error is 25, attained at x=2. -/
theorem exercise01 (x : ℝ) :
    (10-3*x)^2 + (5-4*x)^2 = 25 + 25*(x-2)^2 ∧
      3*(10-3*2) + (4 : ℝ)*(5-4*2) = 0 := by
  constructor <;> ring

/-- Exercise 2. The best slope through the origin is 3. -/
theorem exercise02 (d : ℝ) : (1-d)^2 + (7-2*d)^2 = 5 + 5*(d-3)^2 := by
  ring

/-- Exercise 3. Verify the projected vector and the normal equations. -/
theorem exercise03 :
    let A : Matrix (Fin 3) (Fin 2) ℚ := !![1, 0; 0, 1; 1, 1]
    let x : Fin 2 → ℚ := ![1/3, 1/3]
    let b : Fin 3 → ℚ := ![1, 1, 0]
    A *ᵥ x = ![1/3, 1/3, 2/3] ∧ Aᵀ *ᵥ (b - A *ᵥ x) = 0 := by
  decide +kernel

end Strang.Section03_03
