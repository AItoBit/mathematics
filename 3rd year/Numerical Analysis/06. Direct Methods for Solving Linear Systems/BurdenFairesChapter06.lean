import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

namespace BurdenFaires.Chapter06

/-- Adding a multiple of an already satisfied equation preserves the solution set. -/
theorem elimination_preserves_solutions {K : Type*} [Ring K] (a b r s m : K) :
    (a = r ∧ b = s) ↔ (a = r ∧ b + m * a = s + m * r) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, add_right_cancel h⟩

/-- A two-variable elimination step with a nonzero first pivot. -/
theorem eliminate_first_variable {K : Type*} [Field K]
    (a b c d r s x y : K) (ha : a ≠ 0) :
    (a * x + b * y = r ∧ c * x + d * y = s) ↔
      (a * x + b * y = r ∧ (d - c / a * b) * y = s - c / a * r) := by
  have hca : c / a * a = c := div_mul_cancel₀ _ ha
  have hid : c * x + d * y + (-(c / a)) * (a * x + b * y) =
      (d - c / a * b) * y := by
    calc
      _ = c * x - (c / a * a) * x + (d - c / a * b) * y := by ring
      _ = _ := by rw [hca]; ring
  rw [elimination_preserves_solutions _ _ _ _ (-(c / a)), hid]
  simp only [neg_mul, sub_eq_add_neg]

theorem lu_solve {I K : Type*} [Fintype I] [Semiring K]
    (L U : Matrix I I K) (x y b : I → K) (hy : U *ᵥ x = y) (hb : L *ᵥ y = b) :
    (L * U) *ᵥ x = b := by
  rw [← Matrix.mulVec_mulVec, hy, hb]

theorem pivoted_lu_solve {I K : Type*} [Fintype I] [Semiring K]
    (P A L U : Matrix I I K) (x y b : I → K)
    (hP : Function.Injective P.mulVec) (hPA : P * A = L * U)
    (hy : U *ᵥ x = y) (hb : L *ᵥ y = P *ᵥ b) :
    A *ᵥ x = b := by
  apply hP
  rw [Matrix.mulVec_mulVec, hPA, ← Matrix.mulVec_mulVec, hy, hb]

/-- Exercise 6.5.5(a), with the exact entries of the displayed factors. -/
def luLower : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; 3 / 2, 1, 0; 3 / 2, 1, 1]

def luUpper : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2, -1, 1; 0, 9 / 2, 15 / 2; 0, 0, -4]

def luMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2, -1, 1; 3, 3, 9; 3, 3, 5]

theorem lu_example : luLower * luUpper = luMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [luLower, luUpper, luMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

theorem lu_example_det : luMatrix.det = -36 := by
  rw [← lu_example, Matrix.det_mul]
  norm_num [luLower, luUpper, Matrix.det_fin_three]

/-- Exercise 6.6.3(a), the unit triangular and diagonal factors. -/
def ldlLower : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; -1 / 2, 1, 0; 0, -2 / 3, 1]

def ldlDiagonal : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2, 0, 0; 0, 3 / 2, 0; 0, 0, 4 / 3]

def ldlMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2, -1, 0; -1, 2, -1; 0, -1, 2]

theorem ldl_example : ldlLower * ldlDiagonal * ldlLower.transpose = ldlMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ldlLower, ldlDiagonal, ldlMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

/-- The reconstructed tridiagonal matrix has a strictly positive quadratic form. -/
theorem ldl_example_positive (x y z : ℚ) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < 2*x^2 + 2*y^2 + 2*z^2 - 2*x*y - 2*y*z := by
  rcases hn with hx | hy | hz
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg z]
  · by_cases hx : x = 0
    · rw [hx]
      nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (y - z), sq_nonneg z]
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg z]
  · nlinarith [sq_pos_of_ne_zero hz, sq_nonneg x, sq_nonneg (x - y), sq_nonneg (y - z)]

/-- Real block system printed in Exercise 6.3.18(b). -/
def blockSystem : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 3, 2, -2; -2, 2, 1, 3; 2, 4, -1, -3; 1, 3, 2, 4]

def blockRhs : Fin 4 → ℚ := ![5, 2, 4, -1]

def blockSolution : Fin 4 → ℚ := ![-6 / 5, 1, 3 / 5, -1]

theorem block_system_unique : ∃! x, blockSystem *ᵥ x = blockRhs := by
  refine ⟨blockSolution, ?_, ?_⟩
  · funext i
    fin_cases i <;>
      norm_num [blockSystem, blockSolution, blockRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · intro x hx
    have h0 := congrFun hx (0 : Fin 4)
    have h1 := congrFun hx (1 : Fin 4)
    have h2 := congrFun hx (2 : Fin 4)
    have h3 := congrFun hx (3 : Fin 4)
    norm_num [blockSystem, blockRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
    funext i
    fin_cases i <;> norm_num [blockSolution] <;> linarith

/-- Permuting both rows and right-hand sides preserves the solution set. -/
theorem permuted_system_iff {I K : Type*} [Fintype I] [Semiring K]
    (e : Equiv.Perm I) (A : Matrix I I K) (x b : I → K) :
    (A.submatrix e id) *ᵥ x = b ∘ e ↔ A *ᵥ x = b := by
  change (A.mulVec x) ∘ e = b ∘ e ↔ A.mulVec x = b
  constructor
  · intro h
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun h j
  · intro h
    rw [h]

theorem determinant_row_replacement {I K : Type*} [Fintype I] [DecidableEq I]
    [CommRing K] (A : Matrix I I K) {i j : I} (h : i ≠ j) (c : K) :
    (A.updateRow i (A i + c • A j)).det = A.det :=
  Matrix.det_updateRow_add_smul_self A h c

end BurdenFaires.Chapter06
