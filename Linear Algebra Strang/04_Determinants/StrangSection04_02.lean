import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Strang §4.2 — Properties of the Determinant
Fourth edition. Elementary row operations, products, and selected exercises.
-/
namespace Strang.Section04_02
open Matrix
open scoped Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

theorem row_additivity (A : Matrix n n R) (i : n) (u v : n → R) :
    (A.updateRow i (u+v)).det = (A.updateRow i u).det + (A.updateRow i v).det :=
  Matrix.det_updateRow_add A i u v

theorem row_scaling (A : Matrix n n R) (i : n) (c : R) :
    (A.updateRow i (c • A i)).det = c * A.det := by
  rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

theorem row_addition_preserves_det (A : Matrix n n R) {i j : n} (h : i ≠ j) (c : R) :
    (A.updateRow i (A i + c • A j)).det = A.det :=
  Matrix.det_updateRow_add_smul_self A h c

theorem row_permutation_det (A : Matrix n n R) (σ : Equiv.Perm n) :
    (A.submatrix σ id).det = Equiv.Perm.sign σ * A.det :=
  Matrix.det_permute σ A

theorem duplicate_rows_det_zero (A : Matrix n n R) {i j : n}
    (h : i ≠ j) (heq : A i = A j) : A.det = 0 :=
  Matrix.det_zero_of_row_eq h heq

theorem similarity_preserves_det (A S T : Matrix n n R) (h : T*S = 1) :
    (T*A*S).det = A.det := by
  have hdet : T.det * S.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet, one_mul]

/-- If A=LU with unit lower triangular L, det A is the product of U's pivots. -/
theorem determinant_from_pivots [LinearOrder n] (A L U : Matrix n n R)
    (hA : A = L*U) (hL : L.BlockTriangular OrderDual.toDual)
    (hU : U.BlockTriangular id) (hdiag : ∀ i, L i i = 1) :
    A.det = ∏ i, U i i := by
  rw [hA, Matrix.det_mul, Matrix.det_of_lowerTriangular L hL,
    Matrix.det_of_upperTriangular hU]
  simp [hdiag]

/-- Exercise 1. A four-by-four determinant scales by the fourth power. -/
theorem exercise01 (A : Matrix (Fin 4) (Fin 4) ℚ) (h : A.det = 1/2) :
    ((2 : ℚ) • A).det = 8 ∧ (-A).det = 1/2 ∧ (A*A).det = 1/4 ∧ (A⁻¹).det = 2 := by
  norm_num [Matrix.det_smul, Matrix.det_neg, Matrix.det_mul, Matrix.det_nonsing_inv, h]

/-- Exercise 2. The negative scalar also changes the sign in odd dimension. -/
theorem exercise02 (A : Matrix (Fin 3) (Fin 3) ℚ) (h : A.det = -1) :
    ((1/2 : ℚ) • A).det = -1/8 ∧ (-A).det = 1 ∧ (A*A).det = 1 ∧ (A⁻¹).det = -1 := by
  norm_num [Matrix.det_smul, Matrix.det_neg, Matrix.det_mul, Matrix.det_nonsing_inv, h]

end Strang.Section04_02
