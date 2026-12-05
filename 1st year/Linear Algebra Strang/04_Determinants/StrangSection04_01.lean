import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

/-! # Strang §4.1 — Introduction
Fourth edition. Invertibility, changes of orientation, and the cylindrical Jacobian.
-/
namespace Strang.Section04_01
open Matrix
open scoped Matrix

theorem invertible_iff_det_nonzero {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) : IsUnit A ↔ A.det ≠ 0 :=
  by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- The signed determinant may change sign; the volume factor uses its absolute value. -/
theorem transpose_volume_factor {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : |Aᵀ.det| = |A.det| := by
  rw [Matrix.det_transpose]

/-- The cylindrical volume factor. Substitute cos θ and sin θ for c and s. -/
theorem cylindrical_jacobian (r c s : ℝ) (h : c^2+s^2 = 1) :
    (!![c, -r*s, 0; s, r*c, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = r := by
  rw [Matrix.det_fin_three]
  change c*(r*c)*1 - c*0*0 - (-r*s)*s*1 + (-r*s)*0*0 + 0*s*0 - 0*(r*c)*0 = r
  linear_combination r*h

/-- The introductory permutation puzzle: AVIS is an odd rearrangement of VISA. -/
theorem visa_to_avis_orientation :
    (!![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] :
      Matrix (Fin 4) (Fin 4) ℤ).det = -1 := by
  decide +kernel

end Strang.Section04_01
