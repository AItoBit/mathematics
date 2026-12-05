import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith

/-! # Strang §7.2 — Matrix Norm and Condition Number
Fourth edition. The Euclidean induced norm and sensitivity to right-hand-side changes.
-/
namespace Strang.Section07_02
open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def act (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  (EuclideanSpace.equiv n ℝ).symm (A *ᵥ x)

theorem action_norm_le (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ‖act A x‖ ≤ ‖A‖*‖x‖ := A.l2_opNorm_mulVec x

/-- Exercise 5. The absolute eigenvalue is bounded by the operator norm. -/
theorem exercise05 (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) (l : ℝ)
    (hx : x ≠ 0) (he : act A x = l • x) : |l| ≤ ‖A‖ := by
  have h := action_norm_le A x
  rw [he, norm_smul, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hx)

noncomputable def conditionNumber (A : Matrix n n ℝ) := ‖A‖ * ‖A⁻¹‖

/-- Exercise 3. The induced norm is submultiplicative. -/
theorem exercise03_submultiplicative (A B : Matrix n n ℝ) : ‖A*B‖ ≤ ‖A‖*‖B‖ :=
  A.l2_opNorm_mul B

theorem exercise03_condition_product (A B : Matrix n n ℝ) :
    conditionNumber (A*B) ≤ conditionNumber A * conditionNumber B := by
  unfold conditionNumber
  rw [Matrix.mul_inv_rev]
  calc
    ‖A*B‖ * ‖B⁻¹*A⁻¹‖ ≤ (‖A‖*‖B‖) * (‖B⁻¹‖*‖A⁻¹‖) :=
      mul_le_mul (A.l2_opNorm_mul B) ((B⁻¹).l2_opNorm_mul A⁻¹) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The relative-error estimate in cross-multiplied form. Under nonzero
denominators, division gives the usual bound on relative solution error. -/
theorem rhs_condition_bound (A : Matrix n n ℝ) (x dx b db : EuclideanSpace ℝ n)
    (hb : act A x = b) (hdb : act A⁻¹ db = dx) :
    ‖dx‖ * ‖b‖ ≤ conditionNumber A * (‖x‖ * ‖db‖) := by
  have h₁ := action_norm_le A x
  have h₂ := action_norm_le A⁻¹ db
  rw [hb] at h₁
  rw [hdb] at h₂
  calc
    ‖dx‖ * ‖b‖ ≤ (‖A⁻¹‖ * ‖db‖) * (‖A‖ * ‖x‖) :=
      mul_le_mul h₂ h₁ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by unfold conditionNumber; ring

/-- Exercise 7. Transpose preserves the Euclidean induced norm. -/
theorem exercise07 (A : Matrix n n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa using A.l2_opNorm_conjTranspose

/-- Exercise 4. The right-hand side and perturbation excite the two extreme modes. -/
theorem exercise04_modes :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![2,-1; -1,2]
    A *ᵥ ![1,-1] = ![3,-3] ∧ A *ᵥ ![1,1] = ![1,1] := by
  decide +kernel

end Strang.Section07_02
