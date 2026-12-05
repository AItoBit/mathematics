import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring.RingNF

/-! # Strang §4.4 — Applications of Determinants
Fourth edition. The adjugate, Cramer's rule, and determinant-based area and volume.
-/
namespace Strang.Section04_04
open Matrix
open scoped Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem adjugate_identity (A : Matrix n n K) :
    A * A.adjugate = A.det • (1 : Matrix n n K) ∧
      A.adjugate * A = A.det • (1 : Matrix n n K) :=
  ⟨Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩

/-- The vector of replacement determinants, divided by det A, solves Ax=b. -/
theorem cramer_solves (A : Matrix n n K) (b : n → K) (h : A.det ≠ 0) :
    A *ᵥ (A.det⁻¹ • A.cramer b) = b := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem cramer_unique (A : Matrix n n K) (b : n → K) (h : A.det ≠ 0) :
    ∃! x : n → K, A *ᵥ x = b := by
  refine ⟨A.det⁻¹ • A.cramer b, cramer_solves A b h, ?_⟩
  intro x hx
  have he := congrArg (fun v => A⁻¹ *ᵥ v) (hx.trans (cramer_solves A b h).symm)
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec] using he

theorem cramer_coordinates (A : Matrix n n K) (b : n → K) (i : n) :
    (A.det⁻¹ • A.cramer b) i = (A.updateCol i b).det / A.det := by
  change A.det⁻¹ * A.cramer b i = _
  rw [Matrix.cramer_apply, div_eq_mul_inv, mul_comm]

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

/-- Exercise 1. The transpose of C is the adjugate. The inverse is Cᵀ/20. -/
theorem exercise01 :
    let A : Mat3 := !![1, 2, 3; 0, 4, 0; 0, 0, 5]
    let C : Mat3 := !![20, 0, 0; -10, 5, 0; -12, 0, 4]
    let B : Mat3 := !![1, -1/2, -3/5; 0, 1/4, 0; 0, 0, 1/5]
    A.det = 20 ∧ A.adjugate = Cᵀ ∧ A*Cᵀ = (20 : ℚ) • (1 : Mat3) ∧ A*B = 1 ∧ B*A = 1 := by
  decide +kernel

/-- Exercise 2. Exact two-sided inverse certificates for both symmetric matrices. -/
theorem exercise02 :
    let A : Mat3 := !![2, -1, 0; -1, 2, -1; 0, -1, 2]
    let B : Mat3 := !![1, 1, 1; 1, 2, 2; 1, 2, 3]
    let Ai : Mat3 := !![3/4, 1/2, 1/4; 1/2, 1, 1/2; 1/4, 1/2, 3/4]
    let Bi : Mat3 := !![2, -1, 0; -1, 2, -1; 0, -1, 1]
    A*Ai = 1 ∧ Ai*A = 1 ∧ B*Bi = 1 ∧ Bi*B = 1 := by
  decide +kernel

/-- Exercise 3, the three-variable system. Its determinant is 1. -/
theorem exercise03 :
    let A : Mat3 := !![1, 4, -1; 1, 1, 1; 2, 0, 3]
    let b : Fin 3 → ℚ := ![1, 0, 0]
    A.det = 1 ∧ A.cramer b = ![3, -1, -2] ∧ A *ᵥ ![3, -1, -2] = b := by
  decide +kernel

/-- The signed double area of a triangle uses differences from any one vertex. -/
theorem triangle_double_area (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    (!![x₁, y₁, 1; x₂, y₂, 1; x₃, y₃, 1] : Matrix (Fin 3) (Fin 3) ℝ).det =
      (x₁-x₃)*(y₂-y₃) - (x₂-x₃)*(y₁-y₃) := by
  rw [Matrix.det_fin_three]
  change x₁*y₂*1 - x₁*1*y₃ - y₁*x₂*1 + y₁*1*x₃ + 1*x₂*y₃ - 1*y₂*x₃ = _
  ring

/-- Exercise 28. Absolute determinant of the three edge vectors. -/
theorem exercise28_volume :
    |(!![3, 1, 1; 1, 3, 1; 1, 1, 3] : Matrix (Fin 3) (Fin 3) ℤ).det| = 20 := by
  decide +kernel

end Strang.Section04_04
