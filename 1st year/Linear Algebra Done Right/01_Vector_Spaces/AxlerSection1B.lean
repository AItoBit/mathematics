import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Pi

/-! # Axler §1B — Definition of vector space -/

namespace Axler.Section1B

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem additive_identity_unique (e : V) (he : ∀ v, v + e = v) : e = 0 := by
  simpa using he 0

theorem additive_inverse_unique (v w : V) (h : v + w = 0) : w = -v := by
  calc
    w = -v + (v + w) := by simp
    _ = -v := by rw [h, add_zero]

theorem zero_scalar (v : V) : (0 : F) • v = 0 := zero_smul F v

theorem scalar_zero (a : F) : a • (0 : V) = 0 := smul_zero a

theorem negative_one_scalar (v : V) : (-1 : F) • v = -v := neg_one_smul F v

theorem exercise2_smul_eq_zero (a : F) (v : V) (h : a • v = 0) : a = 0 ∨ v = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc
      v = a⁻¹ • (a • v) := by rw [← mul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = 0 := by rw [h, smul_zero]

/-- Exercise 3 for an arbitrary nonzero scalar. -/
theorem exercise3_affine_equation (a : F) (ha : a ≠ 0) (v w : V) :
    ∃! x : V, v + a • x = w := by
  refine ⟨a⁻¹ • (w - v), ?_, fun x hx => ?_⟩
  · change v + a • (a⁻¹ • (w - v)) = w
    rw [← mul_smul, mul_inv_cancel₀ ha, one_smul, add_comm, sub_add_cancel]
  · change v + a • x = w at hx
    have h : a • x = w - v := by rw [← hx, add_comm v, add_sub_cancel_right]
    rw [← h, ← mul_smul, inv_mul_cancel₀ ha, one_smul]

theorem function_space_scalar_apply {S : Type*} (a : F) (f : S → V) (s : S) :
    (a • f) s = a • f s := rfl

end Axler.Section1B
