import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Ring

/-! # Apostol, Calculus II, Chapter 5 — Real quadratic forms

Spectral coordinates and bounds for the quadratic form associated with a
symmetric operator, from §§5.12–5.18.
-/

namespace Apostol.Chapter05.QuadraticForms

open Module Module.End
open scoped InnerProductSpace BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eigenvalue_is_unit_quadratic_value (T : End ℝ E) (a : ℝ)
    (x : E) (hx : ‖x‖ = 1) (h : T x = a • x) : ⟪x, T x⟫_ℝ = a := by
  have he := inner_product_apply_eigenvector h
  change ⟪x, T x⟫_ℝ = a * ‖x‖ ^ 2 at he
  simpa only [hx, one_pow, mul_one] using he

theorem quadratic_form_in_eigenbasis {ι : Type*} [Fintype ι]
    (T : End ℝ E) (hT : T.IsSymmetric)
    (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (ha : ∀ i, T (b i) = a i • b i)
    (x : E) :
    ⟪x, T x⟫_ℝ = ∑ i, a i * ⟪b i, x⟫_ℝ ^ 2 := by
  rw [← b.sum_inner_mul_inner x (T x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hT (b i) x, ha, real_inner_smul_left, real_inner_comm x (b i)]
  ring

theorem quadratic_form_bounds {ι : Type*} [Fintype ι]
    (T : End ℝ E) (hT : T.IsSymmetric) (b : OrthonormalBasis ι ℝ E)
    (a : ι → ℝ) (ha : ∀ i, T (b i) = a i • b i)
    (l u : ℝ) (hl : ∀ i, l ≤ a i) (hu : ∀ i, a i ≤ u) (x : E) :
    l * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ ∧ ⟪x, T x⟫_ℝ ≤ u * ‖x‖ ^ 2 := by
  have hnorm : ∑ i, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right x
  rw [← hnorm, quadratic_form_in_eigenbasis T hT b a ha, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)⟩

end Apostol.Chapter05.QuadraticForms
