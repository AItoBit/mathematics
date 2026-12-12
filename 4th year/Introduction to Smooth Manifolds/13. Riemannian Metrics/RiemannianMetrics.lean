import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Lee, Introduction to Smooth Manifolds, Chapter 13

The pointwise pullback metric criterion and the maximizing direction of a
nonzero gradient in an inner product space.
-/

open Function
open scoped Manifold RealInnerProductSpace

namespace Lee.Chapter13

section Pullback

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- Positivity of a pulled-back positive definite form is equivalent to
injectivity of the linear map used in the pullback. -/
theorem pullback_positive_iff_injective (A : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hg : ∀ v : F, v ≠ 0 → 0 < g v v) :
    (∀ v : E, v ≠ 0 → 0 < g (A v) (A v)) ↔ Injective A := by
  constructor
  · intro h
    apply (LinearMap.ker_eq_bot (f := A)).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hn
    have hz : A v = 0 := hv
    simpa [hz] using h v hn
  · intro h v hv
    exact hg (A v) (fun hz ↦ hv (h (hz.trans A.map_zero.symm)))

end Pullback

section Manifold

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

/-- Proposition 13.9 and Exercise 13.10, at the level of tangent-space positivity. -/
theorem manifold_pullback_positive_iff (f : M → N)
    (g : (y : N) → TangentSpace J y →ₗ[ℝ] TangentSpace J y →ₗ[ℝ] ℝ)
    (hg : ∀ y (w : TangentSpace J y), w ≠ 0 → 0 < g y w w) :
    (∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < g (f x) (mfderiv I J f x v) (mfderiv I J f x v)) ↔
    (∀ x, Injective (mfderiv I J f x)) := by
  exact forall_congr' fun x ↦
    pullback_positive_iff_injective (mfderiv I J f x).toLinearMap (g (f x)) (hg (f x))

end Manifold

/-- Problem 13-21(a), in a single tangent space. -/
theorem gradient_maximizes_unit_direction {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : V} (hg : g ≠ 0) :
    ∃ u : V, ‖u‖ = 1 ∧ ⟪u, g⟫ = ‖g‖ ∧
      ∀ v : V, ‖v‖ = 1 → ⟪v, g⟫ ≤ ⟪u, g⟫ := by
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  let u := ‖g‖⁻¹ • g
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
      inv_mul_cancel₀ hn]
  have he : ⟪u, g⟫ = ‖g‖ := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  exact ⟨u, hu, he, fun v hv ↦ by simpa [hv, he] using real_inner_le_norm v g⟩

end Lee.Chapter13
