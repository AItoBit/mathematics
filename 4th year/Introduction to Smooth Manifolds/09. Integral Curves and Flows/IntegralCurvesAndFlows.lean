import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Lee, Introduction to Smooth Manifolds, Chapter 9

Global existence from a common local existence time, the periodic-or-injective
alternative, and the explicit shear flow of Problem 9-3(a).
-/

open Function Set
open scoped Manifold ContDiff

namespace Lee.Chapter09

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x}

/-- Lemma 9.15, in the (C^1) setting. -/
theorem global_integral_curve_of_uniform_time
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsIntegralCurveOn γ v (Ioo (-ε) ε))
    (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ IsIntegralCurve γ v :=
  exists_isIntegralCurve_of_isIntegralCurveOn hv hε h x

/-- The global-domain case of Problem 9-1. -/
theorem global_integral_curve_periodic_xor_injective {γ : ℝ → M}
    (hγ : IsIntegralCurve γ v)
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    Xor' (∃ T > 0, Periodic γ T) (Injective γ) :=
  hγ.periodic_xor_injective hv

end Manifold

/-- The flow of the planar vector field `(x, y) ↦ (y, 1)`. -/
noncomputable def shearFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t * p.2 + t ^ 2 / 2, p.2 + t)

@[simp] theorem shearFlow_zero (p : ℝ × ℝ) : shearFlow 0 p = p := by
  simp [shearFlow]

theorem shearFlow_add (s t : ℝ) (p : ℝ × ℝ) :
    shearFlow (s + t) p = shearFlow s (shearFlow t p) := by
  apply Prod.ext <;> dsimp [shearFlow] <;> ring

/-- Problem 9-3(a). The time derivative equals the vector field along its orbit. -/
theorem shearFlow_hasDerivAt (t : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ shearFlow s p) ((shearFlow t p).2, 1) t := by
  have hfirst := (hasDerivAt_const t p.1).add ((hasDerivAt_id t).mul_const p.2)
  have hsquare := ((hasDerivAt_id t).pow 2).div_const 2
  have hsecond := (hasDerivAt_const t p.2).add (hasDerivAt_id t)
  convert (hfirst.add hsquare).prodMk hsecond using 1; 
    simp [shearFlow, id]

end Lee.Chapter09
