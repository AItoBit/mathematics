import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-! # Lee, Introduction to Smooth Manifolds, Chapter 14

Fiberwise alternating forms and the identity, composition, and linearity laws
for pullback. These laws give the algebraic part of Problem 14-8.
-/

open Function
open scoped Manifold

namespace Lee.Chapter14

variable {E H M F K N G L P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L]
  [TopologicalSpace P] [ChartedSpace L P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {Q : ModelWithCorners ℝ G L} {k : ℕ}

abbrev FormField (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (k : ℕ) :=
  (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k)

noncomputable def pullback (f : M → N) (ω : FormField J N k) : FormField I M k :=
  fun x ↦ (ω (f x)).compContinuousLinearMap (mfderiv I J f x)

theorem pullback_id (ω : FormField I M k) :
    pullback id ω = ω := by
  funext x
  ext v
  simp [pullback, ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem pullback_comp {f : M → N} {g : N → P}
    (hf : MDifferentiable I J f) (hg : MDifferentiable J Q g)
    (ω : FormField Q P k) :
    pullback (I := I) (g ∘ f) ω = pullback f (pullback g ω : FormField J N k) := by
  funext x
  ext v
  simp only [pullback, ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_apply]
  rw [mfderiv_comp x (hg (f x)) (hf x)]
  rfl

noncomputable def pullbackLinear (f : M → N) :
    FormField J N k →ₗ[ℝ] FormField I M k where
  toFun := pullback f
  map_add' ω η := by
    funext x
    ext v
    rfl
  map_smul' c ω := by
    funext x
    ext v
    rfl

/-- Surjective tangent maps and a surjective base map make pullback injective. -/
theorem pullback_injective {f : M → N} (hf : Surjective f)
    (hd : ∀ x, Surjective (mfderiv I J f x)) :
    Injective (pullback (I := I) (J := J) (k := k) f) := by
  intro ω η h
  funext y
  obtain ⟨x, rfl⟩ := hf y
  ext v
  choose w hw using fun i ↦ hd x (v i)
  have hval := congrArg (fun a : FormField I M k ↦ a x w) h
  simpa [pullback, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hw] using hval

end Lee.Chapter14
