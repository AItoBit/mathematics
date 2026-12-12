import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lee, Introduction to Smooth Manifolds, Chapter 11

Fiberwise covectors and their pullbacks, together with the fundamental theorem
for line integrals of exact covectors along a smooth curve.
-/

open Function Set MeasureTheory
open scoped Manifold

namespace Lee.Chapter11

variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace P] [ChartedSpace H'' P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {K : ModelWithCorners ℝ E'' H''}

abbrev CovectorField (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :=
  (x : M) → TangentSpace I x →L[ℝ] ℝ

noncomputable def pullback (f : M → N) (ω : CovectorField J N) : CovectorField I M :=
  fun x ↦ (ω (f x)).comp (mfderiv I J f x)

/-- Proposition 11.25. Pullback commutes with the differential of a function. -/
theorem pullback_differential {f : M → N} {u : N → ℝ}
    (hf : MDifferentiable I J f) (hu : MDifferentiable J 𝓘(ℝ, ℝ) u) :
    pullback f (mfderiv J 𝓘(ℝ, ℝ) u) = mfderiv I 𝓘(ℝ, ℝ) (u ∘ f) := by
  funext x
  exact (mfderiv_comp x (hu (f x)) (hf x)).symm

/-- The composition law for pullbacks of covector fields. -/
theorem pullback_comp {f : M → N} {g : N → P}
    (hf : MDifferentiable I J f) (hg : MDifferentiable J K g)
    (ω : CovectorField K P) :
    pullback (I := I) (g ∘ f) ω = pullback (I := I) f (pullback g ω : CovectorField J N) := by
  funext x
  ext v
  change ω (g (f x)) (mfderiv I K (g ∘ f) x v) =
    ω (g (f x)) (mfderiv J K g (f x) (mfderiv I J f x v))
  rw [mfderiv_comp_apply x (hg (f x)) (hf x)]

/-- The dual of a linear map reverses composition, as in Problem 11-1. -/
theorem dual_comp {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (f : A →ₗ[ℝ] B) (g : B →ₗ[ℝ] C) (ω : C →ₗ[ℝ] ℝ) :
    ω.comp (g.comp f) = (ω.comp g).comp f := rfl

/-- Theorem 11.39 for a differentiable path with interval-integrable pulled-back differential. -/
theorem integral_exact_covector {γ : ℝ → M} {u : M → ℝ} (a b : ℝ)
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) I γ) (hu : MDifferentiable I 𝓘(ℝ, ℝ) u)
    (hint : IntervalIntegrable
      (fun t ↦ pullback (I := 𝓘(ℝ, ℝ)) γ (mfderiv I 𝓘(ℝ, ℝ) u) t (1 : ℝ)) volume a b) :
    (∫ t in a..b, pullback (I := 𝓘(ℝ, ℝ)) γ (mfderiv I 𝓘(ℝ, ℝ) u) t (1 : ℝ)) = u (γ b) - u (γ a) := by
  rw [pullback_differential hγ hu] at hint ⊢
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u ∘ γ) (fun t _ ↦ ?_) hint
  rw [mfderiv_eq_fderiv]
  exact ((hu (γ t)).comp t (hγ t)).differentiableAt.hasDerivAt

end Lee.Chapter11
