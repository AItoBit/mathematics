import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Lee, Introduction to Smooth Manifolds, Chapter 18

The algebraic descent of the integration pairing and the period criterion after
a cohomology comparison isomorphism has been established.
-/

namespace Lee.Chapter18

section IntegrationPairing

variable {C D : Type*} [AddCommGroup C] [Module ℝ C]
  [AddCommGroup D] [Module ℝ D]

/-- A closed cochain vanishes on boundaries if the evaluation pairing satisfies Stokes. -/
theorem closed_vanishes_on_boundaries (boundary : D →ₗ[ℝ] C)
    (evaluate : C →ₗ[ℝ] ℝ) (evaluateDerivative : D →ₗ[ℝ] ℝ)
    (stokes : evaluate.comp boundary = evaluateDerivative)
    (closed : evaluateDerivative = 0) :
    LinearMap.range boundary ≤ LinearMap.ker evaluate := by
  rintro _ ⟨d, rfl⟩
  change evaluate (boundary d) = 0
  have h := LinearMap.congr_fun stokes d
  simpa [closed] using h

/-- Evaluation of a closed cochain descends to cycles modulo boundaries. -/
def homologyEvaluation (boundaries : Submodule ℝ C) (evaluate : C →ₗ[ℝ] ℝ)
    (h : boundaries ≤ LinearMap.ker evaluate) : (C ⧸ boundaries) →ₗ[ℝ] ℝ :=
  boundaries.liftQ evaluate h

@[simp] theorem homologyEvaluation_mk (boundaries : Submodule ℝ C) (evaluate : C →ₗ[ℝ] ℝ)
    (h : boundaries ≤ LinearMap.ker evaluate) (z : C) :
    homologyEvaluation boundaries evaluate h (boundaries.mkQ z) = evaluate z :=
  rfl

end IntegrationPairing

/-- Problem 18-1(b), the linear-algebra step after comparison with the dual of
homology. The periods are evaluated on a spanning family of homology classes. -/
theorem class_eq_zero_iff_periods_eq_zero {H K ι : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup K] [Module ℝ K]
    (compare : K ≃ₗ[ℝ] (H →ₗ[ℝ] ℝ)) (cycles : ι → H)
    (hspan : Submodule.span ℝ (Set.range cycles) = ⊤) (ω : K) :
    ω = 0 ↔ ∀ i, compare ω (cycles i) = 0 := by
  constructor
  · rintro rfl i
    simp
  · intro h
    have hker : Submodule.span ℝ (Set.range cycles) ≤ LinearMap.ker (compare ω) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    apply compare.injective
    rw [map_zero]
    ext z
    exact hker (by rw [hspan]; trivial)

end Lee.Chapter18
