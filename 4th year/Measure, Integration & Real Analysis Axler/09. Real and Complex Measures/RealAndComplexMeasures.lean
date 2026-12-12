import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Axler, Measure, Integration & Real Analysis, Chapter 9 -/

open Set MeasureTheory VectorMeasure
open scoped ENNReal NNReal symmDiff

namespace Axler.Chapter09

variable {X : Type*} [MeasurableSpace X]

/-- Theorem 9.23. A signed measure has complementary positive and negative sets. -/
theorem hahn_decomposition (s : SignedMeasure X) :
    ∃ P : Set X, MeasurableSet P ∧ 0 ≤[P] s ∧ s ≤[Pᶜ] 0 :=
  s.exists_compl_positive_negative

/-- The signed-measure zero statement behind the uniqueness in Exercise 9B.1. -/
theorem hahn_symmDiff_zero (s : SignedMeasure X) {P Q : Set X}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hp : 0 ≤[P] s ∧ s ≤[Pᶜ] 0) (hq : 0 ≤[Q] s ∧ s ≤[Qᶜ] 0) :
    s (P ∆ Q) = 0 ∧ s (Pᶜ ∆ Qᶜ) = 0 :=
  SignedMeasure.of_symmDiff_compl_positive_negative hP hQ hp hq

/-- Theorem 9.30, reconstruction from the mutually singular Jordan parts. -/
theorem jordan_reconstruction (s : SignedMeasure X) :
    s.toJordanDecomposition.toSignedMeasure = s :=
  s.toSignedMeasure_toJordanDecomposition

/-- The Lebesgue decomposition for complex measures. -/
theorem complex_lebesgue_decomposition (s : ComplexMeasure X) (μ : Measure X)
    [s.HaveLebesgueDecomposition μ] :
    s.singularPart μ + μ.withDensityᵥ (s.rnDeriv μ) = s :=
  s.singularPart_add_withDensity_rnDeriv_eq

/-- The signed Radon–Nikodym theorem for a sigma-finite reference measure. -/
theorem signed_radon_nikodym (s : SignedMeasure X) (μ : Measure X) [SigmaFinite μ]
    (hs : s ≪ᵥ μ.toENNRealVectorMeasure) :
    μ.withDensityᵥ (s.rnDeriv μ) = s :=
  s.withDensityᵥ_rnDeriv_eq μ hs

/-- Exercise 9A.5. Integrating with a finite-valued nonnegative density. -/
theorem integral_with_density (μ : Measure X) {d : X → ℝ≥0} (hd : Measurable d)
    (f : X → ℝ) {A : Set X} (hA : MeasurableSet A) :
    (∫ x in A, f x ∂μ.withDensity (fun x ↦ d x)) =
      ∫ x in A, (d x : ℝ) * f x ∂μ := by
  simpa [NNReal.smul_def, smul_eq_mul] using
    (setIntegral_withDensity_eq_setIntegral_smul (μ := μ) hd f hA)

end Axler.Chapter09
