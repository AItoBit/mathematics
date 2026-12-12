import Mathlib.Analysis.BoxIntegral.Integrability

/-! # Axler, Measure, Integration & Real Analysis, Chapter 1

These results use Mathlib's tagged Riemann sums on a one-dimensional box.
The box contains the half-open interval, while the continuity hypotheses
are imposed on its closure.
-/

open BoxIntegral MeasureTheory

namespace Axler.Chapter01

def intervalBox (a b : ℝ) (h : a < b) : Box (Fin 1) :=
  ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ h⟩

abbrev RiemannIntegrable (I : Box (Fin 1)) (f : (Fin 1 → ℝ) → ℝ) :=
  BoxIntegral.Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume

noncomputable def riemannIntegral (I : Box (Fin 1)) (f : (Fin 1 → ℝ) → ℝ) : ℝ :=
  BoxIntegral.integral I IntegrationParams.Riemann f BoxAdditiveMap.volume

/-- Theorem 1.11, in the tagged-sum formulation. -/
theorem continuous_integrable {I : Box (Fin 1)} {f : (Fin 1 → ℝ) → ℝ}
    (hf : ContinuousOn f (Box.Icc I)) : RiemannIntegrable I f :=
  BoxIntegral.integrable_of_continuousOn IntegrationParams.Riemann hf MeasureTheory.volume

/-- The integral of a constant is the constant times the interval length. -/
theorem integral_constant (a b c : ℝ) (h : a < b) :
    riemannIntegral (intervalBox a b h) (fun _ ↦ c) = (b - a) * c := by
  unfold riemannIntegral
  rw [(hasIntegral_const c).integral_eq, BoxAdditiveMap.volume_apply]
  simp [intervalBox, smul_eq_mul]

/-- Exercise 1A.4. -/
theorem integral_add {I : Box (Fin 1)} {f g : (Fin 1 → ℝ) → ℝ}
    (hf : RiemannIntegrable I f) (hg : RiemannIntegrable I g) :
    RiemannIntegrable I (f + g) ∧
      riemannIntegral I (f + g) = riemannIntegral I f + riemannIntegral I g :=
  ⟨hf.add hg, BoxIntegral.integral_add hf hg⟩

/-- Exercise 1A.5. -/
theorem integral_neg {I : Box (Fin 1)} {f : (Fin 1 → ℝ) → ℝ}
    (hf : RiemannIntegrable I f) :
    RiemannIntegrable I (-f) ∧ riemannIntegral I (-f) = -riemannIntegral I f :=
  ⟨hf.neg, BoxIntegral.integral_neg⟩

/-- Bounded functions continuous almost everywhere on a box admit tagged
Riemann integration. This is a sufficient condition. -/
theorem bounded_ae_continuous_integrable {I : Box (Fin 1)} {f : (Fin 1 → ℝ) → ℝ}
    (hb : ∃ C : ℝ, ∀ x ∈ Box.Icc I, ‖f x‖ ≤ C)
    (hc : ∀ᵐ x ∂MeasureTheory.volume, ContinuousAt f x) :
    RiemannIntegrable I f :=
  BoxIntegral.integrable_of_bounded_and_ae_continuous IntegrationParams.Riemann
    hb MeasureTheory.volume hc

end Axler.Chapter01
