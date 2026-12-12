import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Axler, Measure, Integration & Real Analysis, Chapter 7 -/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace Axler.Chapter07

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Exercise 7A.7, including the extended-exponent cases of Mathlib's
Hölder triple relation. -/
theorem holder_product {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x ↦ f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm hf hg
    (fun a b : ℝ ↦ a * b) (1 : ℝ≥0)
    (Eventually.of_forall fun x ↦ by simp [nnnorm_mul])

/-- Exercise 7A.4, the (L^1)-(L^\infty) endpoint. -/
theorem holder_one_top {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ f x * g x) 1 μ ≤ eLpNorm f 1 μ * eLpNorm g ∞ μ := by
  simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_top 1 hf g
    (fun a b : ℝ ↦ a * b) (1 : ℝ≥0)
    (Eventually.of_forall fun x ↦ by simp [nnnorm_mul])

/-- Theorem 7.14, Minkowski's inequality. -/
theorem minkowski {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) p μ ≤ eLpNorm f p μ + eLpNorm g p μ :=
  eLpNorm_add_le hf hg hp

/-- The (L^p) seminorm is monotone in the exponent on probability spaces. -/
theorem probability_norm_mono [IsProbabilityMeasure μ] {p q : ℝ≥0∞} (hpq : p ≤ q)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ≤ eLpNorm f q μ :=
  eLpNorm_le_eLpNorm_of_exponent_le hpq hf

/-- Theorem 7.24, completeness of (L^p) for (1 ≤ p ≤ \infty). -/
theorem lp_complete (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (Lp ℝ p μ) := by
  infer_instance

end Axler.Chapter07
