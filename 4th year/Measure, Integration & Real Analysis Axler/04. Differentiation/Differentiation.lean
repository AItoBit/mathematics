import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Axler, Measure, Integration & Real Analysis, Chapter 4 -/

open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory Topology

namespace Axler.Chapter04

/-- Exercise 4A.1, in extended nonnegative real notation. -/
theorem markov_power {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p)
    {c : ℝ≥0∞} (hc : 0 < c) (hfin : c ≠ ∞) :
    μ {x | c ≤ f x} ≤ (∫⁻ x, f x ^ p ∂μ) / c ^ p := by
  have he : {x | c ≤ f x} = {x | c ^ p ≤ f x ^ p} := by
    ext x
    exact (ENNReal.rpow_le_rpow_iff hp).symm
  rw [he]
  exact meas_ge_le_lintegral_div
    (ENNReal.continuous_rpow_const.measurable.comp hf).aemeasurable
    (ENNReal.rpow_pos_of_nonneg hc hp.le).ne'
    (by simp [ENNReal.rpow_eq_top_iff, hfin, hc.ne'])

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]

/-- Lebesgue differentiation in the Vitali-family formulation. -/
theorem differentiation_average (v : VitaliFamily μ) {f : X → ℝ}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun s ↦ ⨍ y in s, f y ∂μ) (v.filterAt x) (𝓝 (f x)) :=
  v.ae_tendsto_average hf

/-- The Lebesgue density theorem in the Vitali-family formulation. -/
theorem density (v : VitaliFamily μ) {S : Set X} (hS : MeasurableSet S) :
    ∀ᵐ x ∂μ, Tendsto (fun s ↦ μ (S ∩ s) / μ s) (v.filterAt x)
      (𝓝 (S.indicator (1 : X → ℝ≥0∞) x)) :=
  v.ae_tendsto_measure_inter_div_of_measurableSet hS

end Axler.Chapter04
