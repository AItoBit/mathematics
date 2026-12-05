import Mathlib.Probability.CDF
import Mathlib.Probability.StrongLaw

/-!
# Apostol, Calculus II, Chapter 14: calculus of probabilities

Selected results on cumulative distributions, variance, Chebyshev's
inequality, and the strong law for real random variables.
-/

namespace Apostol.Chapter14.CalculusOfProbabilities

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

section Distributions

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- The distribution function takes values in `[0,1]` and is monotone. -/
theorem cdf_bounds_and_monotone :
    (∀ x, 0 ≤ cdf ν x ∧ cdf ν x ≤ 1) ∧ Monotone (cdf ν) :=
  ⟨fun x => ⟨cdf_nonneg ν x, cdf_le_one ν x⟩, monotone_cdf ν⟩

/-- The right-closed, left-open interval probability is a difference of
distribution function values (Theorem 14.2). -/
theorem interval_probability_eq_cdf_sub {a b : ℝ} (hab : a ≤ b) :
    ν.real (Ioc a b) = cdf ν b - cdf ν a := by
  unfold Measure.real
  conv_lhs => rw [← measure_cdf ν]
  rw [StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf ν hab))]

omit [IsProbabilityMeasure ν] in
/-- A cumulative distribution function is right-continuous. -/
theorem cdf_right_continuous (x : ℝ) :
    ContinuousWithinAt (cdf ν) (Ici x) x :=
  (cdf ν).right_continuous x

end Distributions

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The variance is the second moment minus the square of the mean (§14.25). -/
theorem variance_eq_second_moment_sub_mean_sq {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    variance X μ = (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 :=
  variance_eq_sub hX

omit [IsProbabilityMeasure μ] in
/-- Variances add for a finite sum of square-integrable, pairwise
independent variables. -/
theorem variance_sum_of_pairwise_independent {ι : Type*} {s : Finset ι}
    {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hindep : Set.Pairwise (↑s : Set ι) (fun i j => IndepFun (X i) (X j) μ)) :
    variance (∑ i ∈ s, X i) μ = ∑ i ∈ s, variance (X i) μ :=
  IndepFun.variance_sum hX hindep

/-- Chebyshev's bound for the strict deviation event of Theorem 14.11. -/
theorem chebyshev_strict_deviation {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < |X ω - ∫ z, X z ∂μ|} ≤ ENNReal.ofReal (variance X μ / ε ^ 2) := by
  refine le_trans (measure_mono ?_) (meas_ge_le_variance_div_sq hX hε)
  intro ω hω
  change ε < |X ω - ∫ z, X z ∂μ| at hω
  change ε ≤ |X ω - ∫ z, X z ∂μ|
  exact le_of_lt hω

omit [IsProbabilityMeasure μ] in
/-- The strong law discussed in §14.29, in the real-valued formulation
that requires only pairwise independence and a common integrable law. -/
theorem sample_mean_tendsto_ae (X : ℕ → Ω → ℝ) (hX : Integrable (X 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / n)
      atTop (𝓝 (∫ z, X 0 z ∂μ)) :=
  strong_law_ae_real X hX hindep hident

end Moments

end Apostol.Chapter14.CalculusOfProbabilities
