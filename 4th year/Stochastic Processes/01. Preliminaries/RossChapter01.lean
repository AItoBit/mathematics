import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped BigOperators Topology ProbabilityTheory

namespace Ross.Chapter01

variable {Ω : Type*} [MeasurableSpace Ω]

theorem boole (μ : Measure Ω) (A : ℕ → Set Ω) :
    μ (⋃ i, A i) ≤ ∑' i, μ (A i) := measure_iUnion_le A

theorem total_probability (μ : Measure Ω) [IsProbabilityMeasure μ] {B : Set Ω}
    (hB : MeasurableSet B) (A : Set Ω) :
    μ[A|B] * μ B + μ[A|Bᶜ] * μ Bᶜ = μ A := cond_add_cond_compl_eq hB μ

theorem bayes (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ[A|B] = (μ B)⁻¹ * μ[B|A] * μ A :=
  cond_eq_inv_mul_cond_mul hB hA μ

/-- Problem 1.1, the tail integral for a nonnegative integrable variable. -/
theorem mean_from_tail (μ : Measure Ω) {X : Ω → ℝ}
    (hX : Integrable X μ) (hn : 0 ≤ᵐ[μ] X) :
    (∫ ω, X ω ∂μ) = ∫ t in Ioi 0, μ.real {ω | t < X ω} :=
  hX.integral_eq_integral_meas_lt hn

theorem exponential_memoryless (r s t : ℝ) :
    Real.exp (-r * (s + t)) / Real.exp (-r * s) = Real.exp (-r * t) := by
  rw [mul_add, Real.exp_add, mul_comm, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

/-- Problem 1.15(b), the event equivalence for the uniform-to-exponential transform. -/
theorem neg_log_le_iff {u : ℝ} (hu : 0 < u) (t : ℝ) :
    -Real.log u ≤ t ↔ Real.exp (-t) ≤ u := by
  rw [← Real.log_le_log_iff (Real.exp_pos _) hu, Real.log_exp]
  constructor <;> intro h <;> linarith

/-- Problem 1.12 in terms of the mean and second moment. -/
theorem bounded_variance_from_moments (a m q : ℝ) (h : q ≤ a * m) :
    q - m ^ 2 ≤ a ^ 2 / 4 := by nlinarith [sq_nonneg (m - a / 2)]

/-- Problem 1.12, for a variable supported almost surely on [0,a]. -/
theorem bounded_variance (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {a : ℝ} (hi : Integrable X μ) (hq : Integrable (fun x => X x ^ 2) μ)
    (hX : ∀ᵐ x ∂μ, X x ∈ Icc 0 a) :
    (∫ x, X x ^ 2 ∂μ) - (∫ x, X x ∂μ) ^ 2 ≤ a ^ 2 / 4 := by
  apply bounded_variance_from_moments
  rw [← integral_const_mul]
  apply integral_mono_ae hq (hi.const_mul a)
  filter_upwards [hX] with x hx
  simpa only [pow_two] using mul_le_mul_of_nonneg_right hx.2 hx.1

/-- Problem 1.23(a–b), the roots of the first-step equation. -/
theorem hitting_equation_roots (p a : ℝ) (hp : p ≠ 1)
    (ha : a = p + (1 - p) * a ^ 2) :
    a = 1 ∨ a = p / (1 - p) := by
  have hz : (a - 1) * ((1 - p) * a - p) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hp))).mpr
    linarith

/-- Problem 1.25, the absorbing-boundary first-step recurrence solution. -/
theorem fair_ruin_time_recurrence (k x : ℝ) :
    x * (k - x) = 1 + ((x - 1) * (k - (x - 1)) + (x + 1) * (k - (x + 1))) / 2 := by
  ring

/-- The real strong law from the chapter's appendix. -/
theorem strong_law (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hi : Integrable (X 0) μ) (hd : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hs : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / n)
      atTop (𝓝 (∫ ω, X 0 ω ∂μ)) :=
  strong_law_ae_real X hi hd hs

end Ross.Chapter01
