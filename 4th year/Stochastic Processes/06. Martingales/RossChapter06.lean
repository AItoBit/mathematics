import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Tactic

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace Ross.Chapter06

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {𝓕 : Filtration ℕ m} {X : ℕ → Ω → ℝ}

theorem martingale_of_one_step [IsProbabilityMeasure μ]
    (ha : Adapted 𝓕 X) (hi : ∀ n, Integrable (X n) μ)
    (h : ∀ n, X n =ᵐ[μ] μ[X (n + 1)|𝓕 n]) : Martingale X 𝓕 μ :=
  martingale_nat ha hi h

/-- Optional sampling between ordered, bounded stopping times. -/
theorem bounded_optional_sampling [IsProbabilityMeasure μ] [SigmaFiniteFiltration μ 𝓕]
    (hX : Martingale X 𝓕 μ) {τ σ : Ω → ℕ}
    (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ) (hle : τ ≤ σ)
    {N : ℕ} (hN : ∀ ω, σ ω ≤ N) :
    (∫ ω, stoppedValue X τ ω ∂μ) = ∫ ω, stoppedValue X σ ω ∂μ := by
  apply le_antisymm (hX.submartingale.expected_stoppedValue_mono hτ hσ hle hN)
  have h := hX.neg.submartingale.expected_stoppedValue_mono hτ hσ hle hN
  simpa only [stoppedValue, Pi.neg_apply, integral_neg, neg_le_neg_iff] using h

theorem submartingale_convergence [IsProbabilityMeasure μ]
    (hX : Submartingale X 𝓕 μ) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hb : ∀ n, eLpNorm (X n) 1 μ ≤ C) :
    ∃ Y : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
  refine ⟨𝓕.limitProcess X μ, ?_⟩
  exact hX.ae_tendsto_limitProcess (R := C.toNNReal) (by simpa [ENNReal.coe_toNNReal hC] using hb)

/-- Problem 6.2, the orthogonal-increment variance recursion in moment form. -/
theorem variance_increment_sum (V D : ℕ → ℝ) (h₀ : V 0 = 0)
    (hs : ∀ n, V (n + 1) = V n + D n) (n : ℕ) :
    V n = ∑ i ∈ Finset.range n, D i := by
  induction n with
  | zero => simpa using h₀
  | succ n ih => rw [hs, Finset.sum_range_succ, ih]

/-- Problem 6.3, the normalization of a one-step branching mean. -/
theorem branching_normalized_step (m x y : ℝ) (hm : m ≠ 0) (n : ℕ)
    (h : y = m * x) : y / m ^ (n + 1) = x / m ^ n := by
  rw [h, pow_succ]
  field_simp
  ring

/-- Problem 6.4, the conditional-mean identity for the exponential walk martingale. -/
theorem random_walk_exponential_step (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p + q = 1) (x : ℤ) :
    p * (q / p) ^ (x + 1) + q * (q / p) ^ (x - 1) = (q / p) ^ x := by
  have hn : q / p ≠ 0 := div_ne_zero hq hp
  rw [zpow_add₀ hn, zpow_sub₀ hn]
  simp only [zpow_one]
  have ha : p * (q / p) = q := by field_simp
  have hb : q / (q / p) = p := by field_simp
  rw [show p * ((q / p) ^ x * (q / p)) = (q / p) ^ x * (p * (q / p)) by ring,
    show q * ((q / p) ^ x / (q / p)) = (q / p) ^ x * (q / (q / p)) by ring,
    ha, hb, ← mul_add, add_comm q p, h, mul_one]

/-- The exponential Chernoff bound at the optimizing Azuma parameter. -/
theorem azuma_exponent (a V : ℝ) (hV : V ≠ 0) :
    Real.exp (-(a / V) * a + (a / V) ^ 2 * V / 2) =
      Real.exp (-(a ^ 2 / (2 * V))) := by
  congr 1
  field_simp
  ring

end Ross.Chapter06
