import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Axler, Measure, Integration & Real Analysis, Chapter 3 -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Axler.Chapter03

variable {X : Type*} [MeasurableSpace X]

/-- Theorem 3.11, monotone convergence for nonnegative functions. -/
theorem monotone_convergence (μ : Measure X) {f : ℕ → X → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hm : Monotone f) :
    (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ :=
  lintegral_iSup hf hm

/-- Exercise 3A.2, including measurable spaces without measurable singletons. -/
theorem dirac_evaluation {f : X → ℝ≥0∞} (hf : Measurable f) (c : X) :
    (∫⁻ x, f x ∂Measure.dirac c) = f c :=
  lintegral_dirac' c hf

/-- Exercise 3A.3. -/
theorem integral_pos_iff_positive_set (μ : Measure X)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (0 < ∫⁻ x, f x ∂μ) ↔ 0 < μ {x | 0 < f x} := by
  simpa [Function.support, pos_iff_ne_zero] using (lintegral_pos_iff_support (μ := μ) hf)

/-- Example 3.6 and Exercise 3A.5. -/
theorem counting_integral {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.count) = ∑' x, f x :=
  lintegral_count' hf

/-- Fatou's lemma. -/
theorem fatou (μ : Measure X) {f : ℕ → X → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) :
    (∫⁻ x, liminf (fun n ↦ f n x) atTop ∂μ) ≤
      liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le hf

/-- Theorem 3.31, dominated convergence for real-valued functions. -/
theorem dominated_convergence (μ : Measure X) {F : ℕ → X → ℝ} {f : X → ℝ}
    (g : X → ℝ) (hm : ∀ n, AEStronglyMeasurable (F n) μ)
    (hg : Integrable g μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ g x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence g hm hg hb hl

/-- Exercise 3B.1. A moving singleton has constant counting integral but
converges pointwise to zero. -/
theorem moving_singleton :
    ∃ F : ℕ → ℕ → ℝ≥0∞,
      (∀ n, Measurable (F n)) ∧
      (∀ m, Tendsto (fun n ↦ F n m) atTop (𝓝 0)) ∧
      (∀ n, (∫⁻ m, F n m ∂Measure.count) = 1) := by
  refine ⟨fun n m ↦ if m = n then 1 else 0, fun _ ↦ measurable_of_countable _, ?_, ?_⟩
  · intro m
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop m] with n hn
    simp [ne_of_lt hn]
  · intro n
    rw [lintegral_count]
    exact tsum_eq_single n (fun m hm ↦ if_neg hm) |>.trans (if_pos rfl)

end Axler.Chapter03
