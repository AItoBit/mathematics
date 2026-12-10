import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected results from Casella and Berger, *Statistical Inference*, Chapter 10. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace CasellaBerger.Chapter10

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'}

/-- Mean-squared error is the variance plus squared bias. -/
theorem mse_eq_variance_add_bias_sq [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : MemLp W 2 P) (θ : ℝ) :
    (∫ x, (W x - θ)^2 ∂P) = Var[W; P] + (P[W] - θ)^2 := by
  let m := P[W]
  have hint : Integrable W P := hW.integrable (by norm_num)
  have hcenter : Integrable (fun x ↦ W x - m) P := hint.sub (integrable_const _)
  have hsq : Integrable (fun x ↦ (W x - m)^2) P :=
    (hW.sub (memLp_const m)).integrable_sq
  have hzero : (∫ x, W x - m ∂P) = 0 := by
    rw [integral_sub hint (integrable_const _)]
    simp [m]
  have he (x : Ω) : (W x - θ)^2 =
      (W x - m)^2 + (2 * (m - θ) * (W x - m) + (m - θ)^2) := by ring
  simp_rw [he]
  have hrest : Integrable (fun x ↦ 2 * (m - θ) * (W x - m) + (m - θ)^2) P :=
    (hcenter.const_mul _).add (integrable_const _)
  rw [integral_add hsq hrest,
    integral_add (hcenter.const_mul _) (integrable_const _), integral_const_mul, hzero,
    mul_zero, zero_add, integral_const, ← variance_eq_integral hW.aemeasurable]
  simp [m]

/-- Theorem 10.1.3, with observation spaces allowed to vary with sample size.
It is pointwise at the parameter value `θ`. -/
theorem consistency_of_variance_bias {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    (μ : (n : ℕ) → Measure (S n)) [∀ n, IsProbabilityMeasure (μ n)]
    (W : (n : ℕ) → S n → ℝ) (θ : ℝ) (hW : ∀ n, MemLp (W n) 2 (μ n))
    (hv : Tendsto (fun n ↦ Var[W n; μ n]) atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (∫ x, W n x ∂μ n) - θ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (μ n).real {x | ε ≤ |W n x - θ|}) atTop (𝓝 0) := by
  have hM : Tendsto (fun n ↦ ∫ x, (W n x - θ)^2 ∂μ n) atTop (𝓝 0) := by
    simp_rw [mse_eq_variance_add_bias_sq (hW _)]
    simpa using hv.add (hb.pow 2)
  have hbound (n : ℕ) :
      (μ n).real {x | ε ≤ |W n x - θ|} ≤ (∫ x, (W n x - θ)^2 ∂μ n) / ε^2 := by
    have he : {x | ε ≤ |W n x - θ|} = {x | ε^2 ≤ (W n x - θ)^2} := by
      ext x
      change ε ≤ |W n x - θ| ↔ ε^2 ≤ (W n x - θ)^2
      rw [← sq_abs (W n x - θ)]
      exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
    rw [he, le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg (W n x - θ))
      ((hW n).sub (memLp_const θ)).integrable_sq _
  exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hbound
    (by simpa using hM.div_const (ε^2))

/-- Theorem 10.1.5 on a common probability space. -/
theorem affine_consistency [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ}
    (hW : TendstoInMeasure P W atTop (fun _ ↦ θ))
    (hm : ∀ n, AEMeasurable (W n) P) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0)) :
    TendstoInMeasure P (fun n x ↦ a n * W n x + b n) atTop (fun _ ↦ θ) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (by fun_prop)).mpr
  intro ns hns
  obtain ⟨nt, hnt, hw⟩ := (hW.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨nt, hnt, ?_⟩
  filter_upwards [hw] with x hx
  have hh := hns.tendsto_atTop.comp hnt.tendsto_atTop
  simpa using ((ha.comp hh).mul hx).add (hb.comp hh)

/-- Asymptotic relative efficiency of the first estimator with respect
to the second, given their respective asymptotic variances. -/
noncomputable def relativeEfficiency (v₁ v₂ : ℝ) : ℝ := v₂ / v₁

theorem relative_efficiency_gt_one {v₁ v₂ : ℝ} (h : 0 < v₁) :
    1 < relativeEfficiency v₁ v₂ ↔ v₁ < v₂ := by
  simp [relativeEfficiency, lt_div_iff₀ h]

/-- The sample mean's change under replacement of one observation. -/
theorem sample_mean_single_replacement {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (i : I) (z : ℝ) :
    (∑ j, Function.update x i z j) / (Fintype.card I : ℝ) =
      (∑ j, x j) / (Fintype.card I : ℝ) + (z - x i) / (Fintype.card I : ℝ) := by
  have he : (∑ j, (Function.update x i z j - x j)) = z - x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  rw [Finset.sum_sub_distrib] at he
  rw [← add_div]
  congr 1
  linarith

/-- Huber's clipped score for a nonnegative tuning constant. -/
def huberScore (k r : ℝ) : ℝ := max (-k) (min k r)

theorem huber_score_bounded {k : ℝ} (hk : 0 ≤ k) (r : ℝ) :
    |huberScore k r| ≤ k := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem huber_score_central {k r : ℝ} (hr : |r| ≤ k) : huberScore k r = r := by
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  simp [huberScore, min_eq_right hu, max_eq_right hl]

/-- Studentization preserves a distributional limit when the estimated
relative scale tends to one in probability. -/
theorem studentized_limit [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Z : Ω' → ℝ} {W S : ℕ → Ω → ℝ}
    (hW : TendstoInDistribution W atTop Z (fun _ ↦ P) Q)
    (hS : TendstoInMeasure P S atTop (fun _ ↦ 1))
    (hm : ∀ n, AEMeasurable (S n) P) :
    TendstoInDistribution (fun n x ↦ W n x / S n x) atTop Z (fun _ ↦ P) Q := by
  have hinv : TendstoInMeasure P (fun n x ↦ (S n x)⁻¹) atTop (fun _ ↦ (1 : ℝ)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (by fun_prop)).mpr
    intro ns hns
    obtain ⟨nt, hnt, hw⟩ := (hS.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨nt, hnt, ?_⟩
    filter_upwards [hw] with x hx
    simpa using hx.inv₀ one_ne_zero
  simpa only [div_eq_mul_inv, mul_one] using
    hW.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop) hinv (by fun_prop)

/-- The quadratic-remainder step of the scalar likelihood-ratio limit.
A standard-normal `Z` gives a chi-square limit with one degree of freedom. -/
theorem likelihood_ratio_quadratic_limit [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Z : Ω' → ℝ} {W I L : ℕ → Ω → ℝ}
    (hW : TendstoInDistribution W atTop Z (fun _ ↦ P) Q)
    (hI : TendstoInMeasure P I atTop (fun _ ↦ 1))
    (hmI : ∀ n, AEMeasurable (I n) P) (hmL : ∀ n, AEMeasurable (L n) P)
    (hr : TendstoInMeasure P (L - fun n x ↦ W n x ^ 2 * I n x) atTop 0) :
    TendstoInDistribution L atTop (fun x ↦ Z x ^ 2) (fun _ ↦ P) Q := by
  have hh : TendstoInDistribution (fun n x ↦ W n x ^ 2 * I n x) atTop
      (fun x ↦ Z x ^ 2) (fun _ ↦ P) Q := by
    have hraw : TendstoInDistribution (fun n x ↦ W n x ^ 2 * I n x) atTop
        (fun x ↦ Z x ^ 2 * 1) (fun _ ↦ P) Q :=
      hW.continuous_comp_prodMk_of_tendstoInMeasure_const
        (g := fun z : ℝ × ℝ ↦ z.1 ^ 2 * z.2) (by fun_prop) hI hmI
    simpa only [mul_one] using hraw
  exact tendstoInDistribution_of_tendstoInMeasure_sub L _ hh hr hmL

/-- The one-degree-of-freedom chi-square law as the square of a standard normal. -/
noncomputable def chiSquareOne : Measure ℝ :=
  (gaussianReal 0 1).map (fun z ↦ z ^ 2)

/-- The limit variable in the scalar quadratic reduction has the stated chi-square law. -/
theorem standard_normal_square_law {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) Q) :
    HasLaw (fun x ↦ Z x ^ 2) chiSquareOne Q := by
  have hsq : HasLaw (fun z : ℝ ↦ z ^ 2) chiSquareOne (gaussianReal 0 1) :=
    ⟨by fun_prop, rfl⟩
  exact hsq.comp hZ

/-- The Portmanteau event-probability consequence of a distributional limit. -/
theorem event_probability_limit [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {W : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hW : TendstoInDistribution W atTop Z (fun _ ↦ P) Q)
    {A : Set ℝ} (hA : MeasurableSet A) (hbd : Q.map Z (frontier A) = 0) :
    Tendsto (fun n ↦ P (W n ⁻¹' A)) atTop (𝓝 (Q (Z ⁻¹' A))) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW.tendsto hbd
  change Tendsto (fun n ↦ P.map (W n) A) atTop (𝓝 (Q.map Z A)) at h
  simpa only [Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable _) hA,
    Measure.map_apply_of_aemeasurable hW.aemeasurable_limit hA] using h

/-- Pointwise Wald coverage: `r` is positive standard-error scale and `s`
is its estimated relative multiplier. The cutoff is calibrated under N(0,1). -/
theorem wald_interval_coverage [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) Q) {W S : ℕ → Ω → ℝ}
    (θ z : ℝ) (hz : 0 ≤ z) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hpos : ∀ n x, 0 < S n x)
    (hW : TendstoInDistribution (fun n x ↦ (W n x - θ) / r n) atTop Z (fun _ ↦ P) Q)
    (hS : TendstoInMeasure P S atTop (fun _ ↦ 1)) (hm : ∀ n, AEMeasurable (S n) P) :
    Tendsto (fun n ↦ P {x | θ ∈ Icc (W n x - z * (r n * S n x))
                                   (W n x + z * (r n * S n x))})
      atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  let V n x := ((W n x - θ) / r n) / S n x
  have hv : TendstoInDistribution V atTop Z (fun _ ↦ P) Q := studentized_limit hW hS hm
  have hn : -z ≤ z := by linarith
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hbd : Q.map Z (frontier (Icc (-z) z)) = 0 := by
    rw [hZ.map_eq, frontier_Icc hn]
    rw [show ({-z, z} : Set ℝ) = {-z} ∪ {z} from by ext t; simp [or_comm]]
    exact measure_union_null (measure_singleton (-z)) (measure_singleton z)
  have ht := event_probability_limit hv measurableSet_Icc hbd
  rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Icc, hZ.map_eq] at ht
  have he (n : ℕ) : V n ⁻¹' Icc (-z) z =
      {x | θ ∈ Icc (W n x - z * (r n * S n x)) (W n x + z * (r n * S n x))} := by
    ext x
    change -z ≤ ((W n x - θ) / r n) / S n x ∧ ((W n x - θ) / r n) / S n x ≤ z ↔
      W n x - z * (r n * S n x) ≤ θ ∧ θ ≤ W n x + z * (r n * S n x)
    rw [le_div_iff₀ (hpos n x), div_le_iff₀ (hpos n x), le_div_iff₀ (hr n),
      div_le_iff₀ (hr n)]
    constructor <;> intro h <;> constructor <;> nlinarith only [h.1, h.2]
  simpa only [he] using ht

end CasellaBerger.Chapter10
