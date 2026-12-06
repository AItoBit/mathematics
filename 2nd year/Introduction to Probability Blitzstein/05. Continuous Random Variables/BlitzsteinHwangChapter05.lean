module
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Blitzstein and Hwang, Introduction to Probability, Chapter 5 -/

@[expose] public section

namespace BlitzsteinHwang.Chapter05

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section Density

theorem density_normalization (f : ℝ → ℝ≥0∞)
    [IsProbabilityMeasure ((volume : Measure ℝ).withDensity f)] :
    (∫⁻ x, f x) = 1 := by
  simpa only [Measure.restrict_univ] using
    (withDensity_apply (μ := (volume : Measure ℝ)) f MeasurableSet.univ).symm.trans
      (measure_univ (μ := (volume : Measure ℝ).withDensity f))

theorem density_event (f : ℝ → ℝ≥0∞) {A : Set ℝ} (hA : MeasurableSet A) :
    (volume : Measure ℝ).withDensity f A = ∫⁻ x in A, f x :=
  withDensity_apply f hA

theorem density_cdf (f : ℝ → ℝ≥0∞)
    [IsProbabilityMeasure ((volume : Measure ℝ).withDensity f)] (x : ℝ) :
    cdf ((volume : Measure ℝ).withDensity f) x = (∫⁻ t in Iic x, f t).toReal := by
  rw [cdf_eq_real, measureReal_def, density_event f measurableSet_Iic]

theorem continuous_lotus (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hfinite : ∀ᵐ x ∂(volume : Measure ℝ), f x < ∞) (g : ℝ → ℝ) :
    (∫ x, g x ∂(volume : Measure ℝ).withDensity f) = ∫ x, (f x).toReal * g x :=
  integral_withDensity_eq_integral_toReal_smul hf hfinite g

end Density

section Uniform

noncomputable def uniformInterval (a b : ℝ) : Measure ℝ :=
  (volume : Measure ℝ)[|Icc a b]

theorem uniform_interval_probability {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (uniformInterval a b) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

theorem uniform_interval_cdf {a b : ℝ} (h : a < b) (x : ℝ) :
    cdf (uniformInterval a b) x = max (min b x - a) 0 / (b - a) := by
  let : IsProbabilityMeasure (uniformInterval a b) := uniform_interval_probability h
  have hi : Icc a b ∩ Iic x = Icc a (min b x) := by ext t; simp [and_assoc]
  rw [cdf_eq_real, measureReal_def, uniformInterval, cond_apply measurableSet_Icc,
    hi, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    Real.volume_real_Icc_of_le h.le, Real.volume_real_Icc]
  ring

open scoped Classical in
theorem uniform_interval_density (a b x : ℝ) :
    MeasureTheory.pdf.uniformPDF (Icc a b) x = if x ∈ Icc a b then (ENNReal.ofReal (b - a))⁻¹ else 0 := by
  simp only [MeasureTheory.pdf.uniformPDF_ite, Real.volume_Icc]

/-- Inverse-transform sampling from a standard uniform, given a measurable inverse
whose sublevel sets agree almost everywhere with the CDF thresholds. -/
theorem inverse_transform (P : Measure ℝ) [IsProbabilityMeasure P] (Q : ℝ → ℝ)
    (hQ : Measurable Q)
    (hInv : ∀ x, Q ⁻¹' Iic x =ᵐ[uniformInterval 0 1] Iic (cdf P x)) :
    (uniformInterval 0 1).map Q = P := by
  let : IsProbabilityMeasure (uniformInterval 0 1) := uniform_interval_probability zero_lt_one
  let : IsProbabilityMeasure ((uniformInterval 0 1).map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hQ measurableSet_Iic,
    measure_congr (hInv x), ← measureReal_def, ← cdf_eq_real,
    uniform_interval_cdf zero_lt_one, min_eq_right (cdf_le_one P x), sub_zero, sub_zero,
    max_eq_left (cdf_nonneg P x), div_one]

open intervalIntegral in
theorem uniform_interval_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (h : a < b) (hX : pdf.IsUniform X (Icc a b) P) :
    (∫ ω, X ω ∂P) = (a + b) / 2 := by
  rw [hX.integral_eq, Real.volume_Icc, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.le), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h.le, integral_id]
  field_simp [sub_ne_zero.mpr (ne_of_gt h)]
  ring

/-- Forward transform when the measurable quantile is a right inverse
almost everywhere on the standard uniform law. -/
theorem probability_integral_transform (P : Measure ℝ) [IsProbabilityMeasure P] (Q : ℝ → ℝ)
    (hQ : Measurable Q)
    (hInv : ∀ x, Q ⁻¹' Iic x =ᵐ[uniformInterval 0 1] Iic (cdf P x))
    (hRight : (fun u => cdf P (Q u)) =ᵐ[uniformInterval 0 1] id) :
    P.map (cdf P) = uniformInterval 0 1 := by
  calc
    _ = ((uniformInterval 0 1).map Q).map (cdf P) :=
      congrArg (Measure.map (cdf P)) (inverse_transform P Q hQ hInv).symm
    _ = _ := by
      rw [Measure.map_map (monotone_cdf P).measurable hQ]
      exact (Measure.map_congr hRight).trans Measure.map_id

end Uniform

section Normal

theorem normal_density_mass (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (A : Set ℝ) :
    gaussianReal m v A = ENNReal.ofReal (∫ x in A, gaussianPDFReal m v x) :=
  gaussianReal_apply_eq_integral m hv A

theorem normal_cdf_integral (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x = ∫ t in Iic x, gaussianPDFReal m v t := by
  rw [cdf_eq_real, measureReal_def, normal_density_mass m hv, ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _

theorem normal_mean (m : ℝ) (v : ℝ≥0) :
    (∫ x, x ∂gaussianReal m v) = m :=
  integral_id_gaussianReal

theorem normal_variance (m : ℝ) (v : ℝ≥0) :
    variance id (gaussianReal m v) = v :=
  variance_id_gaussianReal

theorem standard_normal_affine (m s : ℝ) :
    (gaussianReal 0 1).map (fun x => s * x + m) =
      gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s)) := by
  calc
    _ = ((gaussianReal 0 1).map (fun x : ℝ => s * x)).map (fun x : ℝ => x + m) :=
      (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = _ := by rw [gaussianReal_map_const_mul, gaussianReal_map_add_const]; simp

theorem normal_cdf_standardized (m : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    cdf (gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s))) x =
      cdf (gaussianReal 0 1) ((x - m) / s) := by
  have hpre : (fun y : ℝ => s * y + m) ⁻¹' Iic x = Iic ((x - m) / s) := by
    ext y
    simp only [mem_preimage, mem_Iic, le_div_iff₀ hs]
    rw [mul_comm y s]
    constructor <;> intro h <;> linarith
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, ← standard_normal_affine m s,
    Measure.map_apply (by fun_prop) measurableSet_Iic, hpre, ← measureReal_def]

end Normal

section Exponential

theorem exponential_density (r : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    expMeasure r A = ∫⁻ x in A, exponentialPDF r x :=
  withDensity_apply _ hA

theorem exponential_mean {r : ℝ} (hr : 0 < r) :
    (∫ x, x ∂expMeasure r) = 1 / r := by
  change (∫ x, x ∂(volume : Measure ℝ).withDensity (exponentialPDF r)) = _
  have hmeas : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [continuous_lotus _ hmeas (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top) (fun x : ℝ => x)]
  change (∫ x, (exponentialPDF r x).toReal * x) = _
  have he (x : ℝ) : (exponentialPDF r x).toReal * x =
      (Ici (0 : ℝ)).indicator (fun x => r * (x * Real.exp (-(r * x)))) x := by
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity),
        indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
      ring
    · rw [exponentialPDF_of_neg (lt_of_not_ge hx), indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx)]
      simp
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
  have hs := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hr
  have hg : Real.Gamma 2 = 1 := by norm_num [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [hg] at hs
  rw [hs]
  field_simp

theorem exponential_cdf {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cdf (expMeasure r) x = if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0 :=
  cdf_expMeasure_eq hr x

theorem exponential_survival {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (expMeasure r).real (Ioi t) = Real.exp (-(r * t)) := by
  let : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    exponential_cdf hr]
  simp [ht]

theorem exponential_survival_product {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure r).real (Ioi (s + t)) =
      (expMeasure r).real (Ioi s) * (expMeasure r).real (Ioi t) := by
  rw [exponential_survival hr (add_nonneg hs ht), exponential_survival hr hs,
    exponential_survival hr ht, ← Real.exp_add]
  congr 1
  ring

/-- §5.5, the memoryless law on strict survival events. -/
theorem exponential_memoryless {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((expMeasure r)[|Ioi s]).real (Ioi (s + t)) = (expMeasure r).real (Ioi t) := by
  have hI : Ioi s ∩ Ioi (s + t) = Ioi (s + t) :=
    inter_eq_right.mpr (Ioi_subset_Ioi (le_add_of_nonneg_right ht))
  rw [measureReal_def, cond_apply measurableSet_Ioi, hI, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    exponential_survival_product hr hs ht, ← mul_assoc, inv_mul_cancel₀, one_mul]
  rw [exponential_survival hr hs]
  exact Real.exp_ne_zero _

/-- If survival through time `t` is the zero-count event, its probability is the
Poisson mass at zero for rate times elapsed time. -/
theorem poisson_first_wait_survival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (rate time : ℝ≥0) {N : Ω → ℕ} (wait : Ω → ℝ)
    (hN : HasLaw N (poissonMeasure (rate * time)) P)
    (hEvent : {ω | (time : ℝ) < wait ω} = N ⁻¹' {0}) :
    P.real {ω | (time : ℝ) < wait ω} = Real.exp (-(rate * time : ℝ)) := by
  rw [hEvent, measureReal_def, ← Measure.map_apply_of_aemeasurable hN.aemeasurable
    (measurableSet_singleton (0 : ℕ)), hN.map_eq, ← measureReal_def,
    poissonMeasure_real_singleton]
  simp

end Exponential
end BlitzsteinHwang.Chapter05
