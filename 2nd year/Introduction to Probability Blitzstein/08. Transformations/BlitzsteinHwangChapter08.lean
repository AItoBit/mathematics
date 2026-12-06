module
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Blitzstein and Hwang, Introduction to Probability, Chapter 8 -/

@[expose] public section

namespace BlitzsteinHwang.Chapter08

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

section ChangeOfVariables

/-- §8.1. The derivative belongs to the inverse transformation. -/
theorem transform_density_one_dim (inverse : ℝ ≃ᵐ ℝ) (D f : ℝ → ℝ)
    (hD : ∀ x, HasDerivAt inverse (D x) x) (hf : 0 ≤ᵐ[volume] f)
    (hi : Integrable f) {A : Set ℝ} (hA : MeasurableSet A) :
    ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))).map inverse.symm A =
      ENNReal.ofReal (∫ x in A, |D x| * f (inverse x)) :=
  inverse.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul' hA hD hf hi

/-- Multivariate density transformation, in integrated form on measurable sets. -/
theorem transform_density_jacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (inverse : E ≃ᵐ E)
    (D : E → E →L[ℝ] E) (f : E → ℝ) {A : Set E} (hA : MeasurableSet A)
    (hD : ∀ x ∈ A, HasFDerivWithinAt inverse (D x) A x)
    (hf : ∀ᵐ x ∂μ, x ∈ inverse '' A → 0 ≤ f x) (hi : IntegrableOn f (inverse '' A) μ) :
    (μ.withDensity (fun x => ENNReal.ofReal (f x))).map inverse.symm A =
      ENNReal.ofReal (∫ x in A, |(D x).det| * f (inverse x) ∂μ) :=
  MeasurableEquiv.withDensity_ofReal_map_symm_apply_eq_integral_abs_det_fderiv_mul μ hA inverse hf hi hD

theorem transform_density_one_dim_on (inverse : ℝ ≃ᵐ ℝ) (D f : ℝ → ℝ)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hD : ∀ x ∈ A, HasDerivWithinAt inverse (D x) A x)
    (hf : ∀ᵐ x, x ∈ inverse '' A → 0 ≤ f x) (hi : IntegrableOn f (inverse '' A)) :
    ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))).map inverse.symm A =
      ENNReal.ofReal (∫ x in A, |D x| * f (inverse x)) :=
  inverse.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul hA hf hi hD

end ChangeOfVariables

section Convolution

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

theorem independent_sum_convolution [IsFiniteMeasure P] {X Y : Ω → ℝ} (h : IndepFun X Y P)
    (hX : Measurable X) (hY : Measurable Y) :
    P.map (X + Y) = (P.map X) ∗ (P.map Y) :=
  h.map_add_eq_map_conv_map₀ hX.aemeasurable hY.aemeasurable

theorem continuous_convolution_density (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (volume.withDensity f) ∗ (volume.withDensity g) =
      volume.withDensity (fun z => ∫⁻ x, f x * g (z - x)) := by
  rw [conv_withDensity_eq_lconvolution hf hg]
  congr 1
  funext z
  simp only [lconvolution_def, sub_eq_add_neg, add_comm]

/-- Discrete convolution as summation over all pairs with the specified sum. -/
theorem discrete_convolution_mass (p q : PMF ℤ) (z : ℤ) :
    (p.bind (fun x => q.map (fun y => x + y))) z = ∑' x, p x * q (z - x) := by
  classical
  rw [PMF.bind_apply]
  apply tsum_congr
  intro x
  congr 1
  rw [PMF.map_apply]
  have h (y : ℤ) : z = x + y ↔ z - x = y := by omega
  simp_rw [h]
  simp

end Convolution

section BetaGamma

theorem beta_density_inside (a b x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    betaPDF a b x =
      ENNReal.ofReal ((1 / beta a b) * x ^ (a - 1) * (1 - x) ^ (b - 1)) :=
  betaPDF_of_pos_lt_one hx hx'

theorem beta_density_normalized {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x, betaPDF a b x) = 1 :=
  lintegral_betaPDF_eq_one ha hb

theorem beta_normalizer_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Complex.betaIntegral a b).re = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) :=
  (beta_eq_betaIntegralReal a b ha hb).symm

theorem gamma_density_normalized {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ x, gammaPDF a r x) = 1 :=
  lintegral_gammaPDF_eq_one ha hr

theorem gamma_factorial (n : ℕ) : Real.Gamma ((n : ℝ) + 1) = n.factorial :=
  Real.Gamma_nat_eq_factorial n

theorem gamma_recurrence {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1) = a * Real.Gamma a :=
  Real.Gamma_add_one ha.ne'

theorem gamma_shape_one (r : ℝ) : gammaMeasure 1 r = expMeasure r := rfl

theorem gamma_cdf_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    cdf (gammaMeasure a r) x = ∫ t in Iic x, gammaPDFReal a r t :=
  cdf_gammaMeasure_eq_integral ha hr x

/-- The likelihood-weighted beta density, before posterior normalization. -/
theorem beta_update_kernel (a b : ℝ) (s f : ℕ) (x : ℝ) (hx : 0 < x) (hx' : x < 1)
    (ha : 0 < a) (hb : 0 < b) :
    betaPDFReal a b x * x ^ s * (1 - x) ^ f =
      (beta (a + s) (b + f) / beta a b) * betaPDFReal (a + s) (b + f) x := by
  simp only [betaPDFReal, ite_eq_left (And.intro hx hx')]
  have hnew : beta (a + s) (b + f) ≠ 0 := (beta_pos (by positivity) (by positivity)).ne'
  rw [show a + (s : ℝ) - 1 = (a - 1) + s by ring,
    show b + (f : ℝ) - 1 = (b - 1) + f by ring, Real.rpow_add hx,
    Real.rpow_add (sub_pos.mpr hx'), Real.rpow_natCast, Real.rpow_natCast]
  field_simp

theorem gamma_mean {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, x ∂gammaMeasure a r) = a / r := by
  unfold gammaMeasure
  have hf : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hf
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x : ℝ => x)]
  have hpt (x : ℝ) : (gammaPDF a r x).toReal • x =
      (Ici (0 : ℝ)).indicator (fun t => (r ^ a / Real.Gamma a) *
        (t ^ ((a + 1) - 1) * Real.exp (-(r * t)))) x := by
    by_cases h : x ∈ Ici (0 : ℝ)
    · have hx : 0 ≤ x := h
      rw [gammaPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity), indicator_of_mem h,
        smul_eq_mul]
      rcases eq_or_lt_of_le hx with hzero | hpos
      · subst x
        simp [Real.zero_rpow ha.ne']
      · rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        ring
    · rw [gammaPDF_of_neg (lt_of_not_ge h), indicator_of_notMem h, ENNReal.toReal_zero, zero_smul]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr,
    Real.Gamma_add_one ha.ne', one_div, Real.inv_rpow hr.le, Real.rpow_add hr, Real.rpow_one]
  have hp : r ^ a ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hg : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

/-- The density factorization for the sum and ratio coordinates.
The factor `t` is the absolute Jacobian of the inverse coordinate map. -/
theorem beta_gamma_density_factorization (a b r t u : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (ht : 0 < t)
    (hu : 0 < u) (hu' : u < 1) :
    t * gammaPDFReal a r (t * u) * gammaPDFReal b r (t * (1-u)) =
      gammaPDFReal (a+b) r t * betaPDFReal a b u := by
  have h₁ : 0 ≤ t * u := (mul_pos ht hu).le
  have h₂ : 0 ≤ t * (1-u) := (mul_pos ht (sub_pos.mpr hu')).le
  simp only [gammaPDFReal, betaPDFReal, ite_eq_left h₁, ite_eq_left h₂,
    ite_eq_left ht.le, ite_eq_left (And.intro hu hu'), beta]
  rw [Real.mul_rpow ht.le hu.le, Real.mul_rpow ht.le (sub_nonneg.mpr hu'.le),
    Real.rpow_add hr]
  rw [show Real.exp (-(r*t)) = Real.exp (-(r * (t*u))) * Real.exp (-(r * (t*(1-u)))) by
    rw [← Real.exp_add]
    congr 1
    ring]
  have htPower : t * t ^ (a-1) * t ^ (b-1) = t ^ (a+b-1) := by
    calc
      _ = t ^ (1 : ℝ) * t ^ (a-1) * t ^ (b-1) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]
        congr 1
        ring
  have hGa := (Real.Gamma_pos_of_pos ha).ne'
  have hGb := (Real.Gamma_pos_of_pos hb).ne'
  have hGab := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  rw [← htPower]
  field_simp

end BetaGamma

section OrderStatistics

theorem binomial_upper_tail (n j : ℕ) (p : I) :
    (binomial n p) (Ici j) =
      ∑ k ∈ (Finset.Iic n).filter (fun k => j ≤ k),
        ENNReal.ofReal ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
  rw [binomial_eq_sum_dirac, Measure.finsetSum_apply _ _ (Ici j), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : j ≤ k <;> simp [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ici, hk]

/-- §8.6, the order-statistic CDF formula from the threshold count.
The order-statistic event and binomial threshold-count law are explicit hypotheses. -/
theorem order_statistic_cdf_from_count {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) {N : Ω → ℕ} (n j : ℕ) (p : I) (x : ℝ)
    (hN : HasLaw N (binomial n p) P) (hEvent : Z ⁻¹' Iic x = N ⁻¹' Ici j) :
    P (Z ⁻¹' Iic x) =
      ∑ k ∈ (Finset.Iic n).filter (fun k => j ≤ k),
        ENNReal.ofReal ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
  rw [hEvent, ← Measure.map_apply_of_aemeasurable hN.aemeasurable measurableSet_Ici,
    hN.map_eq, binomial_upper_tail]

theorem independent_max_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IndepFun X Y P) (x : ℝ) :
    P {ω | max (X ω) (Y ω) ≤ x} = P {ω | X ω ≤ x} * P {ω | Y ω ≤ x} := by
  have he : {ω | max (X ω) (Y ω) ≤ x} = X ⁻¹' Iic x ∩ Y ⁻¹' Iic x := by ext ω; simp
  rw [he]
  exact h.measure_inter_preimage_eq_mul (Iic x) (Iic x) measurableSet_Iic measurableSet_Iic

theorem independent_min_survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IndepFun X Y P) (x : ℝ) :
    P {ω | x < min (X ω) (Y ω)} = P {ω | x < X ω} * P {ω | x < Y ω} := by
  have he : {ω | x < min (X ω) (Y ω)} = X ⁻¹' Ioi x ∩ Y ⁻¹' Ioi x := by ext ω; simp
  rw [he]
  exact h.measure_inter_preimage_eq_mul (Ioi x) (Ioi x) measurableSet_Ioi measurableSet_Ioi

end OrderStatistics
end BlitzsteinHwang.Chapter08
