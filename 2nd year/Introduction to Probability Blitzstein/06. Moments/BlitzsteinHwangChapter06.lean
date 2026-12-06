module
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential

/-! # Blitzstein and Hwang, Introduction to Probability, Chapter 6 -/

@[expose] public section

namespace BlitzsteinHwang.Chapter06

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory NNReal unitInterval Topology

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

noncomputable def rawMoment (X : Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, X ω ^ n ∂P

noncomputable def centralMoment (X : Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (X ω - ∫ z, X z ∂P) ^ n ∂P

noncomputable def standardizedMoment (X : Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, ((X ω - ∫ z, X z ∂P) / Real.sqrt (variance X P)) ^ n ∂P

theorem second_central_moment {X : Ω → ℝ} (hX : AEMeasurable X P) :
    centralMoment P X 2 = variance X P :=
  (variance_eq_integral hX).symm

theorem squared_loss_decomposition [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (c : ℝ) :
    (∫ ω, (X ω - c) ^ 2 ∂P) =
      variance X P + ((∫ ω, X ω ∂P) - c) ^ 2 := by
  let Y : Ω → ℝ := fun ω => X ω - c
  have hY : MemLp Y 2 P := hX.sub (memLp_const c)
  have hv : variance Y P = variance X P := variance_sub_const hX.aestronglyMeasurable c
  have hm : (∫ ω, Y ω ∂P) = (∫ ω, X ω ∂P) - c := by
    change (∫ ω, X ω - c ∂P) = _
    rw [integral_sub (hX.integrable (by norm_num)) (integrable_const c)]
    simp
  have hi := variance_eq_sub hY
  rw [hv, hm] at hi
  change _ = (∫ ω, (X ω - c) ^ 2 ∂P) - _ at hi
  linarith

/-- §6.1, the mean is the unique minimizer of mean squared error. -/
theorem mean_minimizes_squared_loss [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (c : ℝ) :
    (∫ ω, (X ω - ∫ z, X z ∂P) ^ 2 ∂P) ≤ (∫ ω, (X ω - c) ^ 2 ∂P) := by
  rw [squared_loss_decomposition P hX, squared_loss_decomposition P hX, sub_self, zero_pow (by decide),
    add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem squared_loss_equality_iff [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (c : ℝ) :
    (∫ ω, (X ω - c) ^ 2 ∂P) = variance X P ↔ c = ∫ ω, X ω ∂P := by
  rw [squared_loss_decomposition P hX]
  constructor
  · intro h
    have hz : ((∫ ω, X ω ∂P) - c) ^ 2 = 0 := by linarith
    have hh := mul_self_eq_zero.mp (by simpa only [pow_two] using hz)
    exact (sub_eq_zero.mp hh).symm
  · intro h
    rw [h, sub_self]
    ring

end Moments

section Samples

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

noncomputable def sampleMean {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω

theorem sample_mean_expectation {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ)
    (hs : s.Nonempty) (hX : ∀ i ∈ s, Integrable (X i) P)
    (m : ℝ) (hm : ∀ i ∈ s, (∫ ω, X i ω ∂P) = m) :
    (∫ ω, sampleMean s X ω ∂P) = m := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  unfold sampleMean
  rw [integral_const_mul, integral_finsetSum s hX]
  simp_rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem sample_mean_variance {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ)
    (hs : s.Nonempty) (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (hi : Set.Pairwise (s : Set ι) fun i j => IndepFun (X i) (X j) P)
    (v : ℝ) (hv : ∀ i ∈ s, variance (X i) P = v) :
    variance (sampleMean s X) P = v / s.card := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hmean : sampleMean s X = fun ω => (s.card : ℝ)⁻¹ * (∑ i ∈ s, X i) ω := by
    funext ω
    simp [sampleMean, Finset.sum_apply]
  rw [hmean]
  rw [variance_const_mul, IndepFun.variance_sum hX hi]
  simp_rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]
  field_simp

end Samples

section MGF

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

theorem mgf_at_zero [IsProbabilityMeasure P] (X : Ω → ℝ) : mgf X P 0 = 1 :=
  mgf_zero

theorem mgf_affine (X : Ω → ℝ) (a b t : ℝ) :
    mgf (fun ω => a * X ω + b) P t = mgf X P (a * t) * Real.exp (t * b) := by
  rw [mgf_add_const, mgf_const_mul]

theorem mgf_derivative_moment {X : Ω → ℝ} (h : 0 ∈ interior (integrableExpSet X P))
    (n : ℕ) : iteratedDeriv n (mgf X P) 0 = rawMoment P X n :=
  iteratedDeriv_mgf_zero h n

theorem mgf_analytic {X : Ω → ℝ} {t : ℝ} (h : t ∈ interior (integrableExpSet X P)) :
    AnalyticAt ℝ (mgf X P) t :=
  analyticAt_mgf h

theorem mgf_independent_sum {X Y : Ω → ℝ} (h : IndepFun X Y P)
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) (t : ℝ) :
    mgf (X + Y) P t = mgf X P t * mgf Y P t :=
  h.mgf_add' hX hY

theorem mgf_independent_finite_sum {ι : Type*} {X : ι → Ω → ℝ}
    (h : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (s : Finset ι) (t : ℝ) :
    mgf (∑ i ∈ s, X i) P t = ∏ i ∈ s, mgf (X i) P t :=
  h.mgf_sum hX s

theorem mgf_determines_law {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (h0 : 0 ∈ interior (integrableExpSet X P)) (h : mgf X P = mgf Y Q) :
    P.map X = Q.map Y := by
  let : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  let : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hX, ← complexMGF_mul_I hY]
  exact eqOn_complexMGF_of_mgf h (by simpa using h0)

open Complex in
theorem mgf_agreement_near_zero {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (h₀ : 0 ∈ interior (integrableExpSet X P)) (h₁ : 0 ∈ interior (integrableExpSet Y Q))
    (hEq : mgf X P =ᶠ[𝓝 (0 : ℝ)] mgf Y Q) : P.map X = Q.map Y := by
  let U := reLm ⁻¹' (interior (integrableExpSet X P) ∩ interior (integrableExpSet Y Q))
  have hXa : AnalyticOnNhd ℂ (complexMGF X P) U := analyticOnNhd_complexMGF.mono fun _ hz => hz.1
  have hYa : AnalyticOnNhd ℂ (complexMGF Y Q) U := analyticOnNhd_complexMGF.mono fun _ hz => hz.2
  have hU : IsPreconnected U := by
    apply Convex.isPreconnected
    have hC₁ : Convex ℝ (integrableExpSet X P) := convex_integrableExpSet
    have hC₂ : Convex ℝ (integrableExpSet Y Q) := convex_integrableExpSet
    exact (hC₁.interior.inter hC₂.interior).linear_preimage reLm
  have hreal : ∃ᶠ (x : ℝ) in 𝓝[≠] (0 : ℝ), complexMGF X P x = complexMGF Y Q x := by
    have he : mgf X P =ᶠ[𝓝[≠] (0 : ℝ)] mgf Y Q := hEq.filter_mono nhdsWithin_le_nhds
    exact (he.mono fun x h => by
      simpa only [complexMGF_ofReal] using congrArg (fun t : ℝ => (t : ℂ)) h).frequently
  have hc : ∃ᶠ (x : ℂ) in 𝓝[≠] (0 : ℂ), complexMGF X P x = complexMGF Y Q x := by
    rw [frequently_iff_seq_forall] at hreal ⊢
    obtain ⟨xs, ht, he⟩ := hreal
    refine ⟨fun n ↦ xs n, ?_, fun n ↦ he n⟩
    rw [tendsto_nhdsWithin_iff] at ht ⊢
    exact ⟨by simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht.1),
      by simpa using ht.2⟩
  have hlocal := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hXa hYa hU (z₀ := 0)
    (by simpa [U] using And.intro h₀ h₁) hc
  let : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  let : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hX, ← complexMGF_mul_I hY]
  exact hlocal (by simpa [U] using And.intro h₀ h₁)

end MGF

section Examples

/-- §6.5, all moments of the unit-rate exponential. -/
theorem unit_exponential_moments (n : ℕ) :
    rawMoment (expMeasure 1) id n = n.factorial := by
  change (∫ x : ℝ, x ^ n ∂(volume : Measure ℝ).withDensity (exponentialPDF 1)) = _
  have hf : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hf
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top) (fun x : ℝ => x ^ n)]
  have he (x : ℝ) : (exponentialPDF 1 x).toReal • x ^ n =
      (Ici (0 : ℝ)).indicator (fun t => t ^ n * Real.exp (-t)) x := by
    by_cases hx : x ∈ Ici (0 : ℝ)
    · rw [exponentialPDF_of_nonneg hx, indicator_of_mem hx, ENNReal.toReal_ofReal (by positivity)]
      simp [smul_eq_mul, mul_comm]
    · rw [exponentialPDF_of_neg (lt_of_not_ge hx), indicator_of_notMem hx]
      simp
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := 1) (by positivity) (by norm_num)
  simpa [Real.Gamma_nat_eq_factorial] using h

theorem normal_mgf (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    mgf id (gaussianReal m v) t = Real.exp (m * t + v * t ^ 2 / 2) :=
  congrFun mgf_id_gaussianReal t

theorem bernoulli_mgf (p : I) (t : ℝ) :
    mgf id (bernoulliMeasure (1 : ℝ) 0 p) t = 1 - (p : ℝ) + p * Real.exp t := by
  rw [mgf, integral_bernoulliMeasure]
  simp [add_comm, smul_eq_mul]

theorem poisson_mgf (r : ℝ≥0) (t : ℝ) :
    mgf (fun k : ℕ => (k : ℝ)) (poissonMeasure r) t =
      Real.exp ((r : ℝ) * (Real.exp t - 1)) := by
  rw [mgf, integral_poissonMeasure]
  simp only [smul_eq_mul]
  simp_rw [show ∀ k : ℕ, Real.exp (t * (k : ℝ)) = Real.exp t ^ k by
    intro k; rw [mul_comm, Real.exp_nat_mul]]
  simp_rw [show ∀ k : ℕ,
    Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial * Real.exp t ^ k =
      Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp t) ^ k / k.factorial) by
        intro k; rw [mul_pow]; ring]
  rw [tsum_mul_left, ← show Real.exp ((r : ℝ) * Real.exp t) =
      ∑' k : ℕ, ((r : ℝ) * Real.exp t) ^ k / k.factorial by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div], ← Real.exp_add]
  congr 1
  ring

theorem sum_independent_normals {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} {X Y : Ω → ℝ} (h : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P) :
    P.map (X + Y) = gaussianReal (m₁ + m₂) (v₁ + v₂) :=
  gaussianReal_add_gaussianReal_of_indepFun h hX hY

end Examples

section PGF

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

noncomputable def pgf (X : Ω → ℕ) (t : ℝ) : ℝ :=
  ∫ ω, t ^ X ω ∂P

theorem pgf_series {X : Ω → ℕ} (hX : Measurable X) (t : ℝ)
    (h : Integrable (fun n : ℕ => t ^ n) (P.map X)) :
    pgf P X t = ∑' n : ℕ, P.real (X ⁻¹' {n}) * t ^ n := by
  unfold pgf
  rw [← integral_map hX.aemeasurable h.aestronglyMeasurable, integral_countable h]
  simp_rw [smul_eq_mul, measureReal_def, Measure.map_apply hX (measurableSet_singleton _)]

theorem pgf_at_one [IsProbabilityMeasure P] (X : Ω → ℕ) :
    pgf P X 1 = 1 := by simp [pgf]

theorem pgf_at_zero {X : Ω → ℕ} (hX : Measurable X) :
    pgf P X 0 = P.real (X ⁻¹' {0}) := by
  rw [← integral_indicator_one (hX (measurableSet_singleton 0))]
  unfold pgf
  congr with ω
  by_cases h : X ω = 0 <;> simp [h]

theorem pgf_independent_sum {X Y : Ω → ℕ} (h : IndepFun X Y P)
    (hX : Measurable X) (hY : Measurable Y) (t : ℝ) :
    pgf P (X + Y) t = pgf P X t * pgf P Y t := by
  have hf : Measurable (fun n : ℕ => t ^ n) := measurable_of_countable _
  have he := IndepFun.integral_mul_eq_mul_integral (h.comp hf hf)
    (hf.comp hX).aestronglyMeasurable (hf.comp hY).aestronglyMeasurable
  simpa only [pgf, Pi.add_apply, pow_add, Function.comp_apply, Pi.mul_apply] using he

theorem bernoulli_pgf (p : I) (t : ℝ) :
    pgf (bernoulliMeasure (1 : ℕ) 0 p) id t = 1 - (p : ℝ) + p * t := by
  rw [pgf, integral_bernoulliMeasure]
  simp [add_comm, smul_eq_mul]

end PGF
end BlitzsteinHwang.Chapter06
