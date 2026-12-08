import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.CDF
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Selected results from Chapter 5 of Billingsley's *Probability and Measure*. -/

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Billingsley.Chapter05

section WeakConvergence

variable {E G : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : ProbabilityMeasure E} {ν : ℕ → ProbabilityMeasure E}

theorem weak_iff_bounded_continuous_integrals :
    Tendsto ν atTop (𝓝 μ) ↔
      ∀ f : BoundedContinuousFunction E ℝ, Tendsto (fun n ↦ ∫ x, f x ∂(ν n : Measure E)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

theorem weak_iff_closed_limsup :
    Tendsto ν atTop (𝓝 μ) ↔ ∀ F : Set E, IsClosed F →
      limsup (fun n ↦ (ν n : Measure E) F) atTop ≤ (μ : Measure E) F :=
  ⟨fun h _ hF ↦ ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF,
    tendsto_of_forall_isClosed_limsup_le'⟩

theorem weak_iff_open_liminf :
    Tendsto ν atTop (𝓝 μ) ↔ ∀ U : Set E, IsOpen U →
      (μ : Measure E) U ≤ liminf (fun n ↦ (ν n : Measure E) U) atTop :=
  ⟨fun h _ hU ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hU,
    tendsto_of_forall_isOpen_le_liminf'⟩

theorem weak_continuity_set (h : Tendsto ν atTop (𝓝 μ))
    {A : Set E} (hA : (μ : Measure E) (frontier A) = 0) :
    Tendsto (fun n ↦ (ν n : Measure E) A) atTop (𝓝 ((μ : Measure E) A)) :=
  ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hA

theorem weak_iff_continuity_sets :
    Tendsto ν atTop (𝓝 μ) ↔ ∀ A : Set E, MeasurableSet A →
      (μ : Measure E) (frontier A) = 0 →
      Tendsto (fun n ↦ (ν n : Measure E) A) atTop (𝓝 ((μ : Measure E) A)) :=
  ⟨fun h _ _ hb ↦ weak_continuity_set h hb,
    fun h ↦ weak_iff_closed_limsup.mpr
      (limsup_measure_closed_le_of_forall_tendsto_measure (fun hA hb ↦ h _ hA hb))⟩

/-- Mapping theorem for maps continuous almost everywhere under the limit law. -/
theorem weak_mapping (h : Tendsto ν atTop (𝓝 μ)) {f : E → G} (hf : Measurable f)
    (hc : ∀ᵐ x ∂(μ : Measure E), ContinuousAt f x) :
    Tendsto (fun n ↦ (ν n).map f) atTop (𝓝 (μ.map f)) := by
  apply (weak_iff_closed_limsup (E := G)).mpr
  intro F hF
  simp_rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hF.measurableSet]
  have heq : (μ : Measure E) (closure (f ⁻¹' F)) = (μ : Measure E) (f ⁻¹' F) := by
    apply measure_congr
    filter_upwards [hc] with x hx
    exact ⟨fun hx' ↦
      closure_minimal (image_preimage_subset f F) hF (mem_closure_image hx hx'),
      fun hy ↦ subset_closure (show x ∈ f ⁻¹' F from hy)⟩
  calc
    _ ≤ limsup (fun n ↦ (ν n : Measure E) (closure (f ⁻¹' F))) atTop :=
      limsup_le_limsup (Eventually.of_forall fun n ↦ measure_mono subset_closure)
    _ ≤ (μ : Measure E) (closure (f ⁻¹' F)) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure
    _ = _ := heq

theorem lower_semicontinuity_nonnegative_expectation (h : Tendsto ν atTop (𝓝 μ))
    {f : E → ℝ} (hf : Continuous f) (hfn : 0 ≤ f) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure E)) ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(ν n : Measure E)) atTop :=
  lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf hfn
    (fun _ hU ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hU)

end WeakConvergence

section CDF

theorem cdf_continuous_iff_atom_free (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    ContinuousAt (cdf (μ : Measure ℝ)) x ↔ (μ : Measure ℝ) {x} = 0 := by
  let F := cdf (μ : Measure ℝ)
  change ContinuousAt F x ↔ (μ : Measure ℝ) {x} = 0
  have hbelow : Function.leftLim F x ≤ F x := F.mono.leftLim_le le_rfl
  rw [F.mono.continuousAt_iff_leftLim_eq_rightLim, F.rightLim_eq,
    ← measure_cdf (μ : Measure ℝ), StieltjesFunction.measure_singleton]
  change Function.leftLim F x = F x ↔ ENNReal.ofReal (F x - Function.leftLim F x) = 0
  rw [ENNReal.ofReal_eq_zero, sub_nonpos]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hbelow h⟩

theorem weak_implies_cdf_convergence {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (h : Tendsto ν atTop (𝓝 μ)) {x : ℝ} (hx : ContinuousAt (cdf (μ : Measure ℝ)) x) :
    Tendsto (fun n ↦ cdf (ν n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x)) := by
  have hb : (μ : Measure ℝ) (frontier (Iic x)) = 0 :=
    measure_mono_null (frontier_Iic_subset x) ((cdf_continuous_iff_atom_free μ x).mp hx)
  have hl := weak_continuity_set h hb
  simpa only [cdf_eq_real, measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) (Iic x))).comp hl

theorem cdf_convergence_implies_weak {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (h : ∀ x, ContinuousAt (cdf (μ : Measure ℝ)) x →
      Tendsto (fun n ↦ cdf (ν n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x))) :
    Tendsto ν atTop (𝓝 μ) := by
  let C : Set ℝ := {x | ContinuousAt (cdf (μ : Measure ℝ)) x}
  have hd : Dense C := by
    have hc := Set.Countable.dense_compl ℝ (monotone_cdf (μ : Measure ℝ)).countable_not_continuousAt
    simpa only [C, Set.compl_ofPred, not_not] using hc
  apply (isPiSystem_Ioc_mem C C).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a, _, b, _, _, rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨l, u, hx', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨a, ha, haC⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hx'.1)
    obtain ⟨b, hb, hbC⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hx'.2)
    exact ⟨Ioc a b, ⟨a, haC, b, hbC, ha.2.trans hb.1, rfl⟩,
      Ioc_mem_nhds ha.2 hb.1, fun y hy ↦ hsub ⟨ha.1.trans hy.1, hy.2.trans_lt hb.2⟩⟩
  · rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    have hmass (ρ : ProbabilityMeasure ℝ) :
        cdf (ρ : Measure ℝ) b - cdf (ρ : Measure ℝ) a = (ρ : Measure ℝ).real (Ioc a b) := by
      rw [cdf_eq_real, cdf_eq_real, ← Iic_sdiff_Iic,
        measureReal_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
    have hl := (h b hb).sub (h a ha)
    simp_rw [hmass] at hl
    simpa only [Function.comp_def, measureReal_def, ENNReal.toNNReal_toReal_eq,
      ProbabilityMeasure.coeFn_def] using (continuous_real_toNNReal.tendsto _).comp hl

theorem weak_iff_cdf_convergence {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ} :
    Tendsto ν atTop (𝓝 μ) ↔ ∀ x, ContinuousAt (cdf (μ : Measure ℝ)) x →
      Tendsto (fun n ↦ cdf (ν n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x)) :=
  ⟨fun h _ hx ↦ weak_implies_cdf_convergence h hx, cdf_convergence_implies_weak⟩

theorem lower_semicontinuity_absolute_moment
    {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ} (h : Tendsto ν atTop (𝓝 μ)) :
    (∫⁻ x, ENNReal.ofReal |x| ∂(μ : Measure ℝ)) ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal |x| ∂(ν n : Measure ℝ)) atTop :=
  lower_semicontinuity_nonnegative_expectation h continuous_abs (fun x ↦ abs_nonneg x)

theorem tight_subsequence {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (ν : ℕ → ProbabilityMeasure E)
    (h : IsTightMeasureSet (range (fun n ↦ (ν n : Measure E)))) :
    ∃ (μ : ProbabilityMeasure E) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (ν ∘ s) atTop (𝓝 μ) := by
  have hcompact : IsCompact (closure (range ν)) :=
    isCompact_closure_of_isTightMeasureSet (by
      rwa [show {((ρ : ProbabilityMeasure E) : Measure E) | ρ ∈ range ν} =
        range (fun n ↦ (ν n : Measure E)) by ext ρ; simp [Set.mem_range]])
  obtain ⟨μ, _, s, hs, ht⟩ := hcompact.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  exact ⟨μ, s, hs, ht⟩

end CDF

section RandomVariables

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]

theorem almost_sure_implies_probability {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, Measurable (X n))
    (h : ∀ᵐ x ∂P, Tendsto (fun n ↦ X n x) atTop (𝓝 (Y x))) :
    TendstoInMeasure P X atTop Y :=
  tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm n).aestronglyMeasurable) h

theorem probability_implies_distribution {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (h : TendstoInMeasure P X atTop Y) (hm : ∀ n, Measurable (X n)) :
    TendstoInDistribution X atTop Y (fun _ ↦ P) P :=
  h.tendstoInDistribution (fun n ↦ (hm n).aemeasurable)

theorem constant_limit_iff_probability {X : ℕ → Ω → ℝ} {c : ℝ}
    (hm : ∀ n, Measurable (X n)) :
    TendstoInDistribution X atTop (fun _ ↦ c) (fun _ ↦ P) P ↔
      TendstoInMeasure P X atTop (fun _ ↦ c) := by
  refine ⟨?_, fun h ↦ probability_implies_distribution h hm⟩
  intro h
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  let A : Set ℝ := {y | ε ≤ dist y c}
  have hA : IsClosed A := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hA
  have hzero : P.map (fun _ : Ω ↦ c) A = 0 := by
    rw [Measure.map_apply measurable_const hA.measurableSet]
    simp [A, not_le.mpr hε]
  have hmaps (n : ℕ) : P.map (X n) A = P {x | ε ≤ dist (X n x) c} :=
    Measure.map_apply (hm n) hA.measurableSet
  simp only [Measure.coe_toProbabilityMeasure, hmaps, hzero] at hlim
  exact tendsto_of_le_liminf_of_limsup_le bot_le hlim

theorem perturbation_in_probability {X Y : ℕ → Ω → ℝ} {Z : S → ℝ}
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) Q)
    (hXY : TendstoInMeasure P (Y - X) atTop 0) (hm : ∀ n, Measurable (Y n)) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) Q :=
  tendstoInDistribution_of_tendstoInMeasure_sub Y Z hX hXY (fun n ↦ (hm n).aemeasurable)

theorem slutsky_product {X Y : ℕ → Ω → ℝ} {Z : S → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) Q)
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ c)) (hm : ∀ n, Measurable (Y n)) :
    TendstoInDistribution (fun n ω ↦ X n ω * Y n ω) atTop
      (fun ω ↦ Z ω * c) (fun _ ↦ P) Q :=
  hX.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (continuous_fst.mul continuous_snd) hY (fun n ↦ (hm n).aemeasurable)

theorem iid_central_limit {X : ℕ → Ω → ℝ} {Y : S → ℝ}
    (hy : HasLaw Y (gaussianReal 0 (variance (X 0) P).toNNReal) Q)
    (hx : MemLp (X 0) 2 P) (hi : iIndepFun X P) (hd : ∀ n, IdentDistrib (X n) (X 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ *
      (∑ k ∈ range n, X k ω - n * ∫ x, X 0 x ∂P)) atTop Y (fun _ ↦ P) Q :=
  tendstoInDistribution_inv_sqrt_mul_sum_sub hy hx hi hd

theorem iid_standard_gaussian_limit {X : ℕ → Ω → ℝ} {Y : S → ℝ}
    (hy : HasLaw Y (gaussianReal 0 1) Q) (hm : (∫ x, X 0 x ∂P) = 0)
    (hs : (∫ x, (X 0 x) ^ 2 ∂P) = 1) (hi : iIndepFun X P)
    (hd : ∀ n, IdentDistrib (X n) (X 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ * ∑ k ∈ range n, X k ω)
      atTop Y (fun _ ↦ P) Q :=
  tendstoInDistribution_inv_sqrt_mul_sum hy hm hs hi hd

theorem iid_standardized_central_limit {X : ℕ → Ω → ℝ} {Y : S → ℝ}
    (hy : HasLaw Y (gaussianReal 0 1) Q) (hx : MemLp (X 0) 2 P)
    (hv : 0 < variance (X 0) P) (hi : iIndepFun X P)
    (hd : ∀ n, IdentDistrib (X n) (X 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ((Real.sqrt n)⁻¹ *
      (∑ k ∈ range n, X k ω - n * ∫ x, X 0 x ∂P)) / Real.sqrt (variance (X 0) P))
      atTop Y (fun _ ↦ P) Q := by
  let d := Real.sqrt (variance (X 0) P)
  let v := (variance (X 0) P).toNNReal
  let M := gaussianReal 0 v
  have hdv : NNReal.mk (d ^ 2) (sq_nonneg d) = v := by
    apply NNReal.eq
    change d ^ 2 = (v : ℝ)
    rw [show d ^ 2 = variance (X 0) P from Real.sq_sqrt hv.le]
    exact (Real.coe_toNNReal _ hv.le).symm
  have hv' : v ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr hv)
  have hM : HasLaw (id : ℝ → ℝ) M M := HasLaw.id
  have h := (iid_central_limit hM hx hi hd).continuous_comp
    (g := fun x : ℝ ↦ x / d) (continuous_id.div_const d)
  have htarget : M.map (fun x : ℝ ↦ x / d) = gaussianReal 0 1 := by
    change (gaussianReal 0 v).map (fun x : ℝ ↦ x / d) = _
    rw [gaussianReal_map_div_const, zero_div, hdv, div_self hv']
  refine ⟨h.forall_aemeasurable, hy.aemeasurable, ?_⟩
  have ht := h.tendsto
  change Tendsto _ atTop (𝓝 ((M.map (fun x : ℝ ↦ x / d)).toProbabilityMeasure)) at ht
  have heq : (M.map (fun x : ℝ ↦ x / d)).toProbabilityMeasure =
      (Q.map Y).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).2 (htarget.trans hy.map_eq.symm)
  rwa [heq] at ht

theorem iid_multivariate_central_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y : S → EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}
    (hy : HasLaw Y (multivariateGaussian 0 C) Q)
    (hc : ∀ i j, cov[(X 0 · i), (X 0 · j); P] = C i j)
    (hx : MemLp (X 0) 2 P) (hi : iIndepFun X P) (hd : ∀ n, IdentDistrib (X n) (X 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ •
      (∑ k ∈ range n, X k ω - (n : ℝ) • ∫ x, X 0 x ∂P)) atTop Y (fun _ ↦ P) Q :=
  tendstoInDistribution_inv_sqrt_smul_sum_sub hy hc hx hi hd

theorem cramer_wold {ι : Type*} [Fintype ι]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y : S → EuclideanSpace ℝ ι}
    (hx : ∀ n, AEMeasurable (X n) P) (hy : AEMeasurable Y Q) :
    TendstoInDistribution X atTop Y (fun _ ↦ P) Q ↔
      ∀ t, TendstoInDistribution (fun n ω ↦ inner ℝ (X n ω) t) atTop
        (fun ω ↦ inner ℝ (Y ω) t) (fun _ ↦ P) Q :=
  MeasureTheory.tendstoInDistribution_iff_tendstoInDistribution_inner hy hx

end RandomVariables

section CharacteristicFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem characteristic_function_unique (μ ν : ProbabilityMeasure E)
    (h : ∀ t, charFun (μ : Measure E) t = charFun (ν : Measure E) t) : μ = ν := by
  apply Subtype.ext
  exact Measure.ext_of_charFun (μ := (μ : Measure E)) (ν := (ν : Measure E)) (funext h)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem characteristic_function_at_zero (μ : ProbabilityMeasure E) :
    charFun (μ : Measure E) 0 = 1 := by simp

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem characteristic_function_bound (μ : ProbabilityMeasure E) (t : E) :
    ‖charFun (μ : Measure E) t‖ ≤ 1 :=
  norm_charFun_le_one t

theorem levy_continuity {μ : ProbabilityMeasure E} {ν : ℕ → ProbabilityMeasure E} :
    Tendsto ν atTop (𝓝 μ) ↔ ∀ t, Tendsto (fun n ↦ charFun (ν n : Measure E) t) atTop
      (𝓝 (charFun (μ : Measure E) t)) :=
  ProbabilityMeasure.tendsto_iff_tendsto_charFun

end CharacteristicFunctions

theorem characteristic_function_of_density_vanishes {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hf : ∀ᵐ x ∂(volume : Measure ℝ), p x < ∞) :
    Tendsto (charFun (volume.withDensity p)) (cocompact ℝ) (𝓝 0) := by
  let a : ℝ := -(2 * Real.pi)⁻¹
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have h := (Real.zero_at_infty_fourier (fun x ↦ (p x).toReal : ℝ → ℂ)).comp
    (Filter.tendsto_cocompact_mul_left₀ ha)
  convert h using 1
  funext t
  simp only [Function.comp_apply]
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul hp hf, Real.fourier_eq']
  congr with x
  change ((p x).toReal : ℂ) * Complex.exp ((t : ℂ) * x * Complex.I) =
    Complex.exp ((↑(-2 * Real.pi * inner ℝ x (a * t)) : ℂ) * Complex.I) * ↑(p x).toReal
  have hx : -2 * Real.pi * inner ℝ x (a * t) = t * x := by
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp [a]
    field_simp [Real.pi_ne_zero]
  rw [hx, Complex.ofReal_mul, mul_comm]

theorem gaussian_convolution (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    Measure.conv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      gaussianReal (m₁ + m₂) (v₁ + v₂) :=
  gaussianReal_conv_gaussianReal

/-- An iterated convolution, with point mass at zero as the zeroth power. -/
noncomputable def convolutionPower (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => Measure.conv (convolutionPower μ n) μ

theorem gaussian_convolution_power (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    convolutionPower (gaussianReal m v) n = gaussianReal ((n : ℝ) * m) ((n : ℝ≥0) * v) := by
  induction n with
  | zero => simp [convolutionPower, gaussianReal_zero_var]
  | succ n ih =>
    rw [convolutionPower, ih, gaussian_convolution]
    push_cast
    simp only [add_mul, one_mul]

theorem gaussian_convolution_root (m : ℝ) (v : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    convolutionPower (gaussianReal (m / n) (v / (n : ℝ≥0))) n = gaussianReal m v := by
  rw [gaussian_convolution_power, mul_div_cancel₀ _ (by exact_mod_cast hn.ne'),
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

theorem gaussian_infinitely_divisible (m : ℝ) (v : ℝ≥0) (n : ℕ) (hn : 0 < n) :
    ∃ ν : ProbabilityMeasure ℝ, convolutionPower (ν : Measure ℝ) n = gaussianReal m v :=
  ⟨(gaussianReal (m / n) (v / (n : ℝ≥0))).toProbabilityMeasure,
    gaussian_convolution_root m v hn⟩

theorem moments_from_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (h : 0 ∈ interior (integrableExpSet X P)) (n : ℕ) :
    iteratedDeriv n (mgf X P) 0 = ∫ x, (X x) ^ n ∂P :=
  iteratedDeriv_mgf_zero h n

end Billingsley.Chapter05
