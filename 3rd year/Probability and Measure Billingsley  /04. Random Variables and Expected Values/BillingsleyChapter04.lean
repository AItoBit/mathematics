import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw

/-! Selected results from Chapter 4 of Billingsley's *Probability and Measure*. -/

open Filter Finset Function MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal NNReal Function ProbabilityTheory Topology

namespace Billingsley.Chapter04

section Laws

variable {Ω E G : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace G]
  {μ : Measure Ω}

omit [MeasurableSpace Ω] in
theorem generated_events {X : Ω → E} {A : Set Ω} :
    MeasurableSet[(‹MeasurableSpace E›).comap X] A ↔
      ∃ B : Set E, MeasurableSet B ∧ X ⁻¹' B = A :=
  Iff.rfl

omit [MeasurableSpace Ω] in
theorem measurable_factorization {X : Ω → E} {Y : Ω → ℝ}
    (hY : Measurable[(‹MeasurableSpace E›).comap X] Y) :
    ∃ g : E → ℝ, Measurable g ∧ Y = g ∘ X :=
  hY.exists_eq_measurable_comp

theorem law_on_events {X : Ω → E} {ν : Measure E} (hX : HasLaw X ν μ)
    {B : Set E} (hB : MeasurableSet B) : ν B = μ (X ⁻¹' B) := by
  rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hB]

theorem independent_joint_law [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) :
    IndepFun X Y μ ↔ μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
  indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

theorem independent_joint_event [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y μ)
    {B : Set (E × G)} (hB : MeasurableSet B) :
    μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' B) =
      ∫⁻ x, (μ.map Y) ((fun y ↦ (x, y)) ⁻¹' B) ∂μ.map X := by
  have hprob : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  rw [← Measure.map_apply (hX.prodMk hY) hB, (independent_joint_law hX hY).mp hi,
    Measure.prod_apply hB]

/-- An independent array gives independent row-valued random variables. -/
theorem independent_rows {ι : Type*} {κ : ι → Type*} {R : (i : ι) → κ i → Type*}
    [∀ i j, MeasurableSpace (R i j)] {X : (i : ι) → (j : κ i) → Ω → R i j}
    (hm : ∀ i j, Measurable (X i j))
    (hi : iIndepFun (fun (p : Sigma κ) ω ↦ X p.1 p.2 ω) μ) :
    iIndepFun (fun i ω j ↦ X i j ω) μ := by
  have := hi.isProbabilityMeasure
  have hrow (i : ι) : iIndepFun (X i) μ :=
    hi.precomp (g := Sigma.mk i) sigma_mk_injective
  have hrowMap (i : ι) :
      μ.map (fun ω j ↦ X i j ω) = Measure.infinitePi (fun j ↦ μ.map (X i j)) :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map (hm i)).mp (hrow i)
  have hflat := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun p : Sigma κ ↦ hm p.1 p.2)).mp hi
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i ↦ measurable_pi_iff.mpr (hm i))).mpr
  simp_rw [hrowMap]
  rw [← Measure.infinitePi_map_piCurry (fun i j ↦ μ.map (X i j)), ← hflat,
    Measure.map_map (MeasurableEquiv.piCurry R).measurable
      (measurable_pi_iff.mpr (fun p : Sigma κ ↦ hm p.1 p.2))]
  rfl

theorem independent_disjoint_groups {ι : Type*} {X : ι → Ω → E}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) {S T : Set ι} (hd : Disjoint S T) :
    Indep (⨆ i ∈ S, (‹MeasurableSpace E›).comap (X i))
      (⨆ i ∈ T, (‹MeasurableSpace E›).comap (X i)) μ :=
  indep_iSup_of_disjoint (fun i ↦ (hm i).comap_le) ((iIndepFun_iff_iIndep _ X μ).mp hi) hd

universe u

theorem independent_sequence_of_given_laws {R : Type u} [MeasurableSpace R]
    (ν : ℕ → Measure R) [∀ n, IsProbabilityMeasure (ν n)] :
    ∃ S : Type u, ∃ _ : MeasurableSpace S, ∃ P : Measure S, ∃ X : ℕ → S → R,
      (∀ n, Measurable (X n)) ∧ (∀ n, HasLaw (X n) (ν n) P) ∧
        iIndepFun X P ∧ IsProbabilityMeasure P :=
  exists_hasLaw_indepFun (fun _ ↦ R) ν

theorem almost_sure_implies_in_probability [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hm : ∀ n, Measurable (X n))
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ X n x) atTop (𝓝 (Y x))) :
    TendstoInMeasure μ X atTop Y :=
  tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm n).aestronglyMeasurable) h

theorem in_probability_iff_subsequence [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    {Y : Ω → ℝ} (hm : ∀ n, Measurable (X n)) :
    TendstoInMeasure μ X atTop Y ↔
      ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ X (s (t n)) x) atTop (𝓝 (Y x)) :=
  exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hm n).aestronglyMeasurable)

end Laws

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem expectation_from_law {X : Ω → ℝ} {ν : Measure ℝ} (hX : HasLaw X ν μ) :
    (∫ x, X x ∂μ) = ∫ y, y ∂ν :=
  hX.integral_eq

theorem independent_sum_law {X Y : Ω → ℝ} {ν ξ : Measure ℝ} [SigmaFinite ν] [SigmaFinite ξ]
    (hi : IndepFun X Y μ) (hx : HasLaw X ν μ) (hy : HasLaw Y ξ μ) :
    HasLaw (X + Y) (Measure.conv ν ξ) μ :=
  hi.hasLaw_add hx hy

theorem expectation_product {X Y : Ω → ℝ} (hi : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y) :
    (∫ x, X x * Y x ∂μ) = (∫ x, X x ∂μ) * (∫ x, Y x ∂μ) :=
  hi.integral_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable

theorem expectation_indicator {A : Set Ω} (hA : MeasurableSet A) :
    (∫ x, A.indicator (1 : Ω → ℝ) x ∂μ) = μ.real A :=
  integral_indicator_one hA

theorem jensen [IsProbabilityMeasure μ] {X : Ω → ℝ} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : ConvexOn ℝ S g) (hc : ContinuousOn g S) (hs : IsClosed S)
    (hS : ∀ᵐ x ∂μ, X x ∈ S) (hX : Integrable X μ) (hgi : Integrable (g ∘ X) μ) :
    g (∫ x, X x ∂μ) ≤ ∫ x, g (X x) ∂μ :=
  hg.map_integral_le hc hs hS hX hgi

theorem variance_as_centered_second_moment {X : Ω → ℝ} (hX : Measurable X) :
    variance X μ = ∫ x, (X x - ∫ y, X y ∂μ) ^ 2 ∂μ :=
  variance_eq_integral hX.aemeasurable

theorem markov {X : Ω → ℝ} (hn : 0 ≤ᵐ[μ] X) (hi : Integrable X μ) (a : ℝ) :
    a * μ.real {x | a ≤ X x} ≤ ∫ x, X x ∂μ :=
  mul_meas_ge_le_integral_of_nonneg hn hi a

theorem variance_scaling (X : Ω → ℝ) (c : ℝ) :
    variance (fun x ↦ c * X x) μ = c ^ 2 * variance X μ :=
  variance_const_mul c X μ

theorem chebyshev [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {a : ℝ} (ha : 0 < a) :
    μ {ω | a ≤ |X ω - ∫ x, X x ∂μ|} ≤ ENNReal.ofReal (variance X μ / a ^ 2) :=
  meas_ge_le_variance_div_sq hX ha

theorem independent_sum_mgf {ι : Type*} {X : ι → Ω → ℝ} (hi : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (s : Finset ι) (t : ℝ) :
    mgf (∑ i ∈ s, X i) μ t = ∏ i ∈ s, mgf (X i) μ t :=
  hi.mgf_sum hm s

theorem complex_mgf_determines_law [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (h : complexMGF X μ = complexMGF Y μ) :
    μ.map X = μ.map Y :=
  Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable h

end Expectation

section Sums

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem strong_law (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ)
    (hX : Integrable (X 0) μ) (hd : ∀ n, IdentDistrib (X n) (X 0) μ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, X i x) / n)
      atTop (𝓝 (∫ y, X 0 y ∂μ)) :=
  strong_law_ae_real X hX (fun _ _ hij ↦ hi.indepFun hij) hd

/-- The empirical frequency of a fixed threshold, the pointwise step toward §20.6. -/
theorem empirical_cdf_pointwise [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hd : ∀ n, IdentDistrib (X n) (X 0) μ μ) (a : ℝ) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ ↦ (∑ i ∈ range n, if X i x ≤ a then (1 : ℝ) else 0) / n)
      atTop (𝓝 (μ.real {x | X 0 x ≤ a})) := by
  let b : ℝ → ℝ := (Iic a).indicator (1 : ℝ → ℝ)
  have hb : Measurable b := measurable_const.indicator measurableSet_Iic
  let Y := fun n ↦ b ∘ X n
  have hY0 : Y 0 = ({x | X 0 x ≤ a} : Set Ω).indicator (1 : Ω → ℝ) := by
    funext x
    simp [Y, b, indicator_apply]
  have hevent : MeasurableSet {x | X 0 x ≤ a} := measurableSet_le (hm 0) measurable_const
  have hint : Integrable (Y 0) μ := by
    rw [hY0]
    exact (integrable_const (1 : ℝ)).indicator hevent
  have hmean : (∫ x, Y 0 x ∂μ) = μ.real {x | X 0 x ≤ a} := by
    rw [hY0, integral_indicator_one hevent]
  have h := strong_law Y (hi.comp (fun _ ↦ b) (fun _ ↦ hb)) hint
    (fun n ↦ (hd n).comp hb)
  rw [hmean] at h
  simpa only [Y, b, Function.comp_apply, Set.indicator_apply, Set.mem_Iic, Pi.one_apply] using h

theorem empirical_cdf_at_rational_thresholds [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hd : ∀ n, IdentDistrib (X n) (X 0) μ μ) :
    ∀ᵐ x ∂μ, ∀ a : ℚ, Tendsto
      (fun n : ℕ ↦ (∑ i ∈ range n, if X i x ≤ (a : ℝ) then (1 : ℝ) else 0) / n)
      atTop (𝓝 (μ.real {x | X 0 x ≤ (a : ℝ)})) := by
  rw [ae_all_iff]
  exact fun a ↦ empirical_cdf_pointwise hm hi hd a

theorem tail_event_zero_one {E : Type*} [mE : MeasurableSpace E] {X : ℕ → Ω → E}
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ) {A : Set Ω}
    (hA : MeasurableSet[limsup (fun n ↦ mE.comap (X n)) atTop] A) :
    μ A = 0 ∨ μ A = 1 :=
  measure_zero_or_one_of_measurableSet_limsup_atTop (fun n ↦ (hm n).comap_le)
    ((iIndepFun_iff_iIndep (fun _ ↦ mE) X μ).mp hi) hA

theorem independent_sum_variance {ι : Type*} {X : ι → Ω → ℝ} {s : Finset ι}
    (hm : ∀ i ∈ s, MemLp (X i) 2 μ) (hi : iIndepFun X μ) :
    variance (∑ i ∈ s, X i) μ = ∑ i ∈ s, variance (X i) μ :=
  IndepFun.variance_sum hm (fun _ _ _ _ hij ↦ hi.indepFun hij)

theorem independent_sum_tail [IsProbabilityMeasure μ] {ι : Type*} {X : ι → Ω → ℝ}
    {s : Finset ι} (hm : ∀ i ∈ s, MemLp (X i) 2 μ) (hi : iIndepFun X μ)
    {a : ℝ} (ha : 0 < a) :
    μ {ω | a ≤ |(∑ i ∈ s, X i) ω - ∫ x, (∑ i ∈ s, X i) x ∂μ|} ≤
      ENNReal.ofReal ((∑ i ∈ s, variance (X i) μ) / a ^ 2) := by
  rw [← independent_sum_variance hm hi]
  exact chebyshev (memLp_finsetSum' s hm) ha

end Sums

section Poisson

theorem exponential_cdf {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    cdf (expMeasure r) x = 1 - Real.exp (-(r * x)) := by
  rw [cdf_expMeasure_eq hr, ite_eq_left hx]

theorem exponential_survival {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (expMeasure r).real (Ioi x) = Real.exp (-(r * x)) := by
  let : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real, exponential_cdf hr hx]
  simp

theorem exponential_memoryless {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure r).real (Ioi (s + t)) =
      (expMeasure r).real (Ioi s) * (expMeasure r).real (Ioi t) := by
  rw [exponential_survival hr (add_nonneg hs ht), exponential_survival hr hs,
    exponential_survival hr ht, ← Real.exp_add]
  congr 1
  ring

theorem poisson_mass (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real {k} = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial :=
  poissonMeasure_real_singleton r k

theorem independent_poisson_addition {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℕ} {r s : ℝ≥0} (hi : IndepFun X Y μ)
    (hX : HasLaw X (poissonMeasure r) μ) (hY : HasLaw Y (poissonMeasure s) μ) :
    HasLaw (X + Y) (poissonMeasure (r + s)) μ :=
  hi.hasLaw_add_poissonMeasure hX hY

theorem binomial_poisson_limit {p : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 r)) (k : ℕ) :
    Tendsto (fun n ↦ (n.choose k : ℝ) * p n ^ k * (1 - p n) ^ (n - k))
      atTop (𝓝 (Real.exp (-r) * r ^ k / k.factorial)) :=
  tendsto_choose_mul_pow_of_tendsto_mul_atTop k h

end Poisson

section Ergodic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

theorem expectation_under_measure_preserving_iterate (hT : MeasurePreserving T μ μ)
    (n : ℕ) {f : Ω → ℝ} (hf : Measurable f) :
    (∫ x, f (T^[n] x) ∂μ) = ∫ x, f x ∂μ := by
  have h := hT.iterate n
  rw [← integral_map h.aemeasurable hf.aestronglyMeasurable, h.map_eq]

theorem maximal_ergodic (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    0 ≤ ∫ x in {x | 0 < birkhoffSumSup T f x}, f x ∂μ :=
  setIntegral_birkhoffSumSup_nonneg μ hT hf

/-- Billingsley's maximal ergodic inequality in terms of positive finite partial sums. -/
theorem maximal_ergodic_partial_sums (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    0 ≤ ∫ x in {x | ∃ n : ℕ, 0 < birkhoffSum T f n x}, f x ∂μ := by
  have he : {x | ∃ n : ℕ, 0 < birkhoffSum T f n x} =
      {x | 0 < birkhoffSumSup T f x} := by
    ext x
    simp [birkhoffSumSup, lt_iSup_iff]
  rw [he]
  exact maximal_ergodic hT hf

end Ergodic

end Billingsley.Chapter04
