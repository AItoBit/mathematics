import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Martingale.OptionalStopping

/-! Selected results from Chapter 6 of Billingsley's *Probability and Measure*. -/

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval MeasureTheory NNReal ProbabilityTheory Topology

namespace Billingsley.Chapter06

section Differentiation

theorem monotone_derivative_ae_nonnegative {F : ℝ → ℝ} (hF : Monotone F) :
    ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableAt ℝ F x ∧ 0 ≤ deriv F x := by
  filter_upwards [hF.ae_hasDerivAt] with x hx
  exact ⟨hx.differentiableAt, hx.deriv.symm ▸ ENNReal.toReal_nonneg⟩

theorem integral_of_monotone_derivative_bounds {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : MonotoneOn F (Icc a b)) :
    0 ≤ (∫ x in a..b, deriv F x) ∧ (∫ x in a..b, deriv F x) ≤ F b - F a := by
  have h₁ : 0 ≤ F b - F a := sub_nonneg.mpr (hF ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  have h₂ : MonotoneOn F (uIcc a b) := by simpa only [uIcc_of_le hab] using hF
  simpa only [uIcc_of_le h₁, Set.mem_Icc] using h₂.intervalIntegral_deriv_mem_uIcc

theorem derivative_of_indefinite_integral {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∀ c, HasDerivAt (fun y ↦ ∫ t in c..y, f t) (f x) x :=
  LocallyIntegrable.ae_hasDerivAt_integral hf

theorem stieltjes_derivative (F : StieltjesFunction ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt F (F.measure.rnDeriv volume x).toReal x :=
  F.ae_hasDerivAt

theorem singular_stieltjes_iff_derivative_zero (F : StieltjesFunction ℝ) :
    F.measure ⟂ₘ volume ↔ ∀ᵐ x ∂(volume : Measure ℝ), deriv F x = 0 := by
  rw [← Measure.rnDeriv_eq_zero]
  constructor
  · intro h
    filter_upwards [h, F.ae_hasDerivAt] with x hx hd
    rw [hd.deriv, show F.measure.rnDeriv volume x = 0 from hx, ENNReal.toReal_zero]
  · intro h
    filter_upwards [h, F.ae_hasDerivAt, Measure.rnDeriv_ne_top F.measure volume] with x hx hd hfin
    exact ((ENNReal.toReal_eq_zero_iff _).mp (hd.deriv.symm.trans hx)).resolve_right hfin

theorem absolutely_continuous_integrates_derivative {F : ℝ → ℝ} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) :
    (∫ x in a..b, deriv F x) = F b - F a :=
  hF.integral_deriv_eq_sub

theorem indefinite_integral_absolutely_continuous {f : ℝ → ℝ} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in c..x, f t) a b :=
  hf.absolutelyContinuousOnInterval_intervalIntegral hc

end Differentiation

section Densities

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}

theorem hahn_decomposition (s : SignedMeasure Ω) :
    ∃ A B : Set Ω, MeasurableSet A ∧ 0 ≤[A] s ∧ MeasurableSet B ∧ s ≤[B] 0 ∧ IsCompl A B :=
  s.exists_isCompl_positive_negative

theorem lebesgue_decomposition [SigmaFinite μ] [SigmaFinite ν] :
    ∃ s : Measure Ω, ∃ f : Ω → ℝ≥0∞,
      s ⟂ₘ ν ∧ Measurable f ∧ μ = ν.withDensity f + s :=
  ⟨μ.singularPart ν, μ.rnDeriv ν, μ.mutuallySingular_singularPart ν,
    μ.measurable_rnDeriv ν, (μ.rnDeriv_add_singularPart ν).symm⟩

theorem radon_nikodym [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    ∃ f : Ω → ℝ≥0∞, Measurable f ∧ ∀ A, MeasurableSet A →
      μ A = ∫⁻ x in A, f x ∂ν := by
  refine ⟨μ.rnDeriv ν, μ.measurable_rnDeriv ν, fun A hA ↦ ?_⟩
  calc
    μ A = ν.withDensity (μ.rnDeriv ν) A := congrArg (fun m : Measure Ω ↦ m A)
      (Measure.withDensity_rnDeriv_eq μ ν h).symm
    _ = _ := withDensity_apply _ hA

theorem density_unique [SigmaFinite ν] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (he : ν.withDensity f = ν.withDensity g) :
    f =ᵐ[ν] g := by
  have H := ν.rnDeriv_withDensity hf
  rw [he] at H
  exact H.symm.trans (ν.rnDeriv_withDensity hg)

end Densities

section ConditionalExpectation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m : MeasurableSpace Ω}

theorem cond_exp_integral_identity (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Integrable X P)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    (∫ x in A, P[X | m] x ∂P) = ∫ x in A, X x ∂P :=
  setIntegral_condExp hm hX hA

theorem cond_exp_unique (hm : m ≤ mΩ) {X Y : Ω → ℝ} (hX : Integrable X P)
    (hY : Integrable Y P) (hYm : StronglyMeasurable[m] Y)
    (h : ∀ A, MeasurableSet[m] A → (∫ x in A, Y x ∂P) = ∫ x in A, X x ∂P) :
    Y =ᵐ[P] P[X | m] :=
  ae_eq_condExp_of_forall_setIntegral_eq hm hX (fun _ _ _ ↦ hY.integrableOn)
    (fun A hA _ ↦ h A hA) hYm.aestronglyMeasurable

theorem cond_exp_unique_on_pi_system (hm : m ≤ mΩ) {C : Set (Set Ω)}
    (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C) (huniv : univ ∈ C)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hYm : StronglyMeasurable[m] Y)
    (h : ∀ A ∈ C, (∫ x in A, Y x ∂P) = ∫ x in A, X x ∂P) :
    Y =ᵐ[P] P[X | m] := by
  have hcm : StronglyMeasurable[m] (P[X | m]) := stronglyMeasurable_condExp
  have heq (A : Set Ω) (hA : A ∈ C) :
      (P.trim hm).withDensityᵥ Y A = (P.trim hm).withDensityᵥ (P[X | m]) A := by
    have hAm : MeasurableSet[m] A := hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
    rw [withDensityᵥ_apply (hY.trim hm hYm) hAm,
      withDensityᵥ_apply (integrable_condExp.trim hm hcm) hAm,
      ← setIntegral_trim hm hYm hAm, ← setIntegral_trim hm hcm hAm,
      setIntegral_condExp hm hX hAm]
    exact h A hA
  have hv := VectorMeasure.ext_of_generateFrom C heq hgen hpi (heq univ huniv)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hX (fun _ _ _ ↦ hY.integrableOn) ?_ hYm.aestronglyMeasurable
  intro A hAm _
  rw [← setIntegral_condExp hm hX hAm, setIntegral_trim hm hYm hAm,
    setIntegral_trim hm hcm hAm, ← withDensityᵥ_apply (hY.trim hm hYm) hAm,
    ← withDensityᵥ_apply (integrable_condExp.trim hm hcm) hAm, hv]

theorem cond_probability_bounds (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[mΩ] A) :
    ∀ᵐ x ∂P, 0 ≤ P[A.indicator (1 : Ω → ℝ) | m] x ∧ P[A.indicator (1 : Ω → ℝ) | m] x ≤ 1 := by
  let f : Ω → ℝ := A.indicator 1
  have hf : Integrable f P := (integrable_const 1).indicator hA
  have h₀ : 0 ≤ᵐ[P] P[f | m] := condExp_nonneg (Eventually.of_forall fun x ↦ by
    change 0 ≤ A.indicator (1 : Ω → ℝ) x
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have h₁ : P[f | m] ≤ᵐ[P] P[(fun _ : Ω ↦ (1 : ℝ)) | m] :=
    condExp_mono hf (integrable_const 1) (Eventually.of_forall fun x ↦ by
      change A.indicator (1 : Ω → ℝ) x ≤ 1
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx])
  rw [condExp_const hm] at h₁
  exact h₀.and h₁

theorem cond_exp_constant (hm : m ≤ mΩ) (c : ℝ) :
    P[(fun _ : Ω ↦ c) | m] = fun _ ↦ c :=
  condExp_const hm c

omit [IsProbabilityMeasure P] in
theorem cond_exp_add {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    P[X + Y | m] =ᵐ[P] P[X | m] + P[Y | m] :=
  condExp_add hX hY m

omit [IsProbabilityMeasure P] in
theorem cond_exp_scale (X : Ω → ℝ) (a : ℝ) :
    P[a • X | m] =ᵐ[P] a • P[X | m] :=
  condExp_smul a X m

omit [IsProbabilityMeasure P] in
theorem cond_exp_monotone {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (h : X ≤ᵐ[P] Y) : P[X | m] ≤ᵐ[P] P[Y | m] :=
  condExp_mono hX hY h

theorem cond_exp_tower {m₁ m₂ : MeasurableSpace Ω} (hle : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ)
    (X : Ω → ℝ) : P[P[X | m₂] | m₁] =ᵐ[P] P[X | m₁] :=
  condExp_condExp_of_le hle hm₂

omit [IsProbabilityMeasure P] in
theorem cond_exp_pull_out {X Y : Ω → ℝ} (hm : StronglyMeasurable[m] X)
    (hXY : Integrable (X * Y) P) (hY : Integrable Y P) :
    P[X * Y | m] =ᵐ[P] X * P[Y | m] :=
  condExp_mul_of_aestronglyMeasurable_left hm.aestronglyMeasurable hXY hY

theorem cond_exp_independent {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    {X : Ω → ℝ} (hX : StronglyMeasurable[m₁] X) (hi : Indep m₁ m₂ P) :
    P[X | m₂] =ᵐ[P] fun _ ↦ ∫ x, X x ∂P :=
  condExp_indep_eq h₁ h₂ hX hi

theorem cond_exp_jensen (hm : m ≤ mΩ) {X : Ω → ℝ} {φ : ℝ → ℝ}
    (hc : ConvexOn ℝ univ φ) (hl : LowerSemicontinuous φ)
    (hX : Integrable X P) (hφ : Integrable (φ ∘ X) P) :
    φ ∘ P[X | m] ≤ᵐ[P] P[φ ∘ X | m] :=
  hc.map_condExp_le_univ hm hl hX hφ

omit [IsProbabilityMeasure P] in
theorem cond_exp_l2_contraction (X : Ω → ℝ) :
    eLpNorm (P[X | m]) 2 P ≤ eLpNorm X 2 P :=
  eLpNorm_condExp_le_eLpNorm X (by norm_num)

end ConditionalExpectation

section ConditionalLaw

variable {Ω E : Type*} [MeasurableSpace Ω] [mE : MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → ℝ}

theorem conditional_law_is_probability (x : E) :
    IsProbabilityMeasure (condDistrib Y X P x) :=
  inferInstance

theorem conditional_law_on_events (hX : Measurable X) (hY : Measurable Y)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (fun ω ↦ (condDistrib Y X P (X ω)).real A) =ᵐ[P] P⟦Y ⁻¹' A | mE.comap X⟧ :=
  condDistrib_ae_eq_condExp hX hY hA

theorem conditional_law_integrates_to_joint_event (hX : Measurable X) (hY : AEMeasurable Y P)
    {A : Set ℝ} (hA : MeasurableSet A) {B : Set Ω} (hB : MeasurableSet[mE.comap X] B) :
    (∫⁻ ω in B, condDistrib Y X P (X ω) A ∂P) = P (B ∩ Y ⁻¹' A) :=
  setLIntegral_condDistrib_of_measurableSet hX hY hA hB

theorem cond_exp_from_conditional_law (hX : Measurable X) (hY : AEMeasurable Y P)
    {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable (fun ω ↦ f (Y ω)) P) :
    P[(fun ω ↦ f (Y ω)) | mE.comap X] =ᵐ[P]
      fun ω ↦ ∫ y, f y ∂condDistrib Y X P (X ω) :=
  condExp_ae_eq_integral_condDistrib hX hY hf.stronglyMeasurable hi

end ConditionalLaw

section Martingales

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

theorem conditional_expectation_martingale (Z : Ω → ℝ) :
    Martingale (fun n ↦ P[Z | ℱ n]) ℱ P :=
  martingale_condExp Z ℱ P

theorem convex_martingale_is_submartingale (hX : Martingale X ℱ P)
    {φ : ℝ → ℝ} (hc : ConvexOn ℝ univ φ) (hcont : Continuous φ)
    (hi : ∀ n, Integrable (φ ∘ X n) P) :
    Submartingale (fun n ↦ φ ∘ X n) ℱ P := by
  refine ⟨fun n ↦ hcont.comp_stronglyMeasurable (hX.stronglyAdapted n), ?_, hi⟩
  intro i j hij
  have hj := hc.map_condExp_le_univ (ℱ.le i) hcont.lowerSemicontinuous (hX.integrable j) (hi j)
  filter_upwards [hX.condExp_ae_eq hij, hj] with x hx hle
  simpa only [Function.comp_apply, hx] using hle

theorem convex_monotone_submartingale (hX : Submartingale X ℱ P)
    {φ : ℝ → ℝ} (hc : ConvexOn ℝ univ φ) (hcont : Continuous φ) (hm : Monotone φ)
    (hi : ∀ n, Integrable (φ ∘ X n) P) :
    Submartingale (fun n ↦ φ ∘ X n) ℱ P := by
  refine ⟨fun n ↦ hcont.comp_stronglyMeasurable (hX.stronglyAdapted n), ?_, hi⟩
  intro i j hij
  have hj := hc.map_condExp_le_univ (ℱ.le i) hcont.lowerSemicontinuous (hX.integrable j) (hi j)
  filter_upwards [hX.ae_le_condExp hij, hj] with x hx hle
  exact (hm hx).trans hle

theorem optional_stopping_expectation (hX : Submartingale X ℱ P)
    {τ σ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hle : τ ≤ σ) {N : ℕ} (hN : ∀ x, σ x ≤ N) :
    (∫ x, stoppedValue X τ x ∂P) ≤ ∫ x, stoppedValue X σ x ∂P :=
  hX.expected_stoppedValue_mono hτ hσ hle hN

theorem optional_sampling_martingale (hX : Martingale X ℱ P)
    {τ σ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hle : σ ≤ τ) {N : ℕ} (hN : ∀ x, τ x ≤ N) :
    stoppedValue X σ =ᵐ[P] P[stoppedValue X τ | hσ.measurableSpace] :=
  hX.stoppedValue_ae_eq_condExp_of_le hτ hσ hle hN

theorem stopped_submartingale (hX : Submartingale X ℱ P)
    {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) :
    Submartingale (stoppedProcess X τ) ℱ P :=
  hX.stoppedProcess hτ

theorem maximal_inequality_nonnegative (hX : Submartingale X ℱ P) (h₀ : 0 ≤ X)
    (ε : ℝ≥0) (n : ℕ) :
    (ε : ℝ≥0∞) * P {x | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ X k x)}
      ≤ ENNReal.ofReal (∫ x in
        {x | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ X k x)}, X n x ∂P) :=
  maximal_ineq hX h₀ n

theorem upcrossing_bound (hX : Submartingale X ℱ P) (a b : ℝ) (n : ℕ) :
    (b - a) * (∫ x, (upcrossingsBefore a b X n x : ℝ) ∂P) ≤
      ∫ x, max (X n x - a) 0 ∂P :=
  hX.mul_integral_upcrossingsBefore_le_integral_pos_part a b n

theorem submartingale_convergence (hX : Submartingale X ℱ P)
    (hb : ⨆ n, eLpNorm (X n) 1 P < ∞) :
    Integrable (ℱ.limitProcess X P) P ∧
      ∀ᵐ x ∂P, Tendsto (fun n ↦ X n x) atTop (𝓝 (ℱ.limitProcess X P x)) :=
  ⟨memLp_one_iff_integrable.mp (hX.memLp_limitProcess hb one_ne_zero),
    hX.ae_tendsto_limitProcess hb⟩

theorem uniformly_integrable_submartingale_l1 (hX : Submartingale X ℱ P)
    (hu : UniformIntegrable X 1 P) :
    Tendsto (fun n ↦ eLpNorm (X n - ℱ.limitProcess X P) 1 P) atTop (𝓝 0) :=
  hX.tendsto_eLpNorm_one_limitProcess hu

theorem levy_upward_ae (Z : Ω → ℝ) :
    ∀ᵐ x ∂P, Tendsto (fun n ↦ P[Z | ℱ n] x) atTop (𝓝 (P[Z | ⨆ n, ℱ n] x)) :=
  tendsto_ae_condExp Z

theorem levy_upward_l1 (Z : Ω → ℝ) :
    Tendsto (fun n ↦ eLpNorm (P[Z | ℱ n] - P[Z | ⨆ n, ℱ n]) 1 P) atTop (𝓝 0) :=
  tendsto_eLpNorm_condExp Z

end Martingales

end Billingsley.Chapter06
