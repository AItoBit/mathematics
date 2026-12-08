import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Selected results from Chapter 3 of Billingsley's *Probability and Measure*. -/

open Filter Finset Function MeasureTheory Set
open scoped ENNReal Function Interval Topology

namespace Billingsley.Chapter03

section NonnegativeIntegral

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem simple_integral (f : SimpleFunc Ω ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ∑ y ∈ f.range, y * μ (f ⁻¹' {y}) := by
  rw [f.lintegral_eq_lintegral μ]
  rfl

theorem nonnegative_integral_monotone {f g : Ω → ℝ≥0∞} (h : f ≤ᵐ[μ] g) :
    (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, g x ∂μ :=
  lintegral_mono_ae h

theorem nonnegative_integral_linear {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (a b : ℝ≥0∞) :
    (∫⁻ x, a * f x + b * g x ∂μ) = a * (∫⁻ x, f x ∂μ) + b * (∫⁻ x, g x ∂μ) := by
  rw [lintegral_add_left (hf.const_mul a), lintegral_const_mul a hf, lintegral_const_mul b hg]

theorem nonnegative_integral_zero_iff {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = 0 ↔ f =ᵐ[μ] 0 :=
  lintegral_eq_zero_iff hf

theorem nonnegative_integral_positive_iff {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (0 < ∫⁻ x, f x ∂μ) ↔ 0 < μ (Function.support f) :=
  lintegral_pos_iff_support hf

theorem finite_integral_finite_ae {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hi : (∫⁻ x, f x ∂μ) < ∞) : ∀ᵐ x ∂μ, f x < ∞ :=
  ae_lt_top hf hi.ne

theorem monotone_convergence {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hm : ∀ᵐ x ∂μ, Monotone (fun n ↦ f n x)) :
    (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ :=
  lintegral_iSup_ae hf (fun n ↦ hm.mono (fun _ hx ↦ hx (Nat.le_succ n)))

theorem fatou {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    (∫⁻ x, liminf (fun n ↦ f n x) atTop ∂μ) ≤
      liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le hf

theorem integrate_nonnegative_series {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) :
    (∫⁻ x, ∑' n, f n x ∂μ) = ∑' n, ∫⁻ x, f n x ∂μ :=
  lintegral_tsum (fun n ↦ (hf n).aemeasurable)

theorem integrate_disjoint_union {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) (f : Ω → ℝ≥0∞) :
    (∫⁻ x in ⋃ n, A n, f x ∂μ) = ∑' n, ∫⁻ x in A n, f x ∂μ :=
  lintegral_iUnion hm hd f

theorem nonnegative_integrals_determine_function [SigmaFinite μ] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ A, MeasurableSet A → (∫⁻ x in A, f x ∂μ) = ∫⁻ x in A, g x ∂μ) :
    f =ᵐ[μ] g :=
  ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf hg (fun A hA _ ↦ h A hA)

theorem integrate_nonnegative_against_density {f w : Ω → ℝ≥0∞}
    (hf : Measurable f) (hw : Measurable w) :
    (∫⁻ x, f x ∂μ.withDensity w) = ∫⁻ x, w x * f x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul μ hw hf

theorem integrate_nonnegative_against_pushforward {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ≥0∞} (hT : Measurable T) (hf : Measurable f) :
    (∫⁻ y, f y ∂Measure.map T μ) = ∫⁻ x, f (T x) ∂μ :=
  lintegral_map hf hT

end NonnegativeIntegral

section SignedIntegral

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_monotone {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : f ≤ᵐ[μ] g) : (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ :=
  integral_mono_ae hf hg h

theorem integral_linear {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (a b : ℝ) :
    (∫ x, a * f x + b * g x ∂μ) = a * (∫ x, f x ∂μ) + b * (∫ x, g x ∂μ) := by
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

theorem dominated_convergence {f : ℕ → Ω → ℝ} {g b : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hb : Integrable b μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    (∀ n, Integrable (f n) μ) ∧ Integrable g μ ∧
      Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine ⟨fun n ↦ hb.mono' (hf n) (hdom n), hb.mono' ?_ ?_, ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  · rw [← ae_all_iff] at hdom
    filter_upwards [hdom, hlim] with x hbound hx
    exact le_of_tendsto hx.norm (Eventually.of_forall hbound)
  · exact tendsto_integral_of_dominated_convergence b hf hb hdom hlim

theorem bounded_convergence [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (c : ℝ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ c)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  (dominated_convergence hf (integrable_const c) hbound hlim).2.2

theorem integrate_dominated_partial_sums {f : ℕ → Ω → ℝ} {g b : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hb : Integrable b μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖∑ i ∈ range n, f i x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ∑ i ∈ range n, f i x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ Tendsto (fun n ↦ ∫ x, ∑ i ∈ range n, f i x ∂μ) atTop
      (𝓝 (∫ x, g x ∂μ)) := by
  exact (dominated_convergence
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ (fun i _ ↦ hf i)) hb hdom hlim).2

theorem integrate_disjoint_union_signed {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A))
    {f : Ω → ℝ} (hf : IntegrableOn f (⋃ n, A n) μ) :
    (∫ x in ⋃ n, A n, f x ∂μ) = ∑' n, ∫ x in A n, f x ∂μ :=
  integral_iUnion hm hd hf

theorem signed_integrals_determine_function {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ A, MeasurableSet A → (∫ x in A, f x ∂μ) = ∫ x in A, g x ∂μ) :
    f =ᵐ[μ] g :=
  Integrable.ae_eq_of_forall_setIntegral_eq f g hf hg (fun A hA _ ↦ h A hA)

theorem integrate_against_density {w : Ω → ℝ≥0∞} (hw : Measurable w)
    (hfinite : ∀ᵐ x ∂μ, w x < ∞) (f : Ω → ℝ) :
    (∫ x, f x ∂μ.withDensity w) = ∫ x, (w x).toReal * f x ∂μ :=
  integral_withDensity_eq_integral_toReal_smul hw hfinite f

theorem integrate_against_pushforward {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ} (hT : Measurable T) (hf : Measurable f) :
    (∫ y, f y ∂Measure.map T μ) = ∫ x, f (T x) ∂μ :=
  integral_map hT.aemeasurable hf.aestronglyMeasurable

theorem continuous_under_integral {F : ℝ → Ω → ℝ} {t : ℝ} {b : Ω → ℝ}
    (hm : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (F u) μ) (hb : Integrable b μ)
    (hbound : ∀ᶠ u in 𝓝 t, ∀ᵐ x ∂μ, ‖F u x‖ ≤ b x)
    (hc : ∀ᵐ x ∂μ, ContinuousAt (fun u ↦ F u x) t) :
    ContinuousAt (fun u ↦ ∫ x, F u x ∂μ) t :=
  tendsto_integral_filter_of_dominated_convergence b hm hbound hb hc

theorem differentiate_under_integral {F D : ℝ → Ω → ℝ} {t : ℝ}
    {S : Set ℝ} (hS : S ∈ 𝓝 t)
    (hm : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (F u) μ) (hi : Integrable (F t) μ)
    (hdm : AEStronglyMeasurable (D t) μ) {b : Ω → ℝ} (hb : Integrable b μ)
    (hbound : ∀ᵐ x ∂μ, ∀ u ∈ S, ‖D u x‖ ≤ b x)
    (hderiv : ∀ᵐ x ∂μ, ∀ u ∈ S, HasDerivAt (fun v ↦ F v x) (D u x) u) :
    Integrable (D t) μ ∧ HasDerivAt (fun u ↦ ∫ x, F u x ∂μ) (∫ x, D t x ∂μ) t :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hm hi hdm hbound hb hderiv

/-- Scheffé's convergence conclusion for nonnegative densities of equal finite mass. -/
theorem scheffe_l1 {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hfn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x) (hgn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hmass : ∀ n, (∫ x, f n x ∂μ) = ∫ x, g x ∂μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  let common := fun n x ↦ min (f n x) (g x)
  have hcmeas (n : ℕ) : AEStronglyMeasurable (common n) μ :=
    ((hf n).aemeasurable.min hg.aemeasurable).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖common n x‖ ≤ g x := by
    filter_upwards [hfn n, hgn] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
    exact min_le_right _ _
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n ↦ common n x) atTop (𝓝 (g x)) := by
    filter_upwards [hlim] with x hx
    simpa only [common, min_self] using
      hx.min (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ g x) atTop (𝓝 (g x)))
  obtain ⟨hcint, _, hconv⟩ := dominated_convergence hcmeas hg hdom hpoint
  have heq (n : ℕ) : (∫ x, |f n x - g x| ∂μ) =
      (∫ x, g x ∂μ) + (∫ x, g x ∂μ) - 2 * (∫ x, common n x ∂μ) := by
    calc
      _ = ∫ x, f n x + g x - 2 * common n x ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rcases le_total (f n x) (g x) with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), show common n x = f n x from min_eq_left h]
          ring
        · rw [abs_of_nonneg (sub_nonneg.mpr h), show common n x = g x from min_eq_right h]
          ring
      _ = (∫ x, f n x + g x ∂μ) - (∫ x, 2 * common n x ∂μ) :=
        integral_sub ((hf n).add hg) ((hcint n).const_mul 2)
      _ = _ := by rw [integral_add (hf n) hg, integral_const_mul, hmass n]
  simp_rw [heq]
  have htwo : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hconst : Tendsto (fun _ : ℕ ↦ (∫ x, g x ∂μ) + (∫ x, g x ∂μ))
      atTop (𝓝 ((∫ x, g x ∂μ) + (∫ x, g x ∂μ))) := tendsto_const_nhds
  have hz : (∫ x, g x ∂μ) + (∫ x, g x ∂μ) - 2 * (∫ x, g x ∂μ) = 0 := by ring
  rw [← hz]
  exact hconst.sub (htwo.mul hconv)

theorem set_integral_difference_le_l1 {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (A : Set Ω) :
    |(∫ x in A, f x ∂μ) - (∫ x in A, g x ∂μ)| ≤ ∫ x, |f x - g x| ∂μ := by
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  calc
    _ ≤ ∫ x in A, |f x - g x| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ.restrict A) (fun x ↦ f x - g x))
    _ ≤ _ := setIntegral_le_integral (hf.sub hg).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)

theorem vitali_forward [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hui : UniformIntegrable f 1 μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ Tendsto (fun n ↦ eLpNorm (f n - g) 1 μ) atTop (𝓝 0) :=
  ⟨hui.integrable_of_ae_tendsto hlim,
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hui.aestronglyMeasurable
      (hui.memLp_of_ae_tendsto hlim one_ne_zero) hui.unifIntegrable hlim⟩

end SignedIntegral

section EuclideanIntegration

theorem compactly_supported_approximation {f : ℝ → ℝ} (hf : Integrable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∫ x, |f x - g x|) < ε := by
  obtain ⟨g, hs, he, hc, _⟩ := hf.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  exact ⟨g, hc, hs, (by simpa only [Real.norm_eq_abs] using he.trans_lt (half_lt_self hε))⟩

theorem fundamental_theorem_of_calculus {F f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x) (hi : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

theorem integration_by_parts {u v du dv : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (uIcc a b)) (hv : ContinuousOn v (uIcc a b))
    (hdu : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt u (du x) x)
    (hdv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt v (dv x) x)
    (hiu : IntervalIntegrable du volume a b) (hiv : IntervalIntegrable dv volume a b) :
    (∫ x in a..b, u x * dv x) = u b * v b - u a * v a - ∫ x in a..b, du x * v x :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv hdu hdv hiu hiv

theorem jacobian_change_of_variables {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {A : Set E} (hA : MeasurableSet A)
    {T : E → E} {D : E → E →L[ℝ] E}
    (hd : ∀ x ∈ A, HasFDerivWithinAt T (D x) A x) (hinj : InjOn T A) (f : E → ℝ≥0∞) :
    (∫⁻ y in T '' A, f y ∂μ) = ∫⁻ x in A, ENNReal.ofReal |(D x).det| * f (T x) ∂μ :=
  lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hA hd hinj f

end EuclideanIntegration

section Products

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure E}

theorem measurable_sections {S : Set (Ω × E)} (hS : MeasurableSet S) :
    (∀ x, MeasurableSet ((fun y ↦ (x, y)) ⁻¹' S)) ∧
      (∀ y, MeasurableSet ((fun x ↦ (x, y)) ⁻¹' S)) :=
  ⟨fun _ ↦ measurable_prodMk_left hS, fun _ ↦ measurable_prodMk_right hS⟩

theorem measurable_function_sections {f : Ω × E → ℝ} (hf : Measurable f) :
    (∀ x, Measurable (fun y ↦ f (x, y))) ∧
      (∀ y, Measurable (fun x ↦ f (x, y))) :=
  ⟨fun _ ↦ hf.comp measurable_prodMk_left, fun _ ↦ hf.comp measurable_prodMk_right⟩

theorem product_rectangles [SigmaFinite ν] (A : Set Ω) (B : Set E) :
    (μ.prod ν) (A ×ˢ B) = μ A * ν B :=
  Measure.prod_prod A B

theorem product_measure_unique [SigmaFinite μ] [SigmaFinite ν] :
    ∃! ρ : Measure (Ω × E),
      ∀ A B, MeasurableSet A → MeasurableSet B → ρ (A ×ˢ B) = μ A * ν B :=
  ⟨μ.prod ν, fun A B _ _ ↦ product_rectangles A B, fun _ h ↦ (Measure.prod_eq h).symm⟩

theorem tonelli [SigmaFinite μ] [SigmaFinite ν] {f : Ω × E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν :=
  ⟨lintegral_prod f hf.aemeasurable, lintegral_prod_symm f hf.aemeasurable⟩

theorem tonelli_measurable_iterated_integrands [SigmaFinite μ] [SigmaFinite ν]
    {f : Ω × E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x ↦ ∫⁻ y, f (x, y) ∂ν) ∧ Measurable (fun y ↦ ∫⁻ x, f (x, y) ∂μ) :=
  ⟨hf.lintegral_prod_right', hf.lintegral_prod_left'⟩

theorem fubini_integrable_iterated_integrands [SigmaFinite μ] [SigmaFinite ν]
    {f : Ω × E → ℝ} (hf : Integrable f (μ.prod ν)) :
    Integrable (fun x ↦ ∫ y, f (x, y) ∂ν) μ ∧ Integrable (fun y ↦ ∫ x, f (x, y) ∂μ) ν :=
  ⟨hf.integral_prod_left, hf.integral_prod_right⟩

theorem fubini [SigmaFinite μ] [SigmaFinite ν] {f : Ω × E → ℝ}
    (hf : Integrable f (μ.prod ν)) :
    (∫ z, f z ∂μ.prod ν) = (∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
    (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν :=
  ⟨integral_prod f hf, integral_prod_symm f hf⟩

end Products

section LpSpace

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem holder_nonnegative {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Ω → ℝ}
    (hfn : 0 ≤ᵐ[μ] f) (hgn : 0 ≤ᵐ[μ] g)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    (∫ x, f x * g x ∂μ) ≤
      (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg hpq hfn hgn hf hg

theorem lp_complete (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (Lp ℝ p μ) :=
  inferInstance

theorem simple_functions_dense (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense (Lp.simpleFunc ℝ p μ : Set (Lp ℝ p μ)) :=
  Lp.simpleFunc.dense hp

theorem lp_separable [MeasurableSpace.CountablyGenerated Ω] [SigmaFinite μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p < ∞) :
    TopologicalSpace.SeparableSpace (Lp ℝ p μ) := by
  let : Fact (p ≠ ∞) := ⟨hp.ne⟩
  infer_instance

end LpSpace

end Billingsley.Chapter03
