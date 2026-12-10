import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.Ring

/-! Selected results from Casella and Berger, *Statistical Inference*, Chapter 2. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory ENNReal

namespace CasellaBerger.Chapter02

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem transformed_event {X : Ω → ℝ} {g : ℝ → ℝ}
    (hX : Measurable X) (hg : Measurable g) {B : Set ℝ} (hB : MeasurableSet B) :
    (P.map (g ∘ X)) B = (P.map X) (g ⁻¹' B) := by
  rw [Measure.map_apply (hg.comp hX) hB, Measure.map_apply hX (hg hB)]
  rfl

theorem increasing_transform_cdf [IsProbabilityMeasure P] {X : Ω → ℝ} {g : ℝ → ℝ}
    (hX : Measurable X) (hg : Measurable g) (hm : StrictMono g) (x : ℝ) :
    cdf (P.map (g ∘ X)) (g x) = cdf (P.map X) x := by
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure P)
  have := (Measure.isProbabilityMeasure_map_iff (hg.comp hX).aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure P)
  have he : g ⁻¹' Iic (g x) = Iic x := by
    ext z
    exact hm.le_iff_le
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    transformed_event hX hg measurableSet_Iic, he]

/-- Interior uniform probabilities for the probability integral transform for a continuous CDF. -/
theorem probability_integral_transform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ : ℝ → ℝ))
    {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) :
    μ {x | cdf μ x ≤ u} = ENNReal.ofReal u := by
  have hleft : ∀ᶠ x in atBot, cdf μ x < u :=
    (tendsto_cdf_atBot μ).eventually (gt_mem_nhds h₀)
  have hright : ∀ᶠ x in atTop, u < cdf μ x :=
    (tendsto_cdf_atTop μ).eventually (lt_mem_nhds h₁)
  obtain ⟨a, ha⟩ := hleft.exists
  obtain ⟨b, hb⟩ := hright.exists
  obtain ⟨x, hx⟩ := intermediate_value_univ a b hc ⟨ha.le, hb.le⟩
  let D := {x | cdf μ x ≤ u}
  have hxD : x ∈ D := hx.le
  have hbD : BddAbove D := ⟨b, fun z hz ↦ le_of_not_gt fun h ↦
    (not_le_of_gt (hb.trans_le (monotone_cdf μ h.le))) hz⟩
  have hs : sSup D ∈ D := (isClosed_le hc continuous_const).csSup_mem ⟨x, hxD⟩ hbD
  have hsu : cdf μ (sSup D) = u :=
    le_antisymm hs (hx ▸ monotone_cdf μ (le_csSup hbD hxD))
  have hD : D = Iic (sSup D) := by
    ext z
    exact ⟨fun hz ↦ le_csSup hbD hz, fun hz ↦ (monotone_cdf μ hz).trans hs⟩
  change μ D = ENNReal.ofReal u
  rw [hD, ← ofReal_cdf, hsu]

theorem density_change_of_variables (inv : ℝ ≃ᵐ ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    {f inv' : ℝ → ℝ} (hf : ∀ᵐ x, x ∈ inv '' B → 0 ≤ f x)
    (hi : IntegrableOn f (inv '' B))
    (hd : ∀ x ∈ B, HasDerivWithinAt inv (inv' x) B x) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map inv.symm B =
      ENNReal.ofReal (∫ x in B, |inv' x| * f (inv x)) :=
  inv.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul hB hf hi hd

theorem expectation_of_transform {X : Ω → ℝ} {g : ℝ → ℝ} (hX : AEMeasurable X P)
    (hg : AEStronglyMeasurable g (P.map X)) :
    (∫ x, g x ∂P.map X) = ∫ w, g (X w) ∂P :=
  integral_map hX hg

theorem expectation_add {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    (∫ w, X w + Y w ∂P) = (∫ w, X w ∂P) + ∫ w, Y w ∂P :=
  integral_add hX hY

theorem expectation_affine [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (a b : ℝ) :
    (∫ w, a * X w + b ∂P) = a * (∫ w, X w ∂P) + b := by
  rw [integral_add (hX.const_mul a) (integrable_const b), integral_const_mul, integral_const]
  simp

theorem variance_second_moment [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    variance X P = (∫ w, (X w)^2 ∂P) - (∫ w, X w ∂P)^2 :=
  variance_eq_sub hX

theorem variance_affine [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X P) (a b : ℝ) :
    variance (fun w ↦ a * X w + b) P = a^2 * variance X P := by
  rw [variance_add_const (hX.const_mul a) b, variance_const_mul]

theorem mean_squared_loss [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (c : ℝ) :
    (∫ w, (X w - c)^2 ∂P) = variance X P + ((∫ w, X w ∂P) - c)^2 := by
  have hY : MemLp (fun w ↦ X w - c) 2 P := hX.sub (memLp_const c)
  have hV := variance_second_moment hY
  rw [variance_sub_const hX.aestronglyMeasurable c] at hV
  have he : (∫ w, X w - c ∂P) = (∫ w, X w ∂P) - c := by
    simpa [sub_eq_add_neg] using expectation_affine (hX.integrable (by norm_num)) 1 (-c)
  rw [he] at hV
  exact (eq_add_of_sub_eq hV.symm)

theorem mgf_at_zero [IsProbabilityMeasure P] (X : Ω → ℝ) : mgf X P 0 = 1 :=
  mgf_zero

theorem mgf_affine (X : Ω → ℝ) (a b t : ℝ) :
    mgf (fun w ↦ a * X w + b) P t = Real.exp (t*b) * mgf X P (a*t) := by
  rw [mgf_add_const, mgf_const_mul, mul_comm]

theorem moments_from_mgf {X : Ω → ℝ} (h : 0 ∈ interior (integrableExpSet X P)) (n : ℕ) :
    iteratedDeriv n (mgf X P) 0 = ∫ w, (X w)^n ∂P :=
  iteratedDeriv_mgf_zero h n

theorem mgf_derivative {X : Ω → ℝ} {t : ℝ} (h : t ∈ interior (integrableExpSet X P)) :
    HasDerivAt (mgf X P) (∫ w, X w * Real.exp (t * X w) ∂P) t :=
  hasDerivAt_mgf h

theorem continuous_expectation_of_dominated {F : ℝ → Ω → ℝ} {t : ℝ} {bound : Ω → ℝ}
    (hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) P)
    (hb : ∀ᶠ s in 𝓝 t, ∀ᵐ w ∂P, ‖F s w‖ ≤ bound w)
    (hi : Integrable bound P) (hc : ∀ᵐ w ∂P, ContinuousAt (fun s ↦ F s w) t) :
    ContinuousAt (fun s ↦ ∫ w, F s w ∂P) t :=
  continuousAt_of_dominated hm hb hi hc

theorem differentiate_expectation_of_dominated {F D : ℝ → Ω → ℝ}
    {t : ℝ} {S : Set ℝ} {bound : Ω → ℝ} (hS : S ∈ 𝓝 t)
    (hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) P) (hi : Integrable (F t) P)
    (hDm : AEStronglyMeasurable (D t) P)
    (hb : ∀ᵐ w ∂P, ∀ s ∈ S, ‖D s w‖ ≤ bound w) (hbi : Integrable bound P)
    (hd : ∀ᵐ w ∂P, ∀ s ∈ S, HasDerivAt (fun v ↦ F v w) (D s w) s) :
    Integrable (D t) P ∧ HasDerivAt (fun s ↦ ∫ w, F s w ∂P) (∫ w, D t w ∂P) t :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hm hi hDm hb hbi hd

open Complex in
theorem law_of_near_mgf {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (hzX : 0 ∈ interior (integrableExpSet X P))
    (hzY : 0 ∈ interior (integrableExpSet Y Q))
    (he : mgf X P =ᶠ[𝓝 (0:ℝ)] mgf Y Q) :
    P.map X = Q.map Y := by
  let S : Set ℂ := {z | z.re ∈ interior (integrableExpSet X P)} ∩
    {z | z.re ∈ interior (integrableExpSet Y Q)}
  have hS : IsPreconnected S :=
    (((convex_integrableExpSet (X:=X) (μ:=P)).interior.linear_preimage reLm).inter
      ((convex_integrableExpSet (X:=Y) (μ:=Q)).interior.linear_preimage reLm)).isPreconnected
  have h0 : (0 : ℂ) ∈ S := ⟨by simpa using hzX, by simpa using hzY⟩
  have H : Set.EqOn (complexMGF X P) (complexMGF Y Q) S := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      ((analyticOnNhd_complexMGF (X:=X) (μ:=P)).mono inter_subset_left)
      ((analyticOnNhd_complexMGF (X:=Y) (μ:=Q)).mono inter_subset_right) hS h0 ?_
    have he' : ∀ᶠ (x : ℝ) in 𝓝[≠] (0 : ℝ),
        complexMGF X P x = complexMGF Y Q x := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with x hx
      simp [complexMGF_ofReal, hx]
    have h_real := he'.frequently
    rw [frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n ↦ xs n, ?_, hx_eq⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    exact ⟨by simpa only [← ofReal_zero, tendsto_ofReal_iff] using hx_tendsto.1,
      by simpa using hx_tendsto.2⟩
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hX, ← complexMGF_mul_I hY]
  exact H ⟨by simpa using hzX, by simpa using hzY⟩

theorem weak_convergence_iff_characteristic {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} :
    Tendsto μ atTop (𝓝 ν) ↔
      ∀ t : ℝ, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (charFun ν t)) :=
  ProbabilityMeasure.tendsto_iff_tendsto_charFun

end CasellaBerger.Chapter02
