import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OuterMeasure
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Probability.CDF

/-! Selected results from Billingsley's *Probability and Measure*, Chapter 2. -/

open Filter Function MeasureTheory MeasurableSpace Set
open scoped ENNReal Function Topology symmDiff

namespace Billingsley.Chapter02

section Measures

variable {Ω : Type*}

theorem trace_of_generated_sigma_algebra (C : Set (Set Ω)) (S : Set Ω) :
    (generateFrom C).comap (Subtype.val : S → Ω) =
      generateFrom (preimage (Subtype.val : S → Ω) '' C) :=
  comap_generateFrom

variable [MeasurableSpace Ω] {μ ν : Measure Ω}

theorem continuity_from_below {A : ℕ → Set Ω} (hA : Monotone A) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) :=
  tendsto_measure_iUnion_atTop hA

theorem continuity_from_above {A : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (A n))
    (hA : Antitone A) (hf : ∃ n, μ (A n) < ∞) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) :=
  tendsto_measure_iInter_atTop (fun n ↦ (hm n).nullMeasurableSet) hA
    (hf.imp fun _ h ↦ h.ne)

theorem countable_subadditivity (A : ℕ → Set Ω) :
    μ (⋃ n, A n) ≤ ∑' n, μ (A n) :=
  measure_iUnion_le A

theorem countable_positive_disjoint_sets [SFinite μ] {ι : Type*}
    {A : ι → Set Ω} (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    Set.Countable { i | 0 < μ (A i) } :=
  Measure.countable_meas_pos_of_disjoint_iUnion hm hd

theorem agreement_on_generating_pi_system {C : Set (Set Ω)} {B : ℕ → Set Ω}
    (hgen : ‹MeasurableSpace Ω› = generateFrom C) (hC : IsPiSystem C)
    (hcover : ⋃ n, B n = univ) (hB : ∀ n, B n ∈ C)
    (hfinite : ∀ n, μ (B n) < ∞) (heq : ∀ A ∈ C, μ A = ν A) : μ = ν :=
  Measure.ext_of_generateFrom_of_iUnion C B hgen hC hcover hB (fun n ↦ (hfinite n).ne) heq

theorem finite_measure_agreement_on_generators [IsFiniteMeasure μ]
    {C : Set (Set Ω)} {B : ℕ → Set Ω}
    (hgen : ‹MeasurableSpace Ω› = generateFrom C) (hC : IsPiSystem C)
    (hcover : ⋃ n, B n = univ) (hB : ∀ n, B n ∈ C)
    (heq : ∀ A ∈ C, μ A = ν A) : μ = ν :=
  agreement_on_generating_pi_system hgen hC hcover hB (fun _ ↦ measure_lt_top _ _) heq

theorem extend_semiring_content {C : Set (Set Ω)} (hgen : ‹MeasurableSpace Ω› = generateFrom C)
    (hC : IsSetSemiring C) (p : AddContent ℝ≥0∞ C) (hsub : p.IsSigmaSubadditive) :
    ∃ P : Measure Ω, ∀ A ∈ C, P A = p A :=
  ⟨p.measure hC hgen.le hsub, fun _ hA ↦ p.measure_eq hC hgen hsub hA⟩

theorem extend_field_premeasure {C : Set (Set Ω)} (hgen : ‹MeasurableSpace Ω› = generateFrom C)
    (hC : IsSetRing C) (p : AddContent ℝ≥0∞ C)
    (hadd : ∀ A : ℕ → Set Ω, (∀ n, A n ∈ C) → (⋃ n, A n) ∈ C →
      Pairwise (Disjoint on A) → p (⋃ n, A n) = ∑' n, p (A n)) :
    ∃ P : Measure Ω, ∀ A ∈ C, P A = p A :=
  extend_semiring_content hgen hC.isSetSemiring p
    (isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC hadd)

theorem finite_measure_semiring_approximation [IsFiniteMeasure μ]
    {C D : Set (Set Ω)} (hgen : ‹MeasurableSpace Ω› = generateFrom C) (hC : IsSetSemiring C)
    (hD : D.Countable) (hDC : D ⊆ C) (hcover : ⋃₀ D = univ)
    {A : Set Ω} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B ∈ supClosure C, μ (B ∆ A) < ε :=
  exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring hC
    ⟨D, hD, hDC, by simp [hcover]⟩ hgen hA hε

theorem finite_disjoint_semiring_approximation [IsFiniteMeasure μ]
    {C D : Set (Set Ω)} (hgen : ‹MeasurableSpace Ω› = generateFrom C) (hC : IsSetSemiring C)
    (hD : D.Countable) (hDC : D ⊆ C) (hcover : ⋃₀ D = univ)
    {A : Set Ω} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Set Ω, ∃ P : Finpartition B, ↑P.parts ⊆ C ∧ μ (B ∆ A) < ε := by
  obtain ⟨B, hB, herror⟩ := finite_measure_semiring_approximation (μ := μ)
    hgen hC hD hDC hcover hA hε
  obtain ⟨P, hP⟩ := hC.mem_supClosure_iff.mp hB
  exact ⟨B, P, hP, herror⟩

end Measures

section OuterMeasures

variable {Ω : Type*}

/-- Carathéodory's measurable sets carry the restriction of the outer measure. -/
theorem caratheodory_restriction (m : OuterMeasure Ω) :
    ∃ μ : @Measure Ω m.caratheodory, ∀ A, MeasurableSet[m.caratheodory] A → μ A = m A :=
  ⟨@OuterMeasure.toMeasure Ω m.caratheodory m le_rfl,
    fun _ hA ↦ @toMeasure_apply Ω m.caratheodory m le_rfl _ hA⟩

end OuterMeasures

section Euclidean

variable {ι : Type*} [Fintype ι]

theorem lebesgue_translation (A : Set (ι → ℝ)) (v : ι → ℝ) :
    volume ((fun x ↦ v + x) ⁻¹' A) = volume A :=
  measure_preimage_add _ _ _

theorem lebesgue_translation_image (A : Set (ι → ℝ)) (v : ι → ℝ) :
    volume ((fun x ↦ v + x) '' A) = volume A := by
  change volume ((Homeomorph.addLeft v) '' A) = volume A
  rw [Homeomorph.image_eq_preimage_symm]
  exact lebesgue_translation A (-v)

theorem measurable_translated_set (v : ι → ℝ) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    MeasurableSet ((fun x ↦ v + x) '' A) :=
  (Homeomorph.addLeft v).toMeasurableEquiv.measurableSet_image.mpr hA

theorem measurable_nonsingular_linear_image (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hT : LinearMap.det T ≠ 0) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    MeasurableSet (T '' A) :=
  (T.equivOfDetNeZero hT).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hA

theorem lebesgue_linear_image (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (A : Set (ι → ℝ)) :
    volume (T '' A) = ENNReal.ofReal |LinearMap.det T| * volume A :=
  Measure.addHaar_image_linearMap volume T A

theorem lebesgue_linear_pushforward (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hT : LinearMap.det T ≠ 0) :
    Measure.map T volume = ENNReal.ofReal (|(LinearMap.det T)⁻¹|) • volume :=
  Real.map_linearMap_volume_pi_eq_smul_volume_pi hT

theorem rectangle_volume (a b : ι → ℝ) :
    volume (Set.pi univ (fun i ↦ Ioc (a i) (b i))) =
      ∏ i, ENNReal.ofReal (b i - a i) :=
  Real.volume_pi_Ioc

theorem stieltjes_measure_unique (F : StieltjesFunction ℝ) :
    ∃! μ : Measure ℝ, ∀ a b, μ (Ioc a b) = ENNReal.ofReal (F b - F a) := by
  refine ⟨F.measure, F.measure_Ioc, fun μ hμ ↦ ?_⟩
  symm
  exact F.measure.ext_of_Ioc μ (fun a b _ ↦ (F.measure_Ioc a b).trans (hμ a b).symm)

end Euclidean

section Regularity

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}

/-- Open approximation of a measurable set, with an error bound even when the set is infinite. -/
theorem open_approximation [SigmaFinite μ] [Measure.OuterRegular μ] {A : Set E}
    (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U, A ⊆ U ∧ IsOpen U ∧ μ (U \ A) < ε := by
  obtain ⟨δ, hdpos, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  let B := fun n ↦ A ∩ spanningSets μ n
  have hB (n : ℕ) : MeasurableSet (B n) := hA.inter (measurableSet_spanningSets μ n)
  have hBfin (n : ℕ) : μ (B n) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
  choose U hsub hopen _ herr using
    fun n ↦ (hB n).exists_isOpen_sdiff_lt (hBfin n) (hdpos n).ne'
  have hcover : ⋃ n, B n = A := by
    simp only [B, ← inter_iUnion, iUnion_spanningSets, inter_univ]
  refine ⟨⋃ n, U n, hcover ▸ iUnion_mono hsub, isOpen_iUnion hopen, ?_⟩
  calc
    μ ((⋃ n, U n) \ A) ≤ μ (⋃ n, U n \ B n) := by
      apply measure_mono
      rintro x ⟨hx, hxA⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n, hn, fun h ↦ hxA h.1⟩
    _ ≤ ∑' n, μ (U n \ B n) := measure_iUnion_le _
    _ ≤ ∑' n, δ n := tsum_le_tsum (fun n ↦ (herr n).le)
    _ < ε := hsum

theorem closed_open_approximation [SigmaFinite μ] [Measure.OuterRegular μ] {A : Set E}
    (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C U, IsClosed C ∧ IsOpen U ∧ C ⊆ A ∧ A ⊆ U ∧ μ (U \ C) < ε := by
  have hhalf := (ENNReal.half_pos hε).ne'
  obtain ⟨U, hAU, hU, hδU⟩ := open_approximation (μ := μ) hA hhalf
  obtain ⟨V, hAV, hV, hδV⟩ := open_approximation (μ := μ) hA.compl hhalf
  have hC : Vᶜ ⊆ A := by simpa using compl_subset_compl.mpr hAV
  refine ⟨Vᶜ, U, hV.isClosed_compl, hU, hC, hAU, ?_⟩
  have hsub : U \ Vᶜ ⊆ (U \ A) ∪ (V \ Aᶜ) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Or.inr ⟨by simpa using hx.2, by simpa using ha⟩
    · exact Or.inl ⟨hx.1, ha⟩
  calc
    μ (U \ Vᶜ) ≤ μ ((U \ A) ∪ (V \ Aᶜ)) := measure_mono hsub
    _ ≤ μ (U \ A) + μ (V \ Aᶜ) := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hδU hδV
    _ = ε := ENNReal.add_halves ε

theorem compact_inner_regularity [Measure.InnerRegularCompactLTTop μ] {A : Set E}
    (hA : MeasurableSet A) (hfin : μ A < ∞) :
    μ A = ⨆ (K) (_ : K ⊆ A) (_ : IsCompact K), μ K :=
  hA.measure_eq_iSup_isCompact_of_ne_top hfin.ne

end Regularity

theorem euclidean_closed_open_approximation {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ] {A : Set (ι → ℝ)}
    (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C U, IsClosed C ∧ IsOpen U ∧ C ⊆ A ∧ A ⊆ U ∧ μ (U \ C) < ε :=
  closed_open_approximation hA hε

theorem euclidean_compact_inner_regularity {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ] {A : Set (ι → ℝ)}
    (hA : MeasurableSet A) (hfin : μ A < ∞) :
    μ A = ⨆ (K) (_ : K ⊆ A) (_ : IsCompact K), μ K :=
  compact_inner_regularity hA hfin

section Mappings

variable {Ω E G : Type*} [MeasurableSpace Ω]

theorem measurable_on_generators {C : Set (Set E)} {f : Ω → E}
    (h : ∀ A ∈ C, MeasurableSet (f ⁻¹' A)) : @Measurable Ω E _ (generateFrom C) f :=
  measurable_generateFrom h

theorem composition_measurable [MeasurableSpace E] [MeasurableSpace G] {f : Ω → E}
    {g : E → G} (hf : Measurable f) (hg : Measurable g) : Measurable (g ∘ f) :=
  hg.comp hf

theorem continuous_euclidean_measurable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℝ) → (κ → ℝ)} (hf : Continuous f) : Measurable f :=
  hf.measurable

theorem measurable_coordinates {ι : Type*} {f : Ω → ι → ℝ} :
    Measurable f ↔ ∀ i, Measurable (fun ω ↦ f ω i) :=
  measurable_pi_iff

theorem measurable_pointwise_limit {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ ω, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Measurable g :=
  measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hg)

theorem measurable_extended_real_limsup {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ limsup (fun n ↦ f n ω) atTop) :=
  Measurable.limsup hf

theorem measurable_extended_real_liminf {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ liminf (fun n ↦ f n ω) atTop) :=
  Measurable.liminf hf

theorem measurable_convergence_locus {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {ω | ∃ a, Tendsto (fun n ↦ f n ω) atTop (𝓝 a)} :=
  measurableSet_exists_tendsto hf

theorem measurable_extended_real_sup {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ ⨆ n, f n ω) :=
  Measurable.iSup hf

theorem measurable_extended_real_inf {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ ⨅ n, f n ω) :=
  Measurable.iInf hf

theorem simple_approximation {f : Ω → ℝ} (hf : Measurable f) :
    ∃ s : ℕ → SimpleFunc Ω ℝ, ∀ ω, Tendsto (fun n ↦ s n ω) atTop (𝓝 (f ω)) :=
  ⟨hf.stronglyMeasurable.approx, hf.stronglyMeasurable.tendsto_approx⟩

/-- Theorem 13.5, with nonnegative values approached from below and nonpositive
values from above by simple functions. -/
theorem signed_monotone_simple_approximation {f : Ω → ℝ} (hf : Measurable f) :
    ∃ s : ℕ → SimpleFunc Ω ℝ,
      (∀ ω, Tendsto (fun n ↦ s n ω) atTop (𝓝 (f ω))) ∧
      (∀ ω, 0 ≤ f ω → Monotone (fun n ↦ s n ω) ∧ ∀ n, 0 ≤ s n ω) ∧
      (∀ ω, f ω ≤ 0 → Antitone (fun n ↦ s n ω) ∧ ∀ n, s n ω ≤ 0) := by
  let positive := fun ω ↦ ENNReal.ofReal (f ω)
  let negative := fun ω ↦ ENNReal.ofReal (-f ω)
  let make := fun (g : Ω → ℝ≥0∞) (n : ℕ) ↦ (SimpleFunc.eapprox g n).map ENNReal.toReal
  have hlim {g : Ω → ℝ≥0∞} (hg : Measurable g) (ω : Ω) (hfin : g ω ≠ ∞) :
      Tendsto (fun n ↦ make g n ω) atTop (𝓝 (g ω).toReal) := by
    simpa only [make, SimpleFunc.coe_map, Function.comp_def] using
      (ENNReal.tendsto_toReal hfin).comp (SimpleFunc.tendsto_eapprox hg ω)
  have hmono (g : Ω → ℝ≥0∞) (ω : Ω) : Monotone (fun n ↦ make g n ω) :=
    fun m n hmn ↦ ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top g n ω).ne
      (SimpleFunc.monotone_eapprox g hmn ω)
  have hzero {g : Ω → ℝ≥0∞} (hg : Measurable g) {ω : Ω} (hz : g ω = 0) (n : ℕ) :
      make g n ω = 0 := by
    have hle := le_iSup (fun k ↦ SimpleFunc.eapprox g k ω) n
    rw [SimpleFunc.iSup_eapprox_apply hg, hz] at hle
    change (SimpleFunc.eapprox g n ω).toReal = 0
    rw [nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]
  have hpos : Measurable positive := hf.ennreal_ofReal
  have hneg : Measurable negative := hf.neg.ennreal_ofReal
  have hnn (g : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : 0 ≤ make g n ω :=
    ENNReal.toReal_nonneg
  refine ⟨fun n ↦ make positive n - make negative n, ?_, ?_, ?_⟩
  · intro ω
    have heq : (positive ω).toReal - (negative ω).toReal = f ω := by
      rcases le_total 0 (f ω) with h | h
      · simp [positive, negative, ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
      · simp [positive, negative, ENNReal.toReal_ofReal (neg_nonneg.mpr h), ENNReal.ofReal_eq_zero.mpr h]
    rw [← heq]
    exact (hlim hpos ω ENNReal.ofReal_ne_top).sub (hlim hneg ω ENNReal.ofReal_ne_top)
  · intro ω hω
    have hz n := hzero hneg (ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hω)) n
    refine ⟨fun m n hmn ↦ ?_, fun n ↦ ?_⟩
    · simpa only [sub_apply, hz, sub_zero] using hmono positive ω hmn
    · simpa only [sub_apply, hz, sub_zero] using hnn positive n ω
  · intro ω hω
    have hz n := hzero hpos (ENNReal.ofReal_eq_zero.mpr hω) n
    refine ⟨fun m n hmn ↦ ?_, fun n ↦ ?_⟩
    · simpa only [sub_apply, hz, zero_sub] using neg_le_neg (hmono negative ω hmn)
    · simpa only [sub_apply, hz, zero_sub] using neg_nonpos.mpr (hnn negative n ω)

theorem pushforward_on_events [MeasurableSpace E] (μ : Measure Ω) {f : Ω → E}
    (hf : Measurable f) {A : Set E} (hA : MeasurableSet A) :
    Measure.map f μ A = μ (f ⁻¹' A) :=
  Measure.map_apply hf hA

end Mappings

theorem probability_realizes_cdf (F : StieltjesFunction ℝ)
    (h₀ : Tendsto F atBot (𝓝 0)) (h₁ : Tendsto F atTop (𝓝 1)) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ x, μ.real (Iic x) = F x := by
  have hF : IsProbabilityMeasure F.measure := F.isProbabilityMeasure h₀ h₁
  have hcdf : ProbabilityTheory.cdf F.measure = F :=
    ProbabilityTheory.cdf_measure_stieltjesFunction F h₀ h₁
  refine ⟨F.measure, ⟨hF, fun x ↦ ?_⟩, ?_⟩
  · rw [← ProbabilityTheory.cdf_eq_real, hcdf]
  · rintro ν ⟨hν, hνcdf⟩
    apply Measure.eq_of_cdf
    ext x
    rw [ProbabilityTheory.cdf_eq_real, hνcdf, hcdf]

theorem cdf_continuous_at_iff_no_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ContinuousAt (ProbabilityTheory.cdf μ) x ↔ μ {x} = 0 := by
  let F := ProbabilityTheory.cdf μ
  change ContinuousAt F x ↔ μ {x} = 0
  have hbelow : Function.leftLim F x ≤ F x := F.mono.leftLim_le le_rfl
  rw [F.mono.continuousAt_iff_leftLim_eq_rightLim, F.rightLim_eq,
    ← ProbabilityTheory.measure_cdf μ, StieltjesFunction.measure_singleton]
  change Function.leftLim F x = F x ↔ ENNReal.ofReal (F x - Function.leftLim F x) = 0
  rw [ENNReal.ofReal_eq_zero, sub_nonpos]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hbelow h⟩

/-- Under weak convergence, distribution functions converge at atom-free points of the limit. -/
theorem cdf_convergence_at_nonatoms {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hweak : Tendsto ν atTop (𝓝 μ)) (x : ℝ) (hx : (μ : Measure ℝ) {x} = 0) :
    Tendsto (fun n ↦ ProbabilityTheory.cdf (ν n : Measure ℝ) x) atTop
      (𝓝 (ProbabilityTheory.cdf (μ : Measure ℝ) x)) := by
  have hboundary : (μ : Measure ℝ) (frontier (Iic x)) = 0 :=
    measure_mono_null (frontier_Iic_subset x) hx
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hboundary
  simpa only [ProbabilityTheory.cdf_eq_real, measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) (Iic x))).comp h

theorem cdf_convergence_at_continuity_points {ν : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hweak : Tendsto ν atTop (𝓝 μ)) (x : ℝ)
    (hx : ContinuousAt (ProbabilityTheory.cdf (μ : Measure ℝ)) x) :
    Tendsto (fun n ↦ ProbabilityTheory.cdf (ν n : Measure ℝ) x) atTop
      (𝓝 (ProbabilityTheory.cdf (μ : Measure ℝ) x)) :=
  cdf_convergence_at_nonatoms hweak x ((cdf_continuous_at_iff_no_atom μ x).mp hx)

end Billingsley.Chapter02
