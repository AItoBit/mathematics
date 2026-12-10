import Mathlib.Probability.CDF
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-! Selected results from Casella and Berger, *Statistical Inference*, Chapter 9. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace CasellaBerger.Chapter09

variable {Θ X Y : Type*} [MeasurableSpace X]

/-- A confidence procedure's probability of covering a candidate under a true parameter. -/
noncomputable def coverage (P : Θ → Measure X) (C : X → Set Θ) (θ η : Θ) : ℝ≥0∞ :=
  P θ {x | η ∈ C x}

/-- Inverting a family of acceptance regions gives a confidence procedure. -/
def invertTests (A : Θ → Set X) (x : X) : Set Θ := {θ | x ∈ A θ}

omit [MeasurableSpace X] in
/-- Extracting acceptance regions is inverse to test inversion. -/
theorem test_inversion_round_trip (A : Θ → Set X) (C : X → Set Θ) :
    (∀ θ, {x | θ ∈ invertTests A x} = A θ) ∧
      (∀ x, invertTests (fun θ ↦ {y | θ ∈ C y}) x = C x) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Theorem 9.2.2, in both directions, for measurable acceptance regions. -/
theorem confidence_iff_test_level (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (C : X → Set Θ) (hC : ∀ θ, MeasurableSet {x | θ ∈ C x}) (α : ℝ≥0∞) :
    (∀ θ, 1 - α ≤ coverage P C θ θ) ↔ (∀ θ, P θ {x | θ ∈ C x}ᶜ ≤ α) := by
  simp only [coverage, prob_compl_eq_one_sub (hC _)]
  exact forall_congr' fun _ ↦ tsub_le_iff_tsub_le.symm

/-- Inversion of more powerful tests decreases false coverage for the alternatives
at which their power is greater. -/
theorem false_coverage_le_of_power {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {A B : Θ → Set X} {θ η : Θ} (hA : MeasurableSet (A η)) (hB : MeasurableSet (B η))
    (h : P θ (B η)ᶜ ≤ P θ (A η)ᶜ) :
    coverage P (invertTests A) θ η ≤ coverage P (invertTests B) θ η := by
  rw [prob_compl_eq_one_sub hA, prob_compl_eq_one_sub hB] at h
  have hc := tsub_le_iff_tsub_le.mp h
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at hc
  exact hc

/-- Inverting a measurable pivot with a common distribution gives exact coverage
equal to the probability of its calibration set under that distribution. -/
theorem pivotal_coverage [MeasurableSpace Y] (P : Θ → Measure X) (Q : Θ → X → Y)
    (ν : Measure Y) (B : Set Y) (hB : MeasurableSet B)
    (hQ : ∀ θ, HasLaw (Q θ) ν (P θ)) (θ : Θ) :
    coverage P (fun x ↦ {η | Q η x ∈ B}) θ θ = ν B := by
  change P θ (Q θ ⁻¹' B) = ν B
  rw [← Measure.map_apply_of_aemeasurable (hQ θ).aemeasurable hB, (hQ θ).map_eq]

/-- Solving the endpoint equations for a decreasing CDF parameterization. -/
theorem cdf_pivot_decreasing {F : ℝ → ℝ} (hF : StrictAnti F) {a b l u θ : ℝ}
    (hl : F l = b) (hu : F u = a) :
    θ ∈ Icc l u ↔ F θ ∈ Icc a b := by
  rw [mem_Icc, mem_Icc, ← hl, ← hu, hF.le_iff_ge, hF.le_iff_ge, and_comm]

/-- Solving the endpoint equations for an increasing CDF parameterization. -/
theorem cdf_pivot_increasing {F : ℝ → ℝ} (hF : StrictMono F) {a b l u θ : ℝ}
    (hl : F l = a) (hu : F u = b) :
    θ ∈ Icc l u ↔ F θ ∈ Icc a b := by
  rw [mem_Icc, mem_Icc, ← hl, ← hu, hF.le_iff_le, hF.le_iff_le]

-- The probability integral transform also appears in Chapter 2. This standalone
-- chapter uses the same interior-quantile proof, which allows flat CDF intervals.
private theorem cdf_pivot_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ : ℝ → ℝ)) {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) :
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

private theorem cdf_pivot_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ : ℝ → ℝ)) {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    μ {x | cdf μ x < a} = ENNReal.ofReal a := by
  refine le_antisymm ((measure_mono ?_).trans_eq (cdf_pivot_le μ hc ha hb)) ?_
  · exact fun x (hx : cdf μ x < a) ↦ hx.le
  · rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    by_contra! h
    obtain ⟨v, hv₀, hv₁⟩ := exists_between h
    have hpos : 0 < v := ENNReal.toReal_nonneg.trans_lt hv₀
    have hs : {x | cdf μ x ≤ v} ⊆ {x | cdf μ x < a} := fun _ hx ↦ lt_of_le_of_lt hx hv₁
    have he := measure_mono (μ := μ) hs
    rw [cdf_pivot_le μ hc hpos (hv₁.trans hb),
      ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at he
    exact (not_le_of_gt hv₀) he

theorem continuous_cdf_pivot_band (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ : ℝ → ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    μ {x | cdf μ x ∈ Icc a b} = ENNReal.ofReal (b - a) := by
  have he : {x | cdf μ x ∈ Icc a b} =
      {x | cdf μ x ≤ b} \ {x | cdf μ x < a} := by
    ext x
    simp [and_comm]
  have hsub : {x | cdf μ x < a} ⊆ {x | cdf μ x ≤ b} := fun _ hx ↦ le_trans (le_of_lt hx) hab
  rw [he, measure_sdiff hsub
      (measurableSet_lt hc.measurable measurable_const).nullMeasurableSet (measure_ne_top _ _),
    cdf_pivot_le μ hc (ha.trans_le hab) hb, cdf_pivot_lt μ hc ha (hab.trans_lt hb),
    ENNReal.ofReal_sub _ ha.le]

/-- Coverage for the interval obtained by solving the decreasing continuous
CDF endpoint equations at two interior probability levels. -/
theorem continuous_cdf_interval_coverage (P : ℝ → Measure ℝ)
    [∀ θ, IsProbabilityMeasure (P θ)] (hc : ∀ θ, Continuous (cdf (P θ) : ℝ → ℝ))
    (hm : ∀ x, StrictAnti (fun θ ↦ cdf (P θ) x))
    (l u : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hl : ∀ x, cdf (P (l x)) x = b) (hu : ∀ x, cdf (P (u x)) x = a) (θ : ℝ) :
    coverage P (fun x ↦ Icc (l x) (u x)) θ θ = ENNReal.ofReal (b - a) := by
  have he : {x | θ ∈ Icc (l x) (u x)} = {x | cdf (P θ) x ∈ Icc a b} := by
    ext x
    exact cdf_pivot_decreasing (hm x) (hl x) (hu x)
  rw [coverage, he, continuous_cdf_pivot_band _ (hc θ) ha hab hb]

/-- The increasing continuous CDF endpoint convention has the same exact coverage. -/
theorem continuous_cdf_interval_coverage_increasing (P : ℝ → Measure ℝ)
    [∀ θ, IsProbabilityMeasure (P θ)] (hc : ∀ θ, Continuous (cdf (P θ) : ℝ → ℝ))
    (hm : ∀ x, StrictMono (fun θ ↦ cdf (P θ) x))
    (l u : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hl : ∀ x, cdf (P (l x)) x = a) (hu : ∀ x, cdf (P (u x)) x = b) (θ : ℝ) :
    coverage P (fun x ↦ Icc (l x) (u x)) θ θ = ENNReal.ofReal (b - a) := by
  have he : {x | θ ∈ Icc (l x) (u x)} = {x | cdf (P θ) x ∈ Icc a b} := by
    ext x
    exact cdf_pivot_increasing (hm x) (hl x) (hu x)
  rw [coverage, he, continuous_cdf_pivot_band _ (hc θ) ha hab hb]

/-- Pratt's expected-size identity in Tonelli form, for a measurable confidence graph. -/
theorem pratt_expected_size [MeasurableSpace Θ] (μ : Measure X) (ν : Measure Θ)
    [SFinite μ] [SFinite ν] (G : Set (X × Θ)) (hG : MeasurableSet G) :
    (∫⁻ x, ν {θ | (x, θ) ∈ G} ∂μ) = ∫⁻ θ, μ {x | (x, θ) ∈ G} ∂ν := by
  change (∫⁻ x, ν (Prod.mk x ⁻¹' G) ∂μ) = ∫⁻ θ, μ ((fun x ↦ (x, θ)) ⁻¹' G) ∂ν
  exact (Measure.prod_apply hG).symm.trans (Measure.prod_apply_symm hG)

/-- The inclusive lower-tail probability evaluated at a finite observation
is super-uniform, even when the statistic has ties. -/
theorem finite_lower_tail_conservative [Finite X] (μ : Measure X) (T : X → ℝ) (a : ℝ≥0∞) :
    μ {x | μ {y | T y ≤ T x} ≤ a} ≤ a := by
  let R := {x | μ {y | T y ≤ T x} ≤ a}
  change μ R ≤ a
  by_cases hR : R.Nonempty
  · obtain ⟨x, hx, hmax⟩ := Set.exists_max_image R T R.toFinite hR
    exact (measure_mono (fun y (hy : y ∈ R) ↦ hmax y hy)).trans (show μ {y | T y ≤ T x} ≤ a from hx)
  · rw [Set.not_nonempty_iff_eq_empty.mp hR, measure_empty]
    exact zero_le

/-- The corresponding inclusive upper-tail probability is super-uniform. -/
theorem finite_upper_tail_conservative [Finite X] (μ : Measure X) (T : X → ℝ) (a : ℝ≥0∞) :
    μ {x | μ {y | T x ≤ T y} ≤ a} ≤ a := by
  simpa only [neg_le_neg_iff] using finite_lower_tail_conservative μ (fun x ↦ -T x) a

/-- Conservative coverage for inversion of the two inclusive discrete tails. -/
theorem discrete_pivot_coverage [Finite X] [MeasurableSingletonClass X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (T : X → ℝ) (a b : ℝ≥0∞) (θ : Θ) :
    1 - (a + b) ≤ coverage P
      (fun x ↦ {η | a ≤ P η {y | T y ≤ T x} ∧ b ≤ P η {y | T x ≤ T y}}) θ θ := by
  let C := {x | a ≤ P θ {y | T y ≤ T x} ∧ b ≤ P θ {y | T x ≤ T y}}
  have hc : MeasurableSet C := C.toFinite.measurableSet
  change 1 - (a + b) ≤ P θ C
  rw [← tsub_le_iff_tsub_le, ← prob_compl_eq_one_sub hc]
  calc
    P θ Cᶜ ≤ P θ ({x | P θ {y | T y ≤ T x} ≤ a} ∪
        {x | P θ {y | T x ≤ T y} ≤ b}) := by
      apply measure_mono
      intro x hx
      change x ∉ C at hx
      by_cases hl : P θ {y | T y ≤ T x} ≤ a
      · exact Or.inl hl
      · apply Or.inr
        exact le_of_not_ge fun hr ↦ hx ⟨le_of_lt (lt_of_not_ge hl), hr⟩
    _ ≤ a + b := (measure_union_le _ _).trans
      (add_le_add (finite_lower_tail_conservative _ _ _) (finite_upper_tail_conservative _ _ _))

/-- Discrete CDF inversion gives interval coverage when observations outside
the proposed endpoints fail the corresponding tail check. This permits
clamping endpoints to the parameter range when a tail equation has no root. -/
theorem discrete_cdf_interval_coverage [Finite X] [MeasurableSingletonClass X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (T l u : X → ℝ) (parameter : Θ → ℝ) (a b : ℝ≥0∞)
    (hu : ∀ θ x, u x < parameter θ → P θ {y | T y ≤ T x} < a)
    (hl : ∀ θ x, parameter θ < l x → P θ {y | T x ≤ T y} < b) (θ : Θ) :
    1 - (a + b) ≤ coverage P (fun x ↦ {η | parameter η ∈ Icc (l x) (u x)}) θ θ := by
  refine (discrete_pivot_coverage P T a b θ).trans ?_
  apply measure_mono
  intro x hx
  exact ⟨le_of_not_gt fun h ↦ (not_lt_of_ge hx.2) (hl θ x h),
    le_of_not_gt fun h ↦ (not_lt_of_ge hx.1) (hu θ x h)⟩

/-- The length version of Pratt's identity, including exclusion of the true
parameter from the Lebesgue integral. -/
theorem pratt_interval_length (μ : Measure X) [SFinite μ] {l u : X → ℝ}
    (hl : Measurable l) (hu : Measurable u) (θ₀ : ℝ) :
    (∫⁻ x, ENNReal.ofReal (u x - l x) ∂μ) =
      ∫⁻ θ in ({θ₀} : Set ℝ)ᶜ, μ {x | θ ∈ Icc (l x) (u x)} := by
  let G : Set (X × ℝ) := {z | z.2 ∈ Icc (l z.1) (u z.1)}
  have hg : MeasurableSet G :=
    (measurableSet_le (hl.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hu.comp measurable_fst))
  have hn : (volume : Measure ℝ).restrict ({θ₀} : Set ℝ)ᶜ = volume :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]
      simp)
  rw [hn]
  simp_rw [← Real.volume_Icc]
  exact pratt_expected_size μ volume G hg

/-- A posterior density superlevel set minimizes reference volume among
sets of at least the same posterior mass, for a positive finite threshold. -/
theorem hpd_minimum_volume (ν : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f)
    [IsFiniteMeasure (ν.withDensity f)] {k : ℝ≥0∞} (hk : k ≠ 0) (hk' : k ≠ ⊤)
    {S : Set X} (hS : MeasurableSet S)
    (hm : ν.withDensity f {x | k ≤ f x} ≤ ν.withDensity f S) :
    ν {x | k ≤ f x} ≤ ν S := by
  let H := {x | k ≤ f x}
  let π := ν.withDensity f
  have hH : MeasurableSet H := measurableSet_le measurable_const hf
  have hcomp : π (H \ S) ≤ π (S \ H) := by
    apply (ENNReal.add_le_add_iff_left (measure_ne_top π (H ∩ S))).mp
    rw [measure_inter_add_sdiff H hS, inter_comm H S, measure_inter_add_sdiff S hH]
    exact hm
  have hlo : k * ν (H \ S) ≤ π (H \ S) := by
    rw [show π = ν.withDensity f from rfl, withDensity_apply _ (hH.diff hS), ← setLIntegral_const]
    exact setLIntegral_mono' (hH.diff hS) fun _ hx ↦ hx.1
  have hhi : π (S \ H) ≤ k * ν (S \ H) := by
    rw [show π = ν.withDensity f from rfl, withDensity_apply _ (hS.diff hH), ← setLIntegral_const]
    exact setLIntegral_mono' (hS.diff hH) fun _ hx ↦ (lt_of_not_ge hx.2).le
  have hv : ν (H \ S) ≤ ν (S \ H) := by
    by_contra! h
    exact (not_lt_of_ge (hlo.trans (hcomp.trans hhi))) (by simpa only [mul_comm] using ENNReal.mul_lt_mul_left hk hk' h)
  calc
    ν H = ν (H ∩ S) + ν (H \ S) := (measure_inter_add_sdiff H hS).symm
    _ ≤ ν (S ∩ H) + ν (S \ H) := by rw [inter_comm S H]; exact add_le_add_right hv _
    _ = ν S := measure_inter_add_sdiff S hH

end CasellaBerger.Chapter09
