import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.BoxIntegral.Basic
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.BoxIntegral.Partition.SubboxInduction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Tactic

/-! # Spivak, Calculus, Chapter 13: Integrals

Darboux sums, tagged Riemann sums, and selected exercises. The auxiliary
oriented interval integral results state their own integrability assumptions.
-/

open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter13

/-! ## Riemann integration using tagged box partitions

On `Fin 1 → ℝ`, Mathlib's box partitions are interval partitions.
Lebesgue volume supplies the ordinary length weights.
-/

section Riemann

variable {I J : BoxIntegral.Box (Fin 1)} {f g : (Fin 1 → ℝ) → ℝ}

local notation "R" => BoxIntegral.IntegrationParams.Riemann
local notation "V" => BoxIntegral.BoxAdditiveMap.volume

/-- The restriction direction of Theorem 4 for Riemann integrability. -/
theorem riemann_integrable_subinterval
    (hf : BoxIntegral.Integrable I R f V) (h : J ≤ I) :
    BoxIntegral.Integrable J R f V := hf.to_subbox h

/-- The additive identity in Theorem 4, for any finite partition. -/
theorem riemann_integral_partition (hf : BoxIntegral.Integrable I R f V)
    (p : BoxIntegral.Prepartition I) (hp : p.IsPartition) :
    (∑ J ∈ p.boxes, BoxIntegral.integral J R f V) = BoxIntegral.integral I R f V := by
  have h := hf.sum_integral_congr (π₁ := p) (π₂ := ⊤)
    (hp.iUnion_eq.trans BoxIntegral.Prepartition.iUnion_top.symm)
  simpa only [BoxIntegral.Prepartition.top_boxes, Finset.sum_singleton] using h

/-- Splitting the interval at one coordinate gives the two integrals in
Theorem 4. Empty pieces contribute zero. -/
theorem riemann_integral_split_coordinate (hf : BoxIntegral.Integrable I R f V) (c : ℝ) :
    BoxIntegral.integral I R f V =
      (I.splitLower 0 c).elim' 0 (fun J => BoxIntegral.integral J R f V) +
      (I.splitUpper 0 c).elim' 0 (fun J => BoxIntegral.integral J R f V) := by
  rw [← BoxIntegral.Prepartition.sum_split_boxes]
  exact (riemann_integral_partition hf _ (BoxIntegral.Prepartition.isPartitionSplit I 0 c)).symm

/-- Theorem 5 for the Riemann integral. -/
theorem riemann_integral_add (hf : BoxIntegral.Integrable I R f V)
    (hg : BoxIntegral.Integrable I R g V) :
    BoxIntegral.Integrable I R (f + g) V ∧
    BoxIntegral.integral I R (f + g) V =
      BoxIntegral.integral I R f V + BoxIntegral.integral I R g V :=
  ⟨hf.add hg, BoxIntegral.integral_add hf hg⟩

/-- Theorem 6 for the Riemann integral. -/
theorem riemann_integral_smul (hf : BoxIntegral.Integrable I R f V) (c : ℝ) :
    BoxIntegral.Integrable I R (c • f) V ∧
    BoxIntegral.integral I R (c • f) V = c * BoxIntegral.integral I R f V :=
  ⟨hf.smul c, BoxIntegral.integral_smul c⟩

/-- Theorem 7 for the Riemann integral, with the width of the interval
as the volume of the one-dimensional box. -/
theorem riemann_integral_bounds (hf : BoxIntegral.Integrable I R f V) {m M : ℝ}
    (hl : ∀ x ∈ BoxIntegral.Box.Icc I, m ≤ f x)
    (hu : ∀ x ∈ BoxIntegral.Box.Icc I, f x ≤ M) :
    m * (I.upper 0 - I.lower 0) ≤ BoxIntegral.integral I R f V ∧
    BoxIntegral.integral I R f V ≤ M * (I.upper 0 - I.lower 0) := by
  have h₁ := BoxIntegral.integral_nonneg (I := I) (l := R)
    (g := f - fun _ => m) (fun x hx => sub_nonneg.mpr (hl x hx)) volume
  have h₂ := BoxIntegral.integral_nonneg (I := I) (l := R)
    (g := (fun _ => M) - f) (fun x hx => sub_nonneg.mpr (hu x hx)) volume
  change 0 ≤ BoxIntegral.integral I R (f - fun _ => m) V at h₁
  change 0 ≤ BoxIntegral.integral I R ((fun _ => M) - f) V at h₂
  rw [BoxIntegral.integral_sub hf (BoxIntegral.integrable_const m)] at h₁
  rw [BoxIntegral.integral_sub (BoxIntegral.integrable_const M) hf] at h₂
  simp only [BoxIntegral.integral_const, BoxIntegral.BoxAdditiveMap.volume_apply,
    Fin.prod_univ_one, smul_eq_mul] at h₁ h₂
  rw [mul_comm m, mul_comm M]
  exact ⟨sub_nonneg.mp h₁, sub_nonneg.mp h₂⟩

end Riemann

/-! ## Oriented interval integrals

These companion statements use Mathlib's Lebesgue interval integral.
Their hypotheses explicitly state interval integrability in that API.
-/

theorem continuous_interval_integrable {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable_of_Icc hab

theorem interval_integrable_split {f : ℝ → ℝ} {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    IntervalIntegrable f volume a b ↔
      IntervalIntegrable f volume a c ∧ IntervalIntegrable f volume c b :=
  IntervalIntegrable.trans_iff (by rw [uIcc_of_le (hac.trans hcb)]; exact ⟨hac,hcb⟩)

theorem interval_integral_split {f : ℝ → ℝ} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a c) (hg : IntervalIntegrable f volume c b) :
    (∫ x in a..b, f x) = (∫ x in a..c, f x) + ∫ x in c..b, f x :=
  (intervalIntegral.integral_add_adjacent_intervals hf hg).symm

theorem interval_integral_add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x => f x + g x) volume a b ∧
      (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x :=
  ⟨hf.add hg, intervalIntegral.integral_add hf hg⟩

theorem interval_integral_mul_const {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (c : ℝ) :
    IntervalIntegrable (fun x => c * f x) volume a b ∧
      (∫ x in a..b, c * f x) = c * ∫ x in a..b, f x :=
  ⟨hf.const_mul c, intervalIntegral.integral_const_mul c f⟩

/-- Theorem 7 in the oriented interval integral API. -/
theorem interval_integral_bounds {f : ℝ → ℝ} {a b m M : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hl : ∀ x ∈ Icc a b, m ≤ f x) (hu : ∀ x ∈ Icc a b, f x ≤ M) :
    m * (b-a) ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ M * (b-a) := by
  have h₁ := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := m)) hf hl
  have h₂ := intervalIntegral.integral_mono_on hab hf (intervalIntegrable_const (c := M)) hu
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using And.intro h₁ h₂

/-- Theorem 8 in the oriented interval integral API. -/
theorem continuous_indefinite_integral {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ t in a..x, f t) (Icc a b) := by
  simpa only [uIcc_of_le hab] using
    intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc

end Spivak.Calculus.Chapter13

open Set MeasureTheory BoxIntegral
open scoped BigOperators Pointwise

namespace Spivak.Calculus.Chapter13.Darboux

abbrev IntervalBox := Box (Fin 1)

abbrev Partition (I : IntervalBox) := {π : Prepartition I // π.IsPartition}

/-- A positive-length real interval represented by a one-dimensional box. -/
def intervalBox (a b : ℝ) (hab : a < b) : IntervalBox :=
  ⟨fun _ => a, fun _ => b, fun _ => hab⟩

/-- Closed subinterval used when taking pointwise extrema. -/
def cell (J : IntervalBox) : Set ℝ := Icc (J.lower 0) (J.upper 0)

def length (J : IntervalBox) : ℝ := J.upper 0 - J.lower 0

def Bounded (f : ℝ → ℝ) (I : IntervalBox) : Prop :=
  ∃ m M, ∀ x ∈ cell I, m ≤ f x ∧ f x ≤ M

noncomputable def lowerHeight (f : ℝ → ℝ) (J : IntervalBox) : ℝ :=
  sInf (f '' cell J)

noncomputable def upperHeight (f : ℝ → ℝ) (J : IntervalBox) : ℝ :=
  sSup (f '' cell J)

noncomputable def lowerSum {I : IntervalBox} (f : ℝ → ℝ) (π : Partition I) : ℝ :=
  ∑ J ∈ π.val.boxes, lowerHeight f J * length J

noncomputable def upperSum {I : IntervalBox} (f : ℝ → ℝ) (π : Partition I) : ℝ :=
  ∑ J ∈ π.val.boxes, upperHeight f J * length J

noncomputable def lowerIntegral (f : ℝ → ℝ) (I : IntervalBox) : ℝ :=
  sSup (range (lowerSum (I := I) f))

noncomputable def upperIntegral (f : ℝ → ℝ) (I : IntervalBox) : ℝ :=
  sInf (range (upperSum (I := I) f))

/-- Spivak's integrability condition, with boundedness explicit. -/
def Integrable (f : ℝ → ℝ) (I : IntervalBox) : Prop :=
  Bounded f I ∧ lowerIntegral f I = upperIntegral f I

private theorem cell_mono {J K : IntervalBox} (h : J ≤ K) : cell J ⊆ cell K := by
  have hb := Box.le_iff_bounds.mp h
  exact Icc_subset_Icc (hb.1 0) (hb.2 0)

private theorem cell_nonempty (J : IntervalBox) : (cell J).Nonempty :=
  ⟨J.upper 0, J.lower_le_upper 0, le_rfl⟩

private theorem length_nonneg (J : IntervalBox) : 0 ≤ length J :=
  sub_nonneg.mpr (J.lower_le_upper 0)

private theorem heightBounds {I J : IntervalBox} {f : ℝ → ℝ} (hf : Bounded f I)
    (hJ : J ≤ I) : BddBelow (f '' cell J) ∧ BddAbove (f '' cell J) := by
  obtain ⟨m,M,h⟩ := hf
  exact ⟨⟨m, by rintro _ ⟨x,hx,rfl⟩; exact (h x (cell_mono hJ hx)).1⟩,
    ⟨M, by rintro _ ⟨x,hx,rfl⟩; exact (h x (cell_mono hJ hx)).2⟩⟩

private theorem length_additive {J : IntervalBox} {π : Prepartition J} (h : π.IsPartition) :
    ∑ K ∈ π.boxes, length K = length J := by
  let μ : Measure (Fin 1 → ℝ) := volume
  have he := μ.toBoxAdditive.sum_partition_boxes (I := J) le_top h
  simpa only [μ, Box.volume_apply, Fin.prod_univ_one, length] using he

private theorem lowerHeight_mono_of_le {f : ℝ → ℝ} {I J K : IntervalBox}
    (hf : Bounded f I) (hKI : K ≤ I) (hJK : J ≤ K) :
    lowerHeight f K ≤ lowerHeight f J :=
  csInf_le_csInf (heightBounds hf hKI).1 ((cell_nonempty J).image f)
    (image_mono (cell_mono hJK))

private theorem upperHeight_mono_of_le {f : ℝ → ℝ} {I J K : IntervalBox}
    (hf : Bounded f I) (hKI : K ≤ I) (hJK : J ≤ K) :
    upperHeight f J ≤ upperHeight f K :=
  csSup_le_csSup (heightBounds hf hKI).2 ((cell_nonempty J).image f)
    (image_mono (cell_mono hJK))

theorem lowerSum_le_upperSum {f : ℝ → ℝ} {I : IntervalBox}
    (hf : Bounded f I) (π : Partition I) : lowerSum f π ≤ upperSum f π := by
  apply Finset.sum_le_sum
  intro J hJ
  have h := heightBounds hf (π.val.le_of_mem hJ)
  obtain ⟨x,hx⟩ := cell_nonempty J
  have hx' := mem_image_of_mem f hx
  exact mul_le_mul_of_nonneg_right ((csInf_le h.1 hx').trans (le_csSup h.2 hx'))
    (length_nonneg J)

noncomputable def common {I : IntervalBox} (π σ : Partition I) : Partition I :=
  ⟨π.val ⊓ σ.val, π.property.inf σ.property⟩

theorem lowerSum_common {f : ℝ → ℝ} {I : IntervalBox}
    (hf : Bounded f I) (π σ : Partition I) : lowerSum f π ≤ lowerSum f (common π σ) := by
  unfold lowerSum
  change _ ≤ ∑ K ∈ (π.val ⊓ σ.val).boxes, lowerHeight f K * length K
  rw [Prepartition.inf_def, Prepartition.biUnion_boxes, π.val.sum_biUnion_boxes]
  apply Finset.sum_le_sum
  intro J hJ
  have hJI := π.val.le_of_mem hJ
  rw [← length_additive (σ.property.restrict hJI), Finset.mul_sum]
  exact Finset.sum_le_sum fun K hK =>
    mul_le_mul_of_nonneg_right (lowerHeight_mono_of_le hf hJI ((σ.val.restrict J).le_of_mem hK))
      (length_nonneg K)

theorem upperSum_common {f : ℝ → ℝ} {I : IntervalBox}
    (hf : Bounded f I) (π σ : Partition I) : upperSum f (common π σ) ≤ upperSum f π := by
  unfold upperSum
  change (∑ K ∈ (π.val ⊓ σ.val).boxes, upperHeight f K * length K) ≤ _
  rw [Prepartition.inf_def, Prepartition.biUnion_boxes, π.val.sum_biUnion_boxes]
  apply Finset.sum_le_sum
  intro J hJ
  have hJI := π.val.le_of_mem hJ
  rw [← length_additive (σ.property.restrict hJI), Finset.mul_sum]
  exact Finset.sum_le_sum fun K hK =>
    mul_le_mul_of_nonneg_right (upperHeight_mono_of_le hf hJI ((σ.val.restrict J).le_of_mem hK))
      (length_nonneg K)

private theorem common_comm {I : IntervalBox} (π σ : Partition I) :
    common π σ = common σ π := Subtype.ext (inf_comm _ _)

/-- Theorem 1. Any lower sum is bounded by any upper sum. -/
theorem theorem1_crossing {f : ℝ → ℝ} {I : IntervalBox}
    (hf : Bounded f I) (π σ : Partition I) : lowerSum f π ≤ upperSum f σ := by
  calc
    _ ≤ lowerSum f (common π σ) := lowerSum_common hf π σ
    _ ≤ upperSum f (common π σ) := lowerSum_le_upperSum hf _
    _ = upperSum f (common σ π) := congrArg (upperSum f) (common_comm π σ)
    _ ≤ _ := upperSum_common hf σ π

private def trivialPartition (I : IntervalBox) : Partition I :=
  ⟨⊤, Prepartition.isPartitionTop I⟩

private theorem lowerSet_bdd {f : ℝ → ℝ} {I : IntervalBox} (hf : Bounded f I) :
    BddAbove (range (lowerSum (I := I) f)) :=
  ⟨upperSum f (trivialPartition I), by rintro _ ⟨π,rfl⟩; exact theorem1_crossing hf π _⟩

private theorem upperSet_bdd {f : ℝ → ℝ} {I : IntervalBox} (hf : Bounded f I) :
    BddBelow (range (upperSum (I := I) f)) :=
  ⟨lowerSum f (trivialPartition I), by rintro _ ⟨π,rfl⟩; exact theorem1_crossing hf _ π⟩

private theorem lowerSet_ne (f : ℝ → ℝ) (I : IntervalBox) :
    (range (lowerSum (I := I) f)).Nonempty :=
  ⟨_, mem_range_self (trivialPartition I)⟩

private theorem upperSet_ne (f : ℝ → ℝ) (I : IntervalBox) :
    (range (upperSum (I := I) f)).Nonempty :=
  ⟨_, mem_range_self (trivialPartition I)⟩

theorem lowerIntegral_le_upperIntegral {f : ℝ → ℝ} {I : IntervalBox} (hf : Bounded f I) :
    lowerIntegral f I ≤ upperIntegral f I := by
  apply le_csInf (upperSet_ne f I)
  rintro _ ⟨π,rfl⟩
  apply csSup_le (lowerSet_ne f I)
  rintro _ ⟨σ,rfl⟩
  exact theorem1_crossing hf σ π

/-- Theorem 2. The upper and lower integrals agree exactly when the difference
between upper and lower sums on a common partition is arbitrarily small. -/
theorem theorem2_epsilon {f : ℝ → ℝ} {I : IntervalBox} (hf : Bounded f I) :
    Integrable f I ↔ ∀ ε > 0, ∃ π : Partition I, upperSum f π - lowerSum f π < ε := by
  constructor
  · rintro ⟨_,h⟩ ε hε
    have hl : lowerIntegral f I - ε / 2 < lowerIntegral f I := by linarith
    have hu : upperIntegral f I < upperIntegral f I + ε / 2 := by linarith
    obtain ⟨_, ⟨π,rfl⟩, hp⟩ := exists_lt_of_lt_csSup (lowerSet_ne f I) hl
    obtain ⟨_, ⟨σ,rfl⟩, hs⟩ := exists_lt_of_csInf_lt (upperSet_ne f I) hu
    refine ⟨common π σ, ?_⟩
    have h₁ := lowerSum_common hf π σ
    have h₂ := upperSum_common hf σ π
    rw [common_comm σ π] at h₂
    linarith
  · intro h
    refine ⟨hf, le_antisymm (lowerIntegral_le_upperIntegral hf) ?_⟩
    by_contra! hlt
    obtain ⟨π,hπ⟩ := h (upperIntegral f I - lowerIntegral f I) (sub_pos.mpr hlt)
    have h₁ : lowerSum f π ≤ lowerIntegral f I :=
      le_csSup (lowerSet_bdd hf) (mem_range_self π)
    have h₂ : upperIntegral f I ≤ upperSum f π :=
      csInf_le (upperSet_bdd hf) (mem_range_self π)
    linarith

/-- A continuous function on a closed bounded interval is Darboux integrable. -/
theorem theorem3_continuous {f : ℝ → ℝ} {I : IntervalBox}
    (hc : ContinuousOn f (cell I)) : Integrable f I := by
  have hcompact : IsCompact (cell I) := isCompact_Icc
  have hfc := hcompact.image_of_continuousOn hc
  obtain ⟨m,hm⟩ := hfc.bddBelow
  obtain ⟨M,hM⟩ := hfc.bddAbove
  have hf : Bounded f I := ⟨m,M,fun x hx => ⟨hm (mem_image_of_mem _ hx),hM (mem_image_of_mem _ hx)⟩⟩
  apply (theorem2_epsilon hf).mpr
  intro ε hε
  let q := ε / (length I + 1)
  have hq : 0 < q := div_pos hε (by linarith [length_nonneg I])
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hc) q hq
  let r : (Fin 1 → ℝ) → Ioi (0:ℝ) := fun _ => ⟨δ/3, div_pos hδ (by norm_num)⟩
  obtain ⟨π,hπ,_,hsub,_,_⟩ := I.exists_taggedPartition_isHenstock_isSubordinate_homothetic r
  refine ⟨⟨π.toPrepartition,hπ⟩, ?_⟩
  have height (J : IntervalBox) (hJ : J ∈ π) : upperHeight f J - lowerHeight f J ≤ q := by
    have hJI := π.toPrepartition.le_of_mem hJ
    have hrange := (cell_nonempty J).image f
    have hdiff : ∀ x ∈ cell J, ∀ y ∈ cell J, f x ≤ f y + q := by
      intro x hx y hy
      let X : Fin 1 → ℝ := fun _ => x
      let Y : Fin 1 → ℝ := fun _ => y
      have hX : X ∈ Box.Icc J := by
        change J.lower ≤ X ∧ X ≤ J.upper
        exact ⟨fun i => by fin_cases i; exact hx.1, fun i => by fin_cases i; exact hx.2⟩
      have hY : Y ∈ Box.Icc J := by
        change J.lower ≤ Y ∧ Y ≤ J.upper
        exact ⟨fun i => by fin_cases i; exact hy.1, fun i => by fin_cases i; exact hy.2⟩
      have hfineX : dist X (π.tag J) ≤ δ/3 := hsub J hJ hX
      have hfineY : dist Y (π.tag J) ≤ δ/3 := hsub J hJ hY
      have hxy := dist_triangle_right X Y (π.tag J)
      have hproj := dist_le_pi_dist X Y (0 : Fin 1)
      have hd : dist x y < δ := by change dist x y ≤ dist X Y at hproj; linarith
      have h := hu x (cell_mono hJI hx) y (cell_mono hJI hy) hd
      rw [Real.dist_eq] at h
      linarith [le_abs_self (f x - f y)]
    apply sub_le_iff_le_add.mpr
    apply le_of_sub_nonpos
    rw [sub_add_eq_sub_sub]
    apply sub_nonpos.mpr
    apply le_csInf hrange
    rintro z ⟨y,hy,rfl⟩
    apply sub_le_iff_le_add.mpr
    apply csSup_le hrange
    rintro z ⟨x,hx,rfl⟩
    exact hdiff x hx y hy
  have hlen := length_additive (J := I) hπ
  calc
    upperSum f (⟨π.toPrepartition,hπ⟩ : Partition I) - lowerSum f ⟨π.toPrepartition,hπ⟩ =
        ∑ J ∈ π.boxes, (upperHeight f J - lowerHeight f J) * length J := by
      simp only [upperSum, lowerSum, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ J ∈ π.boxes, q * length J :=
      Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right (height J hJ) (length_nonneg J)
    _ = q * length I := by rw [← Finset.mul_sum, hlen]
    _ < ε := by
      have heq : q * (length I + 1) = ε := div_mul_cancel₀ _ (by linarith [length_nonneg I])
      linarith

/-- Theorem 7. Constant pointwise bounds yield corresponding integral bounds. -/
theorem theorem7_bounds {f : ℝ → ℝ} {I : IntervalBox} {m M : ℝ}
    (hf : Integrable f I) (hb : ∀ x ∈ cell I, m ≤ f x ∧ f x ≤ M) :
    m * length I ≤ lowerIntegral f I ∧ lowerIntegral f I ≤ M * length I := by
  let π := trivialPartition I
  have hlen := length_additive π.property
  have hl : m * length I ≤ lowerSum f π := by
    rw [← hlen, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro J hJ
    refine mul_le_mul_of_nonneg_right (le_csInf ((cell_nonempty J).image f) ?_) (length_nonneg J)
    rintro _ ⟨x,hx,rfl⟩
    exact (hb x (cell_mono (π.val.le_of_mem hJ) hx)).1
  have hu : upperSum f π ≤ M * length I := by
    rw [← hlen, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro J hJ
    refine mul_le_mul_of_nonneg_right (csSup_le ((cell_nonempty J).image f) ?_) (length_nonneg J)
    rintro _ ⟨x,hx,rfl⟩
    exact (hb x (cell_mono (π.val.le_of_mem hJ) hx)).2
  refine ⟨hl.trans (le_csSup (lowerSet_bdd hf.1) (mem_range_self π)), ?_⟩
  rw [hf.2]
  exact (csInf_le (upperSet_bdd hf.1) (mem_range_self π)).trans hu

private theorem lowerHeight_add {f g : ℝ → ℝ} {I J : IntervalBox}
    (hf : Bounded f I) (hg : Bounded g I) (hJI : J ≤ I) :
    lowerHeight f J + lowerHeight g J ≤ lowerHeight (f + g) J := by
  apply le_csInf ((cell_nonempty J).image (f + g))
  rintro _ ⟨x,hx,rfl⟩
  exact add_le_add (csInf_le (heightBounds hf hJI).1 (mem_image_of_mem _ hx))
    (csInf_le (heightBounds hg hJI).1 (mem_image_of_mem _ hx))

private theorem upperHeight_add {f g : ℝ → ℝ} {I J : IntervalBox}
    (hf : Bounded f I) (hg : Bounded g I) (hJI : J ≤ I) :
    upperHeight (f + g) J ≤ upperHeight f J + upperHeight g J := by
  apply csSup_le ((cell_nonempty J).image (f + g))
  rintro _ ⟨x,hx,rfl⟩
  exact add_le_add (le_csSup (heightBounds hf hJI).2 (mem_image_of_mem _ hx))
    (le_csSup (heightBounds hg hJI).2 (mem_image_of_mem _ hx))

theorem lowerSum_add {f g : ℝ → ℝ} {I : IntervalBox} (π : Partition I)
    (hf : Bounded f I) (hg : Bounded g I) :
    lowerSum f π + lowerSum g π ≤ lowerSum (f + g) π := by
  simp only [lowerSum, ← Finset.sum_add_distrib, ← add_mul]
  exact Finset.sum_le_sum fun J hJ =>
    mul_le_mul_of_nonneg_right (lowerHeight_add hf hg (π.val.le_of_mem hJ)) (length_nonneg J)

theorem upperSum_add {f g : ℝ → ℝ} {I : IntervalBox} (π : Partition I)
    (hf : Bounded f I) (hg : Bounded g I) :
    upperSum (f + g) π ≤ upperSum f π + upperSum g π := by
  simp only [upperSum, ← Finset.sum_add_distrib, ← add_mul]
  exact Finset.sum_le_sum fun J hJ =>
    mul_le_mul_of_nonneg_right (upperHeight_add hf hg (π.val.le_of_mem hJ)) (length_nonneg J)

theorem integral_between_sums {f : ℝ → ℝ} {I : IntervalBox} (hf : Integrable f I)
    (π : Partition I) : lowerSum f π ≤ lowerIntegral f I ∧ lowerIntegral f I ≤ upperSum f π := by
  constructor
  · exact le_csSup (lowerSet_bdd hf.1) (mem_range_self π)
  · rw [hf.2]
    exact csInf_le (upperSet_bdd hf.1) (mem_range_self π)

/-- Theorem 5. Darboux integrability and integration are additive in the integrand. -/
theorem theorem5_add {f g : ℝ → ℝ} {I : IntervalBox} (hf : Integrable f I) (hg : Integrable g I) :
    Integrable (f + g) I ∧ lowerIntegral (f+g) I = lowerIntegral f I + lowerIntegral g I := by
  have hb : Bounded (f + g) I := by
    obtain ⟨mf,Mf,hfb⟩ := hf.1
    obtain ⟨mg,Mg,hgb⟩ := hg.1
    exact ⟨mf+mg,Mf+Mg,fun x hx => ⟨add_le_add (hfb x hx).1 (hgb x hx).1,
      add_le_add (hfb x hx).2 (hgb x hx).2⟩⟩
  have hπ : ∀ ε > 0, ∃ π : Partition I,
      upperSum f π - lowerSum f π + (upperSum g π - lowerSum g π) < ε := by
    intro ε hε
    obtain ⟨π,hπ⟩ := (theorem2_epsilon hf.1).mp hf (ε/2) (by linarith)
    obtain ⟨σ,hσ⟩ := (theorem2_epsilon hg.1).mp hg (ε/2) (by linarith)
    refine ⟨common π σ, ?_⟩
    have h₁ := lowerSum_common hf.1 π σ
    have h₂ := upperSum_common hf.1 π σ
    have h₃ := lowerSum_common hg.1 σ π
    have h₄ := upperSum_common hg.1 σ π
    rw [common_comm σ π] at h₃ h₄
    linarith
  have hsum : Integrable (f+g) I := (theorem2_epsilon hb).mpr fun ε hε => by
    obtain ⟨π,hπ⟩ := hπ ε hε
    exact ⟨π,by linarith [lowerSum_add π hf.1 hg.1, upperSum_add π hf.1 hg.1]⟩
  refine ⟨hsum, ?_⟩
  have close : ∀ ε > 0, |lowerIntegral (f+g) I - (lowerIntegral f I + lowerIntegral g I)| < ε := by
    intro ε hε
    obtain ⟨π,hπ⟩ := hπ ε hε
    have hs := integral_between_sums hsum π
    have hl := lowerSum_add π hf.1 hg.1
    have hu := upperSum_add π hf.1 hg.1
    have hfv := integral_between_sums hf π
    have hgv := integral_between_sums hg π
    exact abs_lt.mpr ⟨by linarith [hs.1,hfv.2,hgv.2],by linarith [hs.2,hfv.1,hgv.1]⟩
  by_contra he
  have ha : 0 < |lowerIntegral (f+g) I - (lowerIntegral f I + lowerIntegral g I)| :=
    abs_pos.mpr (sub_ne_zero.mpr he)
  exact (lt_irrefl _) (close _ ha)

private theorem smul_image (c : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    (fun x => c * f x) '' s = c • (f '' s) := by
  rw [← Set.image_smul, Set.image_image]
  rfl

private theorem partition_range_mul {I : IntervalBox} (c : ℝ) (s : Partition I → ℝ) :
    range (fun π => c * s π) = c • range s := by
  rw [← Set.image_smul, ← Set.range_comp]
  rfl

/-- Theorem 6. Multiplication by a scalar preserves Darboux integrability.
Negative scalars exchange upper and lower sums. -/
theorem theorem6_scalar {f : ℝ → ℝ} {I : IntervalBox} (hf : Integrable f I) (c : ℝ) :
    Integrable (fun x => c * f x) I ∧
      lowerIntegral (fun x => c * f x) I = c * lowerIntegral f I := by
  rcases le_total 0 c with hc | hc
  · have hb : Bounded (fun x => c * f x) I := by
      obtain ⟨m,M,hm⟩ := hf.1
      exact ⟨c*m,c*M,fun x hx => ⟨mul_le_mul_of_nonneg_left (hm x hx).1 hc,
        mul_le_mul_of_nonneg_left (hm x hx).2 hc⟩⟩
    have hlf (π : Partition I) : lowerSum (fun x => c * f x) π = c * lowerSum f π := by
      simp only [lowerSum, lowerHeight, smul_image, Real.sInf_smul_of_nonneg hc,
        smul_eq_mul, mul_assoc, Finset.mul_sum]
    have huf (π : Partition I) : upperSum (fun x => c * f x) π = c * upperSum f π := by
      simp only [upperSum, upperHeight, smul_image, Real.sSup_smul_of_nonneg hc,
        smul_eq_mul, mul_assoc, Finset.mul_sum]
    have hl : lowerIntegral (fun x => c * f x) I = c * lowerIntegral f I := by
      unfold lowerIntegral
      simp only [show lowerSum (I := I) (fun x => c * f x) = _ from funext hlf,
        partition_range_mul, Real.sSup_smul_of_nonneg hc, smul_eq_mul]
    have hu : upperIntegral (fun x => c * f x) I = c * upperIntegral f I := by
      unfold upperIntegral
      simp only [show upperSum (I := I) (fun x => c * f x) = _ from funext huf,
        partition_range_mul, Real.sInf_smul_of_nonneg hc, smul_eq_mul]
    exact ⟨⟨hb, by rw [hl, hu, hf.2]⟩, hl⟩
  · have hb : Bounded (fun x => c * f x) I := by
      obtain ⟨m,M,hm⟩ := hf.1
      exact ⟨c*M,c*m,fun x hx => ⟨mul_le_mul_of_nonpos_left (hm x hx).2 hc,
        mul_le_mul_of_nonpos_left (hm x hx).1 hc⟩⟩
    have hlf (π : Partition I) : lowerSum (fun x => c * f x) π = c * upperSum f π := by
      simp only [lowerSum, upperSum, lowerHeight, upperHeight, smul_image,
        Real.sInf_smul_of_nonpos hc, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have huf (π : Partition I) : upperSum (fun x => c * f x) π = c * lowerSum f π := by
      simp only [lowerSum, upperSum, lowerHeight, upperHeight, smul_image,
        Real.sSup_smul_of_nonpos hc, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have hl : lowerIntegral (fun x => c * f x) I = c * upperIntegral f I := by
      unfold lowerIntegral upperIntegral
      simp only [show lowerSum (I := I) (fun x => c * f x) = _ from funext hlf,
        partition_range_mul, Real.sSup_smul_of_nonpos hc, smul_eq_mul]
    have hu : upperIntegral (fun x => c * f x) I = c * lowerIntegral f I := by
      unfold lowerIntegral upperIntegral
      simp only [show upperSum (I := I) (fun x => c * f x) = _ from funext huf,
        partition_range_mul, Real.sInf_smul_of_nonpos hc, smul_eq_mul]
    exact ⟨⟨hb, by rw [hl, hu, hf.2]⟩, by rw [hl, hf.2]⟩

end Spivak.Calculus.Chapter13.Darboux

open Set MeasureTheory
open scoped BigOperators

namespace Spivak.Calculus.Chapter13

section RiemannSums

open BoxIntegral

/-- The one-dimensional box with endpoints `a < b`. -/
def intervalBox (a b : ℝ) (hab : a < b) : Box (Fin 1) where
  lower := fun _ => a
  upper := fun _ => b
  lower_lt_upper := fun _ => hab

/-- Ordinary Riemann integrability on the closed interval, in Mathlib's
one-dimensional tagged-box formulation. -/
def RiemannIntegrableOn (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) : Prop :=
  BoxIntegral.Integrable (intervalBox a b hab) IntegrationParams.Riemann
    (fun x => f (x 0)) BoxAdditiveMap.volume

/-- The Riemann integral associated with the tagged sums. -/
noncomputable def riemannIntegral (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) : ℝ :=
  BoxIntegral.integral (intervalBox a b hab) IntegrationParams.Riemann
    (fun x => f (x 0)) BoxAdditiveMap.volume

/-- Theorem 3. A continuous function on a closed bounded interval is Riemann integrable. -/
theorem continuousOn_riemannIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) : RiemannIntegrableOn f a b hab := by
  have hc : ContinuousOn (fun x : Fin 1 → ℝ => f (x 0)) (Box.Icc (intervalBox a b hab)) :=
    hf.comp (continuous_apply 0).continuousOn
      (fun _ hx => ⟨hx.1 0, hx.2 0⟩)
  exact BoxIntegral.integrable_of_continuousOn IntegrationParams.Riemann hc volume

/-- A tagged-box sum is the ordinary sum of tag values times interval lengths. -/
theorem tagged_sum_eq {I : Box (Fin 1)} (f : ℝ → ℝ) (π : TaggedPrepartition I) :
    integralSum (fun x => f (x 0)) BoxAdditiveMap.volume π =
      ∑ J ∈ π.boxes, f (π.tag J 0) * (J.upper 0 - J.lower 0) := by
  simp [integralSum, BoxAdditiveMap.volume_apply, smul_eq_mul, mul_comm]

/-- Appendix, Theorem 1. All tagged partitions of sufficiently small mesh
give a Riemann sum within `ε` of the integral. The quantifier over tagged
partitions allows any choice of tag in its closed subinterval. -/
theorem riemann_sum_mesh_convergence {f : ℝ → ℝ} {a b : ℝ} {hab : a < b}
    (hf : RiemannIntegrableOn f a b hab) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsPartition → π.IsHenstock →
      (∀ J ∈ π, J.upper 0 - J.lower 0 < δ) →
      |(∑ J ∈ π.boxes, f (π.tag J 0) * (J.upper 0 - J.lower 0)) -
        riemannIntegral f a b hab| < ε := by
  change BoxIntegral.Integrable (intervalBox a b hab) IntegrationParams.Riemann
    (fun x => f (x 0)) BoxAdditiveMap.volume at hf
  let r := hf.convergenceR (ε / 2) 0
  have hconst : ∀ x, r x = r 0 := hf.convergenceR_cond (ε / 2) 0 (by rfl)
  have hδ : 0 < (r 0 : ℝ) := (r 0).property
  refine ⟨r 0, hδ, fun π hp ht hm => ?_⟩
  have hbase : IntegrationParams.Riemann.MemBaseSet (intervalBox a b hab) 0 r π := by
    refine ⟨?_, fun _ => ht, ?_, ?_⟩
    · intro J hJ x hx
      rw [Metric.mem_closedBall, hconst (π.tag J)]
      apply (dist_pi_le_iff hδ.le).2
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [Real.dist_eq, abs_le]
      have htag := ht J hJ
      have hxL := hx.1 0
      have hxU := hx.2 0
      have htL := htag.1 0
      have htU := htag.2 0
      have hmesh := hm J hJ
      constructor <;> linarith
    · simp [IntegrationParams.Riemann]
    · simp [IntegrationParams.Riemann]
  have h := hf.dist_integralSum_integral_le_of_memBaseSet (half_pos hε) hbase hp
  rw [Real.dist_eq, tagged_sum_eq] at h
  exact h.trans_lt (half_lt_self hε)

/-- Theorem 5 for the Riemann integral. -/
theorem riemannIntegrable_add {f g : ℝ → ℝ} {a b : ℝ} {hab : a < b}
    (hf : RiemannIntegrableOn f a b hab) (hg : RiemannIntegrableOn g a b hab) :
    RiemannIntegrableOn (fun x => f x + g x) a b hab ∧
      riemannIntegral (fun x => f x + g x) a b hab =
        riemannIntegral f a b hab + riemannIntegral g a b hab := by
  have hf' : BoxIntegral.Integrable (intervalBox a b hab) IntegrationParams.Riemann
      (fun x => f (x 0)) BoxAdditiveMap.volume := hf
  have hg' : BoxIntegral.Integrable (intervalBox a b hab) IntegrationParams.Riemann
      (fun x => g (x 0)) BoxAdditiveMap.volume := hg
  exact ⟨hf'.add hg', BoxIntegral.integral_add hf' hg'⟩

/-- Theorem 6 for the Riemann integral. -/
theorem riemannIntegrable_const_mul {f : ℝ → ℝ} {a b : ℝ} {hab : a < b}
    (hf : RiemannIntegrableOn f a b hab) (c : ℝ) :
    RiemannIntegrableOn (fun x => c * f x) a b hab ∧
      riemannIntegral (fun x => c * f x) a b hab = c * riemannIntegral f a b hab := by
  have hf' : BoxIntegral.Integrable (intervalBox a b hab) IntegrationParams.Riemann
      (fun x => f (x 0)) BoxAdditiveMap.volume := hf
  exact ⟨hf'.smul c, BoxIntegral.integral_smul c⟩

private theorem one_coordinate_preimage_Ioc (a b : ℝ) (hab : a < b) :
    (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ioc a b =
      (intervalBox a b hab : Set (Fin 1 → ℝ)) := by
  ext x
  change (a < x 0 ∧ x 0 ≤ b) ↔ _
  rw [Box.coe_eq_pi]
  simp only [Set.mem_pi, mem_univ, true_implies]
  constructor
  · intro h i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h
  · exact fun h => h 0

/-- The Riemann and Bochner interval integrals agree when both are defined. -/
theorem riemannIntegral_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} {hab : a < b}
    (hR : RiemannIntegrableOn f a b hab) (hB : IntervalIntegrable f volume a b) :
    riemannIntegral f a b hab = ∫ x in a..b, f x := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hB' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hB
  have hBbox : MeasureTheory.IntegrableOn (fun x : Fin 1 → ℝ => f (x 0))
      (intervalBox a b hab : Set (Fin 1 → ℝ)) volume := by
    rw [← one_coordinate_preimage_Ioc a b hab]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).2 hB'
  have hb := hBbox.hasBoxIntegral ⊥ rfl
  have hr : BoxIntegral.Integrable (intervalBox a b hab) IntegrationParams.Riemann
      (fun x => f (x 0)) BoxAdditiveMap.volume := hR
  unfold riemannIntegral
  rw [intervalIntegral.integral_of_le hab.le]
  calc
    _ = ∫ x in (intervalBox a b hab : Set (Fin 1 → ℝ)), f (x 0) :=
      BoxIntegral.HasIntegral.unique (hr.hasIntegral.mono bot_le) hb
    _ = ∫ x in Ioc a b, f x := by
      rw [← one_coordinate_preimage_Ioc a b hab]
      exact he.setIntegral_preimage_emb e.measurableEmbedding f _

/-- For continuous functions the Riemann integral agrees with Mathlib's interval integral. -/
theorem continuousOn_riemannIntegral_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} {hab : a < b}
    (hf : ContinuousOn f (Icc a b)) :
    riemannIntegral f a b hab = ∫ x in a..b, f x :=
  riemannIntegral_eq_intervalIntegral (continuousOn_riemannIntegrable hab hf)
    (hf.intervalIntegrable_of_Icc hab.le)

end RiemannSums

end Spivak.Calculus.Chapter13

namespace Spivak.Calculus.Chapter13

open BoxIntegral

private theorem intervalBox_le_between {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hca : c ≤ a) (hbd : b ≤ d) :
    intervalBox a b hab ≤ intervalBox c d hcd :=
  Box.le_iff_bounds.mpr ⟨fun _ => hca, fun _ => hbd⟩

/-- The Riemann integral with fixed lower endpoint, extended by zero there. -/
noncomputable def riemannPrimitive (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if h : a < x then riemannIntegral f a x h else 0

/-- Additivity at a strictly interior breakpoint of a Riemann-integrable interval. -/
theorem riemann_integral_adjacent {f : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hf : RiemannIntegrableOn f a b (hac.trans hcb)) :
    riemannIntegral f a b (hac.trans hcb) =
      riemannIntegral f a c hac + riemannIntegral f c b hcb := by
  let I := intervalBox a b (hac.trans hcb)
  have hc : c ∈ Ioo (I.lower 0) (I.upper 0) := ⟨hac, hcb⟩
  have hl : I.splitLower 0 c = ↑(intervalBox a c hac) := by
    rw [I.splitLower_def hc]
    congr 1
    apply Box.ext
    intro z
    simp [Box.mem_def, Fin.forall_fin_one, I, intervalBox]
  have hu : I.splitUpper 0 c = ↑(intervalBox c b hcb) := by
    rw [I.splitUpper_def hc]
    congr 1
    apply Box.ext
    intro z
    simp [Box.mem_def, Fin.forall_fin_one, I, intervalBox]
  have h := riemann_integral_split_coordinate hf c
  change riemannIntegral f a b (hac.trans hcb) =
    (I.splitLower 0 c).elim' 0 _ + (I.splitUpper 0 c).elim' 0 _ at h
  rw [hl, hu] at h
  exact h

/-- Theorem 8 in the tagged Riemann formulation. The bound on the integrand
gives a Lipschitz bound on the integral with variable upper endpoint. -/
theorem riemann_primitive_lipschitz {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : RiemannIntegrableOn f a b hab) (M : NNReal)
    (hM : ∀ x ∈ Icc a b, |f x| ≤ (M : ℝ)) :
    LipschitzOnWith M (riemannPrimitive f a) (Icc a b) := by
  have hsub : ∀ {x y : ℝ} (hxy : x < y), a ≤ x → y ≤ b →
      RiemannIntegrableOn f x y hxy :=
    fun hxy hx hy => riemann_integrable_subinterval hf (intervalBox_le_between hxy hab hx hy)
  have hbound : ∀ {x y : ℝ} (hxy : x < y), a ≤ x → y ≤ b →
      |riemannIntegral f x y hxy| ≤ (M : ℝ) * (y-x) := by
    intro x y hxy hx hy
    have hb := riemann_integral_bounds (hsub hxy hx hy)
      (m := -(M : ℝ)) (M := (M : ℝ))
      (fun z hz => (abs_le.mp (hM (z 0) ⟨hx.trans (hz.1 0), (hz.2 0).trans hy⟩)).1)
      (fun z hz => (abs_le.mp (hM (z 0) ⟨hx.trans (hz.1 0), (hz.2 0).trans hy⟩)).2)
    exact abs_le.mpr ⟨by simpa only [neg_mul] using hb.1, hb.2⟩
  have hdist : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
      dist (riemannPrimitive f a x) (riemannPrimitive f a y) ≤ (M : ℝ) * dist x y := by
    intro x hx y hy hxy
    rw [dist_comm, Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hxy), neg_sub]
    by_cases hax : a < x
    · simp only [riemannPrimitive, dif_pos hax, dif_pos (hax.trans hxy)]
      rw [riemann_integral_adjacent hax hxy (hsub (hax.trans hxy) le_rfl hy.2)]
      simpa using hbound hxy hx.1 hy.2
    · have hxa : x = a := le_antisymm (le_of_not_gt hax) hx.1
      subst x
      simp only [riemannPrimitive, dif_neg (lt_irrefl a), dif_pos hxy, sub_zero]
      exact hbound hxy le_rfl hy.2
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
  rcases lt_trichotomy x y with h|rfl|h
  · exact hdist x hx y hy h
  · simp
  · simpa only [dist_comm] using hdist y hy x hx h

theorem riemann_primitive_continuous {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : RiemannIntegrableOn f a b hab) (M : NNReal)
    (hM : ∀ x ∈ Icc a b, |f x| ≤ (M : ℝ)) :
    ContinuousOn (riemannPrimitive f a) (Icc a b) :=
  (riemann_primitive_lipschitz hab hf M hM).continuousOn

end Spivak.Calculus.Chapter13

open MeasureTheory Set Filter intervalIntegral
open scoped Interval

namespace Spivak.Calculus.Chapter13.Exercises

/-- Exercises 1 and 2, evaluated by the power integral formula. -/
theorem integral_cube (b : ℝ) : (∫ x in 0..b, x^3) = b^4/4 := by
  rw [integral_pow]
  norm_num

theorem integral_fourth_power (b : ℝ) : (∫ x in 0..b, x^4) = b^5/5 := by
  rw [integral_pow]
  norm_num

/-- Exercises 3(b) and 4(c): the value for a natural power. -/
theorem integral_natural_power (n : ℕ) (a b : ℝ) :
    (∫ x in a..b, x^n) = (b^(n+1)-a^(n+1))/(n+1) := integral_pow n

private theorem symmetric_integral_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (a : ℝ) :
    (∫ x in -a..a, f x) = 0 := by
  have h := integral_comp_neg (a := -a) (b := a) f
  have he : (fun x => f (-x)) = (fun x => -f x) := funext hf
  rw [he, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-- Exercise 5(i): the integrand is odd. -/
theorem integral_odd_semicircle_cube :
    (∫ x in (-1 : ℝ)..1, x^3 * Real.sqrt (1-x^2)) = 0 := by
  apply symmetric_integral_of_odd
  intro x
  simp only
  rw [show (-x)^2 = x^2 by ring]
  ring

/-- Exercise 5(ii): only the even component contributes. -/
theorem integral_semicircle_with_odd_component :
    (∫ x in (-1 : ℝ)..1, (x^5+3) * Real.sqrt (1-x^2)) = 3 * Real.pi/2 := by
  have hu : Continuous (fun x : ℝ => x^5 * Real.sqrt (1-x^2)) := by fun_prop
  have hv : Continuous (fun x : ℝ => (3:ℝ) * Real.sqrt (1-x^2)) := by fun_prop
  have hz : (∫ x in (-1 : ℝ)..1, x^5 * Real.sqrt (1-x^2)) = 0 := by
    apply symmetric_integral_of_odd
    intro x
    simp only
    rw [show (-x)^2 = x^2 by ring]
    ring
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _), hz, zero_add,
    intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  ring

/-- Exercise 9: a separated iterated integral factors. -/
theorem separated_iterated_integral (f g : ℝ → ℝ) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, f x * g y) =
      (∫ x in a..b, f x) * (∫ y in c..d, g y) := by
  simp_rw [intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mul_const _ _

/-- Exercise 12: restriction to a smaller closed interval. -/
theorem intervalIntegrable_subinterval {f : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hf : IntervalIntegrable f volume a d) :
    IntervalIntegrable f volume b c := by
  apply hf.mono_set
  rw [uIcc_of_le hbc, uIcc_of_le (hab.trans (hbc.trans hcd))]
  exact Icc_subset_Icc hab hcd

/-- Exercise 13(a): the integral of a pointwise nonnegative function is nonnegative. -/
theorem interval_integral_nonnegative {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, 0 ≤ f x) :
    0 ≤ ∫ x in a..b, f x := integral_nonneg hab hf

/-- Exercise 13(b): the integral preserves pointwise order. -/
theorem interval_integral_monotone {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := integral_mono_on hab hf hg h

/-- Exercise 14: translation of both endpoints and the argument. -/
theorem translated_integral (f : ℝ → ℝ) (a b c : ℝ) :
    (∫ x in a..b, f x) = ∫ x in a+c..b+c, f (x-c) := by
  rw [integral_comp_sub_right]
  simp

/-- Exercise 15: multiplicative identity for the integral of the reciprocal.
Positive endpoints ensure that the intervals avoid the pole. -/
theorem reciprocal_integral_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in 1..a, (1:ℝ)/x) + (∫ x in 1..b, (1:ℝ)/x) =
      ∫ x in 1..a*b, (1:ℝ)/x := by
  rw [integral_one_div_of_pos one_pos ha, integral_one_div_of_pos one_pos hb,
    integral_one_div_of_pos one_pos (mul_pos ha hb)]
  simp [Real.log_mul ha.ne' hb.ne']

/-- Exercise 16: scaling, including a zero or negative scale by orientation. -/
theorem scaled_integral (f : ℝ → ℝ) (a b c : ℝ) :
    (∫ x in c*a..c*b, f x) = c * (∫ x in a..b, f (c*x)) := by
  simpa only [smul_eq_mul] using (smul_integral_comp_mul_left (a := a) (b := b) f c).symm

/-- Exercise 18(a): the scaling law for natural powers. -/
theorem scaling_power_integral (n : ℕ) (a : ℝ) :
    (∫ x in 0..a, x^n) = (∫ x in (0:ℝ)..1, x^n) * a^(n+1) := by
  simp only [integral_pow]
  have hz : (0:ℝ)^(n+1) = 0 := zero_pow (Nat.succ_ne_zero n)
  have hn : (n:ℝ) + 1 ≠ 0 := by positivity
  simp only [hz, sub_zero, one_pow]
  field_simp

/-- Exercise 20(c): monotone functions on the interval are interval integrable. -/
theorem monotoneOn_interval_integrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  (show MonotoneOn f (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable

/-- Exercise 23(a): the average value lies between any pointwise bounds. -/
theorem integral_average_bounds {f : ℝ → ℝ} {a b m M : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b)
    (hl : ∀ x ∈ Icc a b, m ≤ f x) (hu : ∀ x ∈ Icc a b, f x ≤ M) :
    ∃ c ∈ Icc m M, (∫ x in a..b, f x) = (b-a)*c := by
  have hp : 0 < b-a := sub_pos.mpr hab
  have hl' := integral_mono_on hab.le (intervalIntegral.intervalIntegrable_const (c := m)) hf hl
  have hu' := integral_mono_on hab.le hf (intervalIntegral.intervalIntegrable_const (c := M)) hu
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hl' hu'
  refine ⟨(∫ x in a..b, f x)/(b-a), ⟨?_, ?_⟩, ?_⟩
  · apply (le_div_iff₀ hp).2
    linarith only [hl']
  · apply (div_le_iff₀ hp).2
    linarith only [hu']
  · field_simp

/-- Exercise 23(c): the weighted mean value theorem. -/
theorem weighted_integral_mean_value {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∃ c ∈ Icc a b, (∫ x in a..b, f x*g x) = f c * (∫ x in a..b, g x) := by
  have hfu : ContinuousOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  obtain ⟨c,hc,h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg hfu hg
    (fun x hx => hg0 x (uIcc_of_le hab ▸ uIoc_subset_uIcc hx))
  exact ⟨c,uIcc_of_le hab ▸ hc,h⟩

/-- Exercise 23(b): a continuous function attains its integral average. -/
theorem integral_mean_value {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, (∫ x in a..b, f x) = (b-a)*f c := by
  obtain ⟨c,hc,h⟩ := weighted_integral_mean_value (g := fun _ => 1) hab hf
    intervalIntegral.intervalIntegrable_const (fun _ _ => zero_le_one)
  exact ⟨c,hc,by simpa [smul_eq_mul, mul_comm] using h⟩

/-- Exercise 23(d): the same conclusion for a nonpositive weight. -/
theorem weighted_integral_mean_value_nonpos {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (hg0 : ∀ x ∈ Icc a b, g x ≤ 0) :
    ∃ c ∈ Icc a b, (∫ x in a..b, f x*g x) = f c * (∫ x in a..b, g x) := by
  obtain ⟨c,hc,h⟩ := weighted_integral_mean_value (g := fun x => -g x) hab hf hg.neg
    (fun x hx => neg_nonneg.mpr (hg0 x hx))
  simp only [mul_neg, intervalIntegral.integral_neg] at h
  exact ⟨c,hc,neg_inj.mp h⟩

/-- Exercise 31(c): pointwise positivity on a nondegenerate interval gives
a strictly positive integral. -/
theorem positive_interval_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) (hp : ∀ x ∈ Icc a b, 0 < f x) :
    0 < ∫ x in a..b, f x :=
  intervalIntegral_pos_of_pos_on hf (fun x hx => hp x (Ioo_subset_Icc_self hx)) hab

/-- Exercise 37: triangle inequality for the integral. -/
theorem integral_absolute_value_bound (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| := abs_integral_le_integral_abs hab

/-- Exercise 39: Cauchy–Schwarz, by the discriminant of the nonnegative
quadratic obtained by integrating the square of `t*f+g`. -/
theorem integral_cauchy_schwarz {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun x => f x ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x => g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x => f x * g x) volume a b) :
    (∫ x in a..b, f x*g x)^2 ≤ (∫ x in a..b, f x^2)*(∫ x in a..b, g x^2) := by
  let A := ∫ x in a..b, f x^2
  let B := ∫ x in a..b, f x*g x
  let C := ∫ x in a..b, g x^2
  have hquad (t : ℝ) : 0 ≤ A*(t*t)+(2*B)*t+C := by
    have hs := integral_nonneg_of_forall (a := a) (b := b) (μ := volume)
      (f := fun x => (t*f x+g x)^2) hab (fun x => sq_nonneg _)
    have he : (fun x => (t*f x+g x)^2) =
        (fun x => t^2 * (f x^2) + (2*t)*(f x*g x) + g x^2) := by
      funext x
      ring
    rw [he, intervalIntegral.integral_add ((hf.const_mul (t^2)).add (hfg.const_mul (2*t))) hg,
      intervalIntegral.integral_add (hf.const_mul (t^2)) (hfg.const_mul (2*t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hs
    change 0 ≤ t^2*A+(2*t)*B+C at hs
    nlinarith only [hs]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  change B^2 ≤ A*C
  nlinarith only [hd]

end Spivak.Calculus.Chapter13.Exercises

open MeasureTheory Set Filter intervalIntegral
open scoped Interval

namespace Spivak.Calculus.Chapter13.Exercises

/-- Exercise 29: every integrable function has a point bisecting its integral. -/
theorem integral_bisection {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    ∃ x ∈ Icc a b, (∫ t in a..x, f t) = ∫ t in x..b, f t := by
  let F := fun x => ∫ t in a..x, f t
  have hC : ContinuousOn F (Icc a b) := by
    simpa only [uIcc_of_le hab] using continuousOn_primitive_interval' hf left_mem_uIcc
  have hFa : F a = 0 := integral_same
  let y := F b / 2
  have hy : y ∈ uIcc (F a) (F b) := by
    rw [hFa, mem_uIcc]
    dsimp [y]
    rcases le_total 0 (F b) with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_uIcc (by simpa only [uIcc_of_le hab] using hC) hy
  rw [uIcc_of_le hab] at hx
  have hax := hf.mono_set (show uIcc a x ⊆ uIcc a b by
    rw [uIcc_of_le hx.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hx.2)
  have hs := integral_interval_sub_left hf hax
  change F b - F x = _ at hs
  change F x = F b/2 at he
  refine ⟨x,hx,?_⟩
  change F x = _
  linarith only [hs,he]

/-- Exercise 32(a): test a continuous function against itself. -/
theorem continuous_zero_of_orthogonal_tests {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) → (∫ x in a..b, f x*g x) = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  by_contra hn
  have hp := intervalIntegral.integral_pos hab (hf.mul hf)
    (fun x _ => mul_self_nonneg (f x)) ⟨x,hx,mul_self_pos.mpr hn⟩
  exact hp.ne' (h f hf)

/-- Exercise 32(b): the polynomial weight vanishes at both ends and is
strictly positive inside the interval. -/
theorem continuous_zero_of_orthogonal_zero_endpoint_tests
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) → g a = 0 → g b = 0 →
      (∫ x in a..b, f x*g x) = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  suffices hzero : EqOn f (fun _ => 0) (Ioo a b) by
    exact hzero.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  intro x hx
  by_contra hn
  let g := fun t => f t * ((t-a)*(b-t))
  have hg : ContinuousOn g (Icc a b) :=
    hf.mul (((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).continuousOn)
  have hp : ∀ y ∈ Ioc a b, 0 ≤ f y*g y := by
    intro y hy
    dsimp [g]
    rw [← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (mul_nonneg (sub_nonneg.mpr hy.1.le)
      (sub_nonneg.mpr hy.2))
  have hpos : 0 < f x*g x := by
    dsimp [g]
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hn) (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have hit := intervalIntegral.integral_pos hab (hf.mul hg) hp
    ⟨x,Ioo_subset_Icc_self hx,hpos⟩
  exact hit.ne' (h g hg (by simp [g]) (by simp [g]))

end Spivak.Calculus.Chapter13.Exercises
