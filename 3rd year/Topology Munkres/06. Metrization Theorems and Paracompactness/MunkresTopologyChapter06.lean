import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.PartitionOfUnity

/-! Munkres, *Topology*, Chapter 6, §§39–42. -/

open Set Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction

namespace MunkresTopology.Chapter06

variable {X : Type*} [TopologicalSpace X]

universe u

/-- A basis presented as countably many locally finite indexed families. -/

def HasSigmaLocallyFiniteBasis (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (J : ℕ → Type u) (B : (n : ℕ) → J n → Set X),
    (∀ n, LocallyFinite (B n)) ∧ IsTopologicalBasis (⋃ n, range (B n))

theorem locally_finite_subfamily {ι κ : Type*} {A : ι → Set X}
    (hA : LocallyFinite A) {j : κ → ι} (hj : Function.Injective j) :
    LocallyFinite (A ∘ j) :=
  hA.comp_injective hj

theorem locally_finite_closures {ι : Type*} {A : ι → Set X}
    (hA : LocallyFinite A) : LocallyFinite (fun i ↦ closure (A i)) :=
  hA.closure

theorem locally_finite_closure_union {ι : Type*} {A : ι → Set X}
    (hA : LocallyFinite A) : closure (⋃ i, A i) = ⋃ i, closure (A i) :=
  hA.closure_iUnion

theorem locally_finite_closed_union {ι : Type*} {A : ι → Set X}
    (hA : LocallyFinite A) (hc : ∀ i, IsClosed (A i)) : IsClosed (⋃ i, A i) :=
  hA.isClosed_iUnion hc

/-- Open sets in a regular space with a σ-locally finite basis are unions of
countably many closed sets whose interiors cover the open set. -/
theorem open_closed_exhaustion [RegularSpace X] (h : HasSigmaLocallyFiniteBasis X)
    {U : Set X} (ho : IsOpen U) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ (∀ n, C n ⊆ U) ∧
      (⋃ n, interior (C n)) = U := by
  obtain ⟨J, B, hB, hb⟩ := h
  let C (n : ℕ) : Set X := ⋃ i : {i : J n // closure (B n i) ⊆ U}, closure (B n i)
  have hc (n : ℕ) : C n ⊆ U := iUnion_subset fun i ↦ i.property
  refine ⟨C, fun n ↦ ((hB n).closure.comp_injective Subtype.val_injective).isClosed_iUnion
    (fun _ ↦ isClosed_closure), hc, Subset.antisymm ?_ ?_⟩
  · exact iUnion_subset fun n ↦ interior_subset.trans (hc n)
  · intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := hb.exists_closure_subset (ho.mem_nhds hx)
    obtain ⟨n, i, rfl⟩ := mem_iUnion.mp hV
    have hVi : IsOpen (B n i) := hb.isOpen (mem_iUnion.mpr ⟨n, mem_range_self i⟩)
    have hsub : B n i ⊆ C n :=
      subset_closure.trans (subset_iUnion (fun j : {j : J n // closure (B n j) ⊆ U} ↦
        closure (B n j)) ⟨i, hVU⟩)
    exact mem_iUnion.mpr ⟨n, (interior_maximal hsub hVi) hxV⟩

theorem closed_isGδ_of_sigma_basis [RegularSpace X] (h : HasSigmaLocallyFiniteBasis X)
    {A : Set X} (ha : IsClosed A) : IsGδ A := by
  obtain ⟨C, hc, hs, hu⟩ := open_closed_exhaustion h ha.isOpen_compl
  have he : (⋃ n, C n) = Aᶜ :=
    Subset.antisymm (iUnion_subset hs) (hu ▸ iUnion_mono fun _ ↦ interior_subset)
  refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n ↦ (C n)ᶜ, fun n ↦ (hc n).isOpen_compl, ?_⟩
  rw [← compl_iUnion, he, compl_compl]

theorem sigma_locally_finite_basis_normal [T3Space X] (h : HasSigmaLocallyFiniteBasis X) :
    NormalSpace X := by
  constructor
  intro A B ha hb hab
  obtain ⟨P, hp, hpB, hpcover⟩ := open_closed_exhaustion h hb.isOpen_compl
  obtain ⟨Q, hq, hqA, hqcover⟩ := open_closed_exhaustion h ha.isOpen_compl
  let U := ⋃ n : ℕ, interior (P n) \ ⋃ k ∈ Finset.range (n + 1), Q k
  let V := ⋃ n : ℕ, interior (Q n) \ ⋃ k ∈ Finset.range (n + 1), P k
  refine ⟨U, V, isOpen_iUnion (fun n ↦ isOpen_interior.sdiff (isClosed_biUnion_finset (s := Finset.range (n + 1))
    (fun k _ ↦ hq k))), isOpen_iUnion (fun n ↦ isOpen_interior.sdiff (isClosed_biUnion_finset (s := Finset.range (n + 1))
    (fun k _ ↦ hp k))), ?_, ?_, ?_⟩
  · intro x hx
    have hxb : x ∈ Bᶜ := fun hxB ↦ Set.disjoint_left.mp hab hx hxB
    rw [← hpcover] at hxb
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxb
    exact mem_iUnion.mpr ⟨n, hn, fun hq' ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.mp hq'
      obtain ⟨_, hkQ⟩ := mem_iUnion.mp hk
      exact hqA k hkQ hx⟩
  · intro x hx
    have hxa : x ∈ Aᶜ := fun hxA ↦ Set.disjoint_left.mp hab hxA hx
    rw [← hqcover] at hxa
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxa
    exact mem_iUnion.mpr ⟨n, hn, fun hp' ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.mp hp'
      obtain ⟨_, hkP⟩ := mem_iUnion.mp hk
      exact hpB k hkP hx⟩
  · apply Set.disjoint_left.mpr
    intro x hxU hxV
    obtain ⟨n, hn, hn'⟩ := mem_iUnion.mp hxU
    obtain ⟨m, hm, hm'⟩ := mem_iUnion.mp hxV
    rcases le_total n m with hnm | hmn
    · exact hm' (mem_iUnion.mpr ⟨n, mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnm), interior_subset hn⟩⟩)
    · exact hn' (mem_iUnion.mpr ⟨m, mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), interior_subset hm⟩⟩)

/-- A locally finite family of continuous coordinates bounded by one gives a
continuous map into bounded functions with their uniform metric. -/
private theorem continuous_bounded_coordinates {J : Type*} [TopologicalSpace J] [DiscreteTopology J]
    {A : J → Set X} (hA : LocallyFinite A) (f : J → C(X, ℝ))
    (hf : ∀ i x, f i x ∈ Icc (0 : ℝ) 1) (hz : ∀ i, EqOn (f i) 0 (A i)ᶜ) :
    ∃ F : X → J →ᵇ ℝ, Continuous F ∧ ∀ x i, F x i = f i x := by
  let F (x : X) : J →ᵇ ℝ :=
    ⟨⟨fun i ↦ f i x, continuous_of_discreteTopology⟩, 1,
      fun i j ↦ Real.dist_le_of_mem_Icc_01 (hf i x) (hf j x)⟩
  refine ⟨F, continuous_iff_continuousAt.mpr fun x ↦ ?_, fun _ _ ↦ rfl⟩
  obtain ⟨U, hxU, hfin⟩ := hA x
  refine (Metric.nhds_basis_closedBall.tendsto_right_iff).mpr fun ε hε ↦ ?_
  have hnear : ∀ᶠ y in 𝓝 x, ∀ i ∈ {i | (A i ∩ U).Nonempty}, dist (f i y) (f i x) ≤ ε :=
    (eventually_all_finite hfin).mpr fun i _ ↦
      (f i).continuous.tendsto x (Metric.closedBall_mem_nhds _ hε)
  filter_upwards [hxU, hnear] with y hyU hy
  refine (BoundedContinuousFunction.dist_le hε.le).mpr fun i ↦ ?_
  by_cases hi : (A i ∩ U).Nonempty
  · exact hy i hi
  · have hy' : y ∈ (A i)ᶜ := fun h ↦ hi ⟨y, h, hyU⟩
    have hx' : x ∈ (A i)ᶜ := fun h ↦ hi ⟨x, h, mem_of_mem_nhds hxU⟩
    change dist (f i y) (f i x) ≤ ε
    have hy0 : f i y = 0 := hz i hy'
    have hx0 : f i x = 0 := hz i hx'
    simpa [hy0, hx0] using hε.le

theorem metrizable_of_regular_sigma_basis [T3Space X] (h : HasSigmaLocallyFiniteBasis X) :
    MetrizableSpace X := by
  classical
  let _ : NormalSpace X := sigma_locally_finite_basis_normal h
  have hex {U : Set X} (ho : IsOpen U) := open_closed_exhaustion h ho
  obtain ⟨J, B, hB, hb⟩ := h
  let _ (n : ℕ) : TopologicalSpace (J n) := ⊥
  let _ (n : ℕ) : DiscreteTopology (J n) := ⟨rfl⟩
  have hBo (n : ℕ) (i : J n) : IsOpen (B n i) :=
    hb.isOpen (mem_iUnion.mpr ⟨n, mem_range_self i⟩)
  choose C hCc hCB hCov using fun n i ↦ hex (hBo n i)
  have hfun (n : ℕ) (m : ℕ) (i : J n) :
      ∃ f : C(X, ℝ), EqOn f 0 (B n i)ᶜ ∧ EqOn f 1 (C n i m) ∧
        ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
    exists_continuous_zero_one_of_isClosed (hBo n i).isClosed_compl (hCc n i m)
      (disjoint_compl_left.mono_right (hCB n i m))
  choose f hf₀ hf₁ hfb using hfun
  choose F hFc hFe using fun n m ↦ continuous_bounded_coordinates (hB n) (f n m)
    (hfb n m) (hf₀ n m)
  let e : X → ((p : ℕ × ℕ) → (J p.1 →ᵇ ℝ)) := fun x p ↦ F p.1 p.2 x
  have hec : Continuous e := continuous_pi fun p ↦ hFc p.1 p.2
  have he : IsInducing e := by
    refine isInducing_iff_nhds.mpr fun x ↦ le_antisymm
      (Filter.map_le_iff_le_comap.mp (hec.tendsto x)) ?_
    intro U hU
    obtain ⟨V, hV, hxV, hVU⟩ := hb.mem_nhds_iff.mp hU
    obtain ⟨n, i, rfl⟩ := mem_iUnion.mp hV
    rw [← hCov n i] at hxV
    obtain ⟨m, hm⟩ := mem_iUnion.mp hxV
    let W : Set ((p : ℕ × ℕ) → (J p.1 →ᵇ ℝ)) :=
      (fun z ↦ z (n, m) i) ⁻¹' ({0}ᶜ)
    have hWo : IsOpen W := isOpen_compl_singleton.preimage
      (((BoundedContinuousFunction.lipschitz_eval_const i).continuous).comp (continuous_apply (n, m)))
    have hxW : e x ∈ W := by
      change F n m x i ≠ 0
      rw [hFe, show f n m i x = 1 from hf₁ n m i (interior_subset hm)]
      exact one_ne_zero
    refine mem_comap.mpr ⟨W, hWo.mem_nhds hxW, fun y hy ↦ hVU ?_⟩
    by_contra hy'
    have hz : f n m i y = 0 := hf₀ n m i hy'
    exact hy ((hFe n m y i).trans hz)
  exact he.isEmbedding.metrizableSpace


/-- Local metrizability in the open-neighborhood formulation. -/
def LocallyMetrizable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ MetrizableSpace U

theorem metrizable_locally_metrizable [MetrizableSpace X] : LocallyMetrizable X :=
  fun x ↦ ⟨univ, isOpen_univ, mem_univ x, inferInstance⟩

theorem metrizable_paracompact [MetrizableSpace X] : ParacompactSpace X := by
  let _ := metrizableSpaceMetric X
  infer_instance

theorem metrizable_open_cover_refinement [MetrizableSpace X] {ι : Type*}
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = univ ∧
      LocallyFinite V ∧ ∀ i, V i ⊆ U i := by
  let _ : ParacompactSpace X := metrizable_paracompact
  exact precise_refinement U ho hc

theorem paracompact_hausdorff_normal [ParacompactSpace X] [T2Space X] : T4Space X :=
  inferInstance

theorem closed_subspace_paracompact [ParacompactSpace X] {A : Set X} (hA : IsClosed A) :
    ParacompactSpace A :=
  hA.isClosedEmbedding_subtypeVal.paracompactSpace

theorem regular_lindelof_paracompact [RegularSpace X] [LindelofSpace X] :
    ParacompactSpace X := by
  classical
  constructor
  intro ι U hU hUc
  by_cases hX : IsEmpty X
  · let _ := hX
    exact ⟨ι, fun _ ↦ ∅, fun _ ↦ isOpen_empty, Subsingleton.elim _ _,
      fun x ↦ isEmptyElim x, fun i ↦ ⟨i, empty_subset _⟩⟩
  have : Nonempty X := not_isEmpty_iff.mp hX
  have hlocal (x : X) : ∃ i W, IsOpen W ∧ x ∈ W ∧ closure W ⊆ U i := by
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hUc x
    obtain ⟨W, hWo, hxW, hWU⟩ :=
      (isTopologicalBasis_opens (α := X)).exists_closure_subset ((hU i).mem_nhds hi)
    exact ⟨i, W, hWo, hxW, hWU⟩
  choose i W hWo hxW hWU using hlocal
  obtain ⟨a, ha⟩ := isLindelof_univ.indexed_countable_subcover W hWo
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxW x⟩)
  let R (n : ℕ) := U (i (a n)) \ ⋃ k ∈ Finset.range n, closure (W (a k))
  have hRc (x : X) : ∃ n, x ∈ R n := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ha (mem_univ x))
    have hex : ∃ k, x ∈ closure (W (a k)) := ⟨n, subset_closure hn⟩
    refine ⟨Nat.find hex, hWU _ (Nat.find_spec hex), ?_⟩
    intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨hkn, hkx⟩ := mem_iUnion.mp hk
    exact Nat.find_min hex (Finset.mem_range.mp hkn) hkx
  have hRf : LocallyFinite R := by
    intro x
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ha (mem_univ x))
    refine ⟨W (a n), (hWo _).mem_nhds hn, (finite_le_nat n).subset ?_⟩
    intro k hk
    by_contra hnk
    have hlt : n < k := Nat.lt_of_not_ge hnk
    obtain ⟨y, hyR, hyW⟩ := hk
    exact hyR.2 (mem_iUnion.mpr ⟨n,
      mem_iUnion.mpr ⟨Finset.mem_range.mpr hlt, subset_closure hyW⟩⟩)
  refine ⟨ULift ℕ, R ∘ ULift.down,
    fun n ↦ (hU _).sdiff (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure),
    iUnion_eq_univ_iff.mpr (fun x ↦ ?_), hRf.comp_injective ULift.down_injective,
    fun n ↦ ⟨i (a n.down), sdiff_subset⟩⟩
  obtain ⟨n, hn⟩ := hRc x
  exact ⟨⟨n⟩, hn⟩

theorem shrinking_open_cover [ParacompactSpace X] [T2Space X] {ι : Type*}
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, (⋃ i, V i) = univ ∧ (∀ i, IsOpen (V i)) ∧
      LocallyFinite V ∧ ∀ i, closure (V i) ⊆ U i := by
  obtain ⟨W, hWo, hWc, hWf, hWU⟩ := precise_refinement U ho hc
  obtain ⟨V, hVc, hVo, hVW⟩ := exists_iUnion_eq_closure_subset hWo hWf.point_finite hWc
  exact ⟨V, hVc, hVo, hWf.subset (fun i ↦ subset_closure.trans (hVW i)),
    fun i ↦ (hVW i).trans (hWU i)⟩

theorem subordinate_partition [ParacompactSpace X] [T2Space X] {ι : Type*}
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ f : PartitionOfUnity ι X univ, f.IsSubordinate U :=
  PartitionOfUnity.exists_isSubordinate isClosed_univ U ho hc.ge

theorem paracompact_locally_metrizable_sigma_basis [ParacompactSpace X]
    (hl : LocallyMetrizable X) : HasSigmaLocallyFiniteBasis X := by
  classical
  choose U hUo hxU hUm using hl
  obtain ⟨V, hVo, hVc, hVf, hVU⟩ := precise_refinement U hUo
    (iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hxU x⟩)
  have hVm (i : X) : MetrizableSpace (V i) := by
    let _ := hUm i
    exact (IsEmbedding.inclusion (hVU i)).metrizableSpace
  let _ (i : X) := @metrizableSpaceMetric (V i) _ (hVm i)
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := Nat.one_div_pos_of_nat
  let A (n : ℕ) (p : (i : X) × V i) : Set X := Subtype.val '' Metric.ball p.2 (r n)
  have hAo (n : ℕ) (p : (i : X) × V i) : IsOpen (A n p) :=
    (hVo p.1).isOpenEmbedding_subtypeVal.isOpenMap _ Metric.isOpen_ball
  have hAc (n : ℕ) : ⋃ p, A n p = univ := by
    refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hVc x
    exact ⟨⟨i, ⟨x, hi⟩⟩, ⟨⟨x, hi⟩, Metric.mem_ball_self (hr n), rfl⟩⟩
  choose B hBo hBc hBf hBA using fun n ↦ precise_refinement (A n) (hAo n) (hAc n)
  refine ⟨fun _ ↦ (i : X) × V i, B, hBf, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · intro W hW
    obtain ⟨n, p, rfl⟩ := mem_iUnion.mp hW
    exact hBo n p
  · intro x W hxW hWo
    let I := {i : X | x ∈ V i}
    let _ : Finite I := (hVf.point_finite x).to_subtype
    have hsmall (i : I) :
        ∀ᶠ n : ℕ in atTop, Metric.ball (⟨x, i.property⟩ : V i) (2 * r n) ⊆ Subtype.val ⁻¹' W := by
      have hN : Subtype.val ⁻¹' W ∈ 𝓝 (⟨x, i.property⟩ : V i) :=
        (hWo.preimage continuous_subtypeVal).mem_nhds hxW
      obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hN
      have ht : Tendsto (fun n ↦ 2 * r n) atTop (𝓝 (0 : ℝ)) := by
        simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      have hev : ∀ᶠ n : ℕ in atTop, 2 * r n < ε := ht (gt_mem_nhds hε)
      exact hev.mono fun _ hn ↦
        (Metric.ball_subset_ball (le_of_lt hn)).trans hεW
    obtain ⟨n, hn⟩ := (eventually_all.mpr hsmall).exists
    obtain ⟨p, hxp⟩ := iUnion_eq_univ_iff.mp (hBc n) x
    obtain ⟨a, ha, hax⟩ := hBA n p hxp
    refine ⟨B n p, mem_iUnion.mpr ⟨n, mem_range_self p⟩, hxp, fun y hy ↦ ?_⟩
    obtain ⟨b, hb, hby⟩ := hBA n p hy
    have hix : x ∈ V p.1 := hax ▸ a.property
    have hs := hn ⟨p.1, hix⟩
    have hd : dist b a < 2 * r n := by
      rw [Metric.mem_ball] at ha hb
      have ht := dist_triangle_right b a p.2
      linarith
    have hba : b ∈ Metric.ball (⟨x, hix⟩ : V p.1) (2 * r n) := by
      rw [show (⟨x, hix⟩ : V p.1) = a from Subtype.ext hax.symm]
      exact hd
    exact hby ▸ hs hba

theorem nagata_smirnov :
    MetrizableSpace X ↔ T3Space X ∧ HasSigmaLocallyFiniteBasis X := by
  refine ⟨fun h ↦ ?_, fun ⟨h₃, hB⟩ ↦ ?_⟩
  · let _ := h
    let _ : MetricSpace X := metrizableSpaceMetric X
    exact ⟨inferInstance, paracompact_locally_metrizable_sigma_basis metrizable_locally_metrizable⟩
  · let _ := h₃
    exact metrizable_of_regular_sigma_basis hB

theorem smirnov :
    MetrizableSpace X ↔ ParacompactSpace X ∧ T2Space X ∧ LocallyMetrizable X := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, h₂, hl⟩ ↦ ?_⟩
  · let _ := h
    exact ⟨metrizable_paracompact, inferInstance, metrizable_locally_metrizable⟩
  · let _ := hp
    let _ := h₂
    exact metrizable_of_regular_sigma_basis (paracompact_locally_metrizable_sigma_basis hl)

end MunkresTopology.Chapter06
