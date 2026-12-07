import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Bounded

/-! Selected results from Munkres, *Topology*, Chapter 8. -/

open Set Filter Topology TopologicalSpace

namespace MunkresTopology.Chapter08

variable {X : Type*} [TopologicalSpace X]

theorem baire_iff_closed_nowhere_dense_union :
    BaireSpace X ↔ ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) →
      (∀ n, IsNowhereDense (F n)) → interior (⋃ n, F n) = ∅ :=
  baireSpace_iff_interior_iUnion_eq_empty

theorem baire_iff_dense_open_intersection :
    BaireSpace X ↔ ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) →
      (∀ n, Dense (U n)) → Dense (⋂ n, U n) :=
  baireSpace_iff X

theorem complete_metric_baire (Y : Type*) [MetricSpace Y] [CompleteSpace Y] :
    BaireSpace Y :=
  inferInstance

theorem locally_compact_hausdorff_baire [LocallyCompactSpace X] [T2Space X] :
    BaireSpace X :=
  inferInstance

theorem compact_hausdorff_baire [CompactSpace X] [T2Space X] : BaireSpace X :=
  inferInstance

theorem nested_small_closed_intersection {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (C : ℕ → Set Y) (hm : Antitone C) (hc : ∀ n, IsClosed (C n))
    (hb : ∀ n, Bornology.IsBounded (C n)) (hn : ∀ n, (C n).Nonempty)
    (hd : Tendsto (fun n ↦ Metric.diam (C n)) atTop (𝓝 0)) :
    (⋂ n, C n).Nonempty := by
  apply Metric.nonempty_iInter_of_nonempty_biInter hc hb _ hd
  intro N
  obtain ⟨x, hx⟩ := hn N
  exact ⟨x, mem_iInter.mpr fun n ↦ mem_iInter.mpr fun h ↦ hm h hx⟩

theorem open_baire_subspace [BaireSpace X] {U : Set X} (hU : IsOpen U) :
    BaireSpace U :=
  hU.baireSpace

theorem dense_gdelta_baire_subspace [BaireSpace X] {A : Set X} (hA : IsGδ A)
    (hd : Dense A) : BaireSpace A :=
  hA.baireSpace_of_dense hd

theorem baire_closed_cover [BaireSpace X] (F : ℕ → Set X)
    (hF : ∀ n, IsClosed (F n)) (hc : ⋃ n, F n = univ) :
    Dense (⋃ n, interior (F n)) :=
  dense_iUnion_interior_of_closed hF hc

theorem baire_no_isolated_uncountable [BaireSpace X] [T1Space X] [Nonempty X]
    (h : ∀ x : X, ¬ IsOpen ({x} : Set X)) : ¬ Countable X := by
  intro hc
  let _ := hc
  have hd : Dense (⋂ x : X, ({x} : Set X)ᶜ) :=
    dense_iInter_of_isOpen (fun _ ↦ isOpen_compl_singleton)
      (fun x ↦ dense_compl_singleton_iff_not_open.mpr (h x))
  obtain ⟨x, hx⟩ := hd.nonempty
  exact (mem_iInter.mp hx x) (mem_singleton x)

theorem continuity_points_gdelta {Y : Type*} [MetricSpace Y] (f : X → Y) :
    IsGδ {x | ContinuousAt f x} :=
  IsGδ.setOfPred_continuousAt f

theorem pointwise_limit_dense_continuity [BaireSpace X] {Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) (hf : ∀ n, Continuous (f n))
    (hg : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Dense {x | ContinuousAt g x} := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let C (k n : ℕ) : Set X := {x | ∀ m ≥ n, ∀ j ≥ n, dist (f m x) (f j x) ≤ r k}
  have hc (k n : ℕ) : IsClosed (C k n) := by
    simp only [C, ofPred_forall]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ isClosed_le ((hf m).dist (hf j)) continuous_const
  have hcover (k : ℕ) : ⋃ n, C k n = univ := by
    refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    have hr : 0 < r k := by dsimp [r]; positivity
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp (hg x).cauchySeq (r k) hr
    exact ⟨n, fun m hm j hj ↦ (hn m hm j hj).le⟩
  have hd : Dense (⋂ k, ⋃ n, interior (C k n)) :=
    dense_iInter_of_isOpen (fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_interior)
      (fun k ↦ baire_closed_cover (C k) (hc k) (hcover k))
  have hlim {k n : ℕ} {x : X} (hx : x ∈ C k n) : dist (f n x) (g x) ≤ r k :=
    le_of_tendsto ((tendsto_const_nhds (x := f n x)).dist (hg x))
      (eventually_atTop.mpr ⟨n, fun j hj ↦ hx n le_rfl j hj⟩)
  refine hd.mono fun x hx ↦ ?_
  refine Metric.nhds_basis_ball.tendsto_right_iff.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
  have hnear : ∀ᶠ y in 𝓝 x, dist (f n y) (f n x) < ε / 3 :=
    (hf n).tendsto x (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity))
  filter_upwards [isOpen_interior.mem_nhds hn, hnear] with y hy hny
  have h₁ := hlim (interior_subset hy)
  have h₂ := hlim (interior_subset hn)
  have h₃ := dist_triangle (g y) (f n y) (g x)
  have h₄ := dist_triangle (f n y) (f n x) (g x)
  rw [dist_comm (f n y) (g y)] at h₁
  exact Metric.mem_ball.mpr (by dsimp [r] at h₁ h₂; linarith)

section Dimension

/-- A finite indexed family has order at most n if at most n + 1 members contain
any given point. Indices, rather than distinct values, count in this definition. -/
def CoverOrderLE {ι : Type*} [Finite ι] (V : ι → Set X) (n : ℕ) : Prop :=
  ∀ x, Nat.card {i // x ∈ V i} ≤ n + 1

/-- Covering dimension at most n, in terms of finite open refinements. -/
def CoveringDimensionLE (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ k : ℕ, ∀ U : Fin k → Set X, (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
    ∃ m : ℕ, ∃ V : Fin m → Set X,
      (∀ j, IsOpen (V j)) ∧ (⋃ j, V j = univ) ∧
        (∀ j, ∃ i, V j ⊆ U i) ∧ CoverOrderLE V n

theorem covering_dimension_mono {n m : ℕ} (hm : n ≤ m)
    (h : CoveringDimensionLE X n) : CoveringDimensionLE X m := by
  intro k U ho hc
  obtain ⟨l, V, hVo, hVc, hr, hV⟩ := h k U ho hc
  exact ⟨l, V, hVo, hVc, hr, fun x ↦ (hV x).trans (Nat.succ_le_succ hm)⟩

theorem finite_discrete_dimension_zero [Finite X] [DiscreteTopology X] :
    CoveringDimensionLE X 0 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let e := (Fintype.equivFin X).symm
  intro k U _ hc
  refine ⟨Fintype.card X, fun j ↦ {e j}, fun _ ↦ isOpen_discrete _, ?_, ?_, ?_⟩
  · exact iUnion_eq_univ_iff.mpr fun x ↦ ⟨e.symm x, by simp⟩
  · intro j
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc (e j)
    exact ⟨i, singleton_subset_iff.mpr hi⟩
  · intro x
    have h : Subsingleton {j // x ∈ ({e j} : Set X)} := by
      constructor
      intro a b
      apply Subtype.ext
      exact e.injective ((mem_singleton_iff.mp a.property).symm.trans
        (mem_singleton_iff.mp b.property))
    exact (Finite.card_le_one_iff_subsingleton).mpr h

theorem closed_subspace_dimension_le {A : Set X} (hA : IsClosed A) {n : ℕ}
    (h : CoveringDimensionLE X n) : CoveringDimensionLE A n := by
  classical
  intro k U ho hc
  by_cases hk : k = 0
  · subst k
    refine ⟨0, U, ho, hc, fun j ↦ ⟨j, Subset.rfl⟩, ?_⟩
    intro x
    have hz : IsEmpty {j // x ∈ U j} := ⟨fun j ↦ Fin.elim0 j.val⟩
    simp
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  choose W hWo hWU using fun i ↦ isOpen_induced_iff.mp (ho i)
  let O : Fin (k + 1) → Set X := Fin.lastCases Aᶜ W
  have hOo (i : Fin (k + 1)) : IsOpen (O i) := by
    induction i using Fin.lastCases with
    | last => simpa [O] using hA.isOpen_compl
    | cast i => simpa [O] using hWo i
  have hOc : ⋃ i, O i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc ⟨x, hx⟩
      refine ⟨i.castSucc, ?_⟩
      simpa [O, ← hWU i] using hi
    · exact ⟨Fin.last k, by simpa [O] using hx⟩
  obtain ⟨l, V, hVo, hVc, hr, hv⟩ := h (k + 1) O hOo hOc
  refine ⟨l, fun j ↦ Subtype.val ⁻¹' V j, fun j ↦ (hVo j).preimage continuous_subtypeVal,
    ?_, ?_, fun x ↦ hv x.val⟩
  · exact iUnion_eq_univ_iff.mpr fun x ↦ iUnion_eq_univ_iff.mp hVc x.val
  · intro j
    obtain ⟨i, hi⟩ := hr j
    induction i using Fin.lastCases with
    | last =>
      refine ⟨⟨0, hkpos⟩, fun x hx ↦ ?_⟩
      have hnot : x.val ∉ A := by simpa [O] using hi hx
      exact (hnot x.property).elim
    | cast i =>
      refine ⟨i, fun x hx ↦ ?_⟩
      rw [← hWU i]
      exact show x.val ∈ W i from by simpa [O] using hi hx

theorem compact_dimension_refines_arbitrary_cover [CompactSpace X] {n : ℕ}
    (h : CoveringDimensionLE X n) {ι : Type*} (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ m : ℕ, ∃ V : Fin m → Set X, (∀ j, IsOpen (V j)) ∧ (⋃ j, V j = univ) ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧ CoverOrderLE V n := by
  classical
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U ho hc.ge
  let e := (Fintype.equivFin S).symm
  have he : ⋃ j, U (e j).val = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS (mem_univ x))
    obtain ⟨hiS, hix⟩ := mem_iUnion.mp hi
    exact ⟨e.symm ⟨i, hiS⟩, by simpa using hix⟩
  obtain ⟨m, V, hVo, hVc, hVr, hVm⟩ := h _ (fun j ↦ U (e j)) (fun j ↦ ho _) he
  exact ⟨m, V, hVo, hVc, fun j ↦ (hVr j).elim fun i hi ↦ ⟨e i, hi⟩, hVm⟩

theorem dimension_zero_has_clopen_basis [T1Space X] (h : CoveringDimensionLE X 0) :
    IsTopologicalBasis {U : Set X | IsClopen U} := by
  classical
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.isOpen) ?_
  intro x U hx ho
  let A : Fin 2 → Set X := fun i ↦ if i = 0 then U else {x}ᶜ
  have ha (i : Fin 2) : IsOpen (A i) := by
    by_cases hi : i = 0
    · simpa [A, hi] using ho
    · simp [A, hi]
  have hc : ⋃ i, A i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro y
    by_cases hy : y = x
    · exact ⟨0, by simpa [A, hy] using hx⟩
    · exact ⟨1, by simpa [A] using hy⟩
  obtain ⟨l, V, hVo, hVc, hr, hV⟩ := h 2 A ha hc
  obtain ⟨j, hxj⟩ := iUnion_eq_univ_iff.mp hVc x
  have hunique (y : X) {a b : Fin l} (ha : y ∈ V a) (hb : y ∈ V b) : a = b := by
    have hh : Subsingleton {i // y ∈ V i} := (Finite.card_le_one_iff_subsingleton).mp (hV y)
    exact congrArg Subtype.val (@Subsingleton.elim _ hh ⟨a, ha⟩ ⟨b, hb⟩)
  have hcompl : (V j)ᶜ = ⋃ i : {i // i ≠ j}, V i := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hVc y
      refine mem_iUnion.mpr ⟨⟨i, ?_⟩, hi⟩
      rintro rfl
      exact hy hi
    · intro hy hji
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact i.property (hunique y hi hji)
  refine ⟨V j, ⟨?_, hVo j⟩, hxj, ?_⟩
  · apply isOpen_compl_iff.mp
    rw [hcompl]
    exact isOpen_iUnion fun i ↦ hVo i
  · obtain ⟨i, hi⟩ := hr j
    by_cases h0 : i = 0
    · simpa [A, h0] using hi
    · exact False.elim (by simpa [A, h0] using hi hxj)

end Dimension

end MunkresTopology.Chapter08
