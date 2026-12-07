import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Munkres, Topology, Chapter 3

Selected definitions and theorems from §§23–29, using Mathlib's topology API.
-/

open Set Filter Topology

namespace MunkresTopology.Chapter03

section Connectedness

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- §23. Connected spaces

theorem no_separation_iff_trivial_clopen :
    PreconnectedSpace X ↔ ∀ A : Set X, IsClopen A → A = ∅ ∨ A = univ :=
  preconnectedSpace_iff_clopen

theorem connected_union_with_common_point {ι : Type*} [Nonempty ι]
    {A : ι → Set X} {x : X} (hx : ∀ i, x ∈ A i) (hA : ∀ i, IsConnected (A i)) :
    IsConnected (⋃ i, A i) := by
  refine ⟨⟨x, mem_iUnion.mpr ⟨Classical.choice inferInstance, hx _⟩⟩, ?_⟩
  exact isPreconnected_iUnion ⟨x, mem_iInter.mpr hx⟩ (fun i ↦ (hA i).isPreconnected)

theorem connected_between_and_closure {A B : Set X} (hA : IsConnected A)
    (hAB : A ⊆ B) (hBA : B ⊆ closure A) : IsConnected B :=
  ⟨hA.nonempty.mono hAB, hA.isPreconnected.subset_closure hAB hBA⟩

theorem continuous_image_connected {A : Set X} {f : X → Y}
    (hA : IsConnected A) (hf : ContinuousOn f A) : IsConnected (f '' A) :=
  hA.image f hf

theorem connected_product {A : Set X} {B : Set Y}
    (hA : IsConnected A) (hB : IsConnected B) : IsConnected (A ×ˢ B) :=
  hA.prod hB

theorem connected_product_family {ι : Type*} {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] {A : ∀ i, Set (Z i)}
    (hA : ∀ i, IsConnected (A i)) : IsConnected (univ.pi A) :=
  isConnected_univ_pi.mpr hA

-- §24. Connected subspaces of the real line and paths

theorem linear_continuum_preconnected_iff_ordConnected {L : Type*}
    [ConditionallyCompleteLinearOrder L] [DenselyOrdered L] [TopologicalSpace L]
    [OrderTopology L] {A : Set L} : IsPreconnected A ↔ OrdConnected A :=
  isPreconnected_iff_ordConnected

theorem closed_real_interval_connected {a b : ℝ} (h : a ≤ b) :
    IsConnected (Icc a b) :=
  isConnected_Icc h

theorem intermediate_value_of_connected {L : Type*} [LinearOrder L] [TopologicalSpace L]
    [OrderTopology L] {A : Set X} {f : X → L} {a b : X} {v : L}
    (hA : IsConnected A) (hf : ContinuousOn f A) (ha : a ∈ A) (hb : b ∈ A)
    (hav : f a ≤ v) (hvb : v ≤ f b) : ∃ x ∈ A, f x = v :=
  hA.isPreconnected.intermediate_value ha hb hf ⟨hav, hvb⟩

theorem path_connected_implies_connected {A : Set X} (h : IsPathConnected A) :
    IsConnected A :=
  h.isConnected

-- §25. Components and local connectedness

theorem connected_component_maximal {x : X} {A : Set X}
    (hA : IsConnected A) (hx : x ∈ A) : A ⊆ connectedComponent x :=
  hA.subset_connectedComponent hx

theorem connected_component_closed_connected (x : X) :
    IsClosed (connectedComponent x) ∧ IsConnected (connectedComponent x) :=
  ⟨isClosed_connectedComponent, isConnected_connectedComponent⟩

theorem path_component_maximal {x : X} {A : Set X}
    (hA : IsPathConnected A) (hx : x ∈ A) : A ⊆ pathComponent x :=
  hA.subset_pathComponent hx

theorem path_component_path_connected (x : X) : IsPathConnected (pathComponent x) :=
  isPathConnected_pathComponent

theorem path_component_in_connected_component (x : X) :
    pathComponent x ⊆ connectedComponent x :=
  pathComponent_subset_component x

theorem locally_connected_iff_open_components :
    LocallyConnectedSpace X ↔
      ∀ (U : Set X), IsOpen U → ∀ x ∈ U, IsOpen (connectedComponentIn U x) :=
  locallyConnectedSpace_iff_connectedComponentIn_open

theorem locally_path_connected_iff_open_path_components :
    LocallyPathConnectedSpace X ↔
      ∀ (x : X) (U : Set X), IsOpen U → IsOpen (pathComponentIn U x) :=
  locallyPathConnectedSpace_iff_isOpen_pathComponentIn

theorem locally_path_connected_components_agree [LocallyPathConnectedSpace X] (x : X) :
    pathComponent x = connectedComponent x :=
  pathComponent_eq_connectedComponent x

theorem open_connected_iff_path_connected [LocallyPathConnectedSpace X] {U : Set X}
    (hU : IsOpen U) : IsConnected U ↔ IsPathConnected U :=
  hU.isConnected_iff_isPathConnected

end Connectedness

section Compactness

universe u

variable {X : Type u} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- §26. Compact spaces

theorem compact_iff_open_subcover {K : Set X} :
    IsCompact K ↔ ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) →
      K ⊆ ⋃ i, U i → ∃ T : Finset ι, K ⊆ ⋃ i ∈ T, U i :=
  isCompact_iff_finite_subcover

theorem compact_iff_closed_finite_intersection_property {K : Set X} :
    IsCompact K ↔ ∀ {ι : Type u} (F : ι → Set X), (∀ i, IsClosed (F i)) →
      (∀ T : Finset ι, (K ∩ ⋂ i ∈ T, F i).Nonempty) →
      (K ∩ ⋂ i, F i).Nonempty := by
  classical
  rw [isCompact_iff_finite_subfamily_closed]
  simp only [← Set.not_disjoint_iff_nonempty_inter]
  constructor
  · intro h ι F hF hfinite
    exact fun hall ↦ let ⟨T, hT⟩ := h F hF hall; hfinite T hT
  · intro h ι F hF hall
    by_contra hfinite
    exact h F hF (fun T hd ↦ hfinite ⟨T, hd⟩) hall

theorem closed_subspace_compact [CompactSpace X] {K : Set X} (hK : IsClosed K) :
    IsCompact K :=
  hK.isCompact

theorem compact_subspace_closed [T2Space X] {K : Set X} (hK : IsCompact K) :
    IsClosed K :=
  hK.isClosed

theorem separate_point_from_compact [T2Space X] {K : Set X} {x : X}
    (hK : IsCompact K) (hx : x ∉ K) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ x ∈ V ∧ Disjoint U V :=
  hK.separation_of_notMem hx

theorem continuous_image_compact {K : Set X} {f : X → Y}
    (hK : IsCompact K) (hf : ContinuousOn f K) : IsCompact (f '' K) :=
  hK.image_of_continuousOn hf

theorem compact_to_hausdorff_embedding [CompactSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hi : Function.Injective f) : IsClosedEmbedding f :=
  Continuous.isClosedEmbedding hf hi

/-- A continuous bijection from a compact space to a Hausdorff space. -/
noncomputable def compact_to_hausdorff_homeomorph [CompactSpace X] [T2Space Y]
    (f : X ≃ Y) (hf : Continuous f) : X ≃ₜ Y :=
  hf.homeoOfEquivCompactToT2

theorem compact_product {K : Set X} {L : Set Y}
    (hK : IsCompact K) (hL : IsCompact L) : IsCompact (K ×ˢ L) :=
  hK.prod hL

theorem tube_lemma {K : Set Y} {W : Set (X × Y)} {x : X}
    (hK : IsCompact K) (hW : IsOpen W) (ht : {x} ×ˢ K ⊆ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ×ˢ K ⊆ W := by
  obtain ⟨U, V, hU, _, hx, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW ht
  exact ⟨U, hU, hx (mem_singleton x), (prod_mono_right hV).trans hUV⟩

theorem nested_compact_intersection [T2Space X] {K : ℕ → Set X}
    (hK : ∀ n, IsCompact (K n)) (hne : ∀ n, (K n).Nonempty)
    (hmono : Antitone K) : (⋂ n, K n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n ↦ hmono (Nat.le_succ n)) hne (hK 0) (fun n ↦ (hK n).isClosed)

-- §27. Compact subspaces of ordered spaces and of Euclidean space

theorem real_interval_compact (a b : ℝ) : IsCompact (Icc a b) :=
  isCompact_Icc

theorem euclidean_heine_borel {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsCompact K ↔ IsClosed K ∧ Bornology.IsBounded K :=
  Metric.isCompact_iff_isClosed_bounded

theorem extreme_value {L : Type*} [LinearOrder L] [TopologicalSpace L] [OrderTopology L]
    {K : Set X} {f : X → L} (hK : IsCompact K) (hne : K.Nonempty)
    (hf : ContinuousOn f K) :
    ∃ a ∈ K, ∃ b ∈ K, ∀ x ∈ K, f a ≤ f x ∧ f x ≤ f b := by
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hf
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne hf
  exact ⟨a, ha, b, hb, fun _ hx ↦ ⟨hmin hx, hmax hx⟩⟩

-- §28. Limit point compactness

theorem infinite_subset_has_limit_point [CompactSpace X] {A : Set X}
    (hA : A.Infinite) : ∃ x, AccPt x (𝓟 A) :=
  hA.exists_accPt_principal

-- §29. Local compactness

theorem compact_neighborhood_inside_open [LocallyCompactSpace X] {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧ K ⊆ U :=
  exists_compact_subset hU hx

theorem one_point_compactification [LocallyCompactSpace X] [T2Space X] [NoncompactSpace X] :
    CompactSpace (OnePoint X) ∧ T2Space (OnePoint X) ∧
      IsOpenEmbedding ((↑) : X → OnePoint X) ∧ DenseRange ((↑) : X → OnePoint X) :=
  ⟨inferInstance, inferInstance, OnePoint.isOpenEmbedding_coe, OnePoint.denseRange_coe⟩

theorem one_point_extension [LocallyCompactSpace X] [T2Space X] :
    CompactSpace (OnePoint X) ∧ T2Space (OnePoint X) ∧
      IsOpenEmbedding ((↑) : X → OnePoint X) ∧
      range ((↑) : X → OnePoint X) = {(OnePoint.infty : OnePoint X)}ᶜ :=
  ⟨inferInstance, inferInstance, OnePoint.isOpenEmbedding_coe, OnePoint.compl_infty.symm⟩

theorem one_point_extension_unique [CompactSpace Y] [T2Space Y] (p : Y)
    (f : X → Y) (hf : IsEmbedding f) (hr : range f = {p}ᶜ) :
    ∃ e : OnePoint X ≃ₜ Y, (∀ x : X, e ↑x = f x) ∧ e OnePoint.infty = p :=
  ⟨OnePoint.equivOfIsEmbeddingOfRangeEq p f hf hr,
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe p f hf hr,
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty p f hf hr⟩

end Compactness

section MetricCompactness

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem lebesgue_number [CompactSpace X] {ι : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ δ > 0, ∀ A : Set X, A.Nonempty → Metric.diam A ≤ δ → ∃ i, A ⊆ U i :=
  CompactSpace.lebesgue_number_lemma U hU hc

theorem compact_uniform_continuity [CompactSpace X] {f : X → Y}
    (hf : Continuous f) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous hf

theorem metric_compact_iff_sequentially_compact {K : Set X} :
    IsCompact K ↔ IsSeqCompact K :=
  isCompact_iff_isSeqCompact

theorem metric_compact_iff_limit_point_compact {K : Set X} :
    IsCompact K ↔ ∀ A ⊆ K, A.Infinite → ∃ x ∈ K, AccPt x (𝓟 A) :=
  isCompact_iff_isSeqCompact.trans
    (isCountablyCompact_iff_isSeqCompact.symm.trans
      isCountablyCompact_iff_infinite_subset_has_accPt)

end MetricCompactness

end MunkresTopology.Chapter03
