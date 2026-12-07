import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Munkres, Topology, Chapter 2: Topological Spaces and Continuous Functions -/

open Filter Function Set Topology TopologicalSpace
open scoped Topology

namespace MunkresTopology.Chapter02

section Bases

variable {X Y : Type*} [t : TopologicalSpace X] [TopologicalSpace Y]

omit t in
theorem cofinite_open_iff {A : Set (CofiniteTopology X)} :
    IsOpen A ↔ A = ∅ ∨ Aᶜ.Finite :=
  CofiniteTopology.isOpen_iff'

theorem basis_generates_topology {B : Set (Set X)} (hB : IsTopologicalBasis B) :
    t = generateFrom B :=
  hB.eq_generateFrom

theorem open_iff_local_basis {B : Set (Set X)} (hB : IsTopologicalBasis B) (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ V ⊆ U :=
  hB.isOpen_iff

theorem basis_from_open_refinements {B : Set (Set X)}
    (ho : ∀ U ∈ B, IsOpen U)
    (hr : ∀ (x : X) (U : Set X), x ∈ U → IsOpen U → ∃ V ∈ B, x ∈ V ∧ V ⊆ U) :
    IsTopologicalBasis B :=
  isTopologicalBasis_of_isOpen_of_nhds ho hr

/-- The order on Lean topologies puts the finer topology below the coarser topology. -/
theorem finer_iff_basis_refinement (u : TopologicalSpace X) {B C : Set (Set X)}
    (hB : @IsTopologicalBasis X t B) (hC : @IsTopologicalBasis X u C) :
    u ≤ t ↔ ∀ U ∈ B, ∀ x ∈ U, ∃ V ∈ C, x ∈ V ∧ V ⊆ U := by
  constructor
  · intro h U hU x hx
    exact (@IsTopologicalBasis.isOpen_iff X u U C hC).mp
      (h U (@IsTopologicalBasis.isOpen X t U B hB hU)) x hx
  · intro h
    have ht : t = generateFrom B := @IsTopologicalBasis.eq_generateFrom X t B hB
    exact ht ▸ @le_generateFrom X u B
      (fun U hU ↦ (@IsTopologicalBasis.isOpen_iff X u U C hC).mpr (h U hU))

theorem product_rectangle_basis {B : Set (Set X)} {C : Set (Set Y)}
    (hB : IsTopologicalBasis B) (hC : IsTopologicalBasis C) :
    IsTopologicalBasis (image2 (· ×ˢ ·) B C) :=
  hB.prod hC

theorem product_projection_subbasis :
    (inferInstance : TopologicalSpace (X × Y)) =
      generateFrom ((preimage (Prod.fst : X × Y → X) '' {U | IsOpen U}) ∪
        (preimage (Prod.snd : X × Y → Y) '' {V | IsOpen V})) := by
  change induced Prod.fst t ⊓ induced Prod.snd ‹TopologicalSpace Y› = _
  rw [generateFrom_union, ← induced_generateFrom_eq, ← induced_generateFrom_eq]
  exact congrArg₂ (· ⊓ ·)
    (congrArg (induced (Prod.fst : X × Y → X)) (isTopologicalBasis_opens (α := X)).eq_generateFrom)
    (congrArg (induced (Prod.snd : X × Y → Y)) (isTopologicalBasis_opens (α := Y)).eq_generateFrom)

theorem subspace_basis (S : Set X) {B : Set (Set X)} (hB : IsTopologicalBasis B) :
    IsTopologicalBasis (preimage (Subtype.val : S → X) '' B) :=
  isTopologicalBasis_subtype hB (· ∈ S)

theorem open_in_ambient_of_open_subspace {S : Set X} (hS : IsOpen S)
    {U : Set S} (hU : IsOpen U) : IsOpen ((Subtype.val : S → X) '' U) :=
  hS.isOpenMap_subtypeVal U hU

theorem product_of_subspaces (S : Set X) (U : Set Y) :
    Nonempty ((S ×ˢ U : Set (X × Y)) ≃ₜ S × U) :=
  ⟨Homeomorph.Set.prod S U⟩

theorem order_convex_subspace {L : Type*} [TopologicalSpace L] [LinearOrder L]
    [OrderTopology L] (S : Set L) [OrdConnected S] : OrderTopology S :=
  inferInstance

end Bases

section Closure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem closed_sInter (C : Set (Set X)) (hC : ∀ U ∈ C, IsClosed U) :
    IsClosed (⋂₀ C) :=
  isClosed_sInter hC

theorem closed_in_subspace_iff (S : Set X) (A : Set S) :
    IsClosed A ↔ ∃ B : Set X, IsClosed B ∧ (Subtype.val : S → X) ⁻¹' B = A :=
  IsInducing.subtypeVal.isClosed_iff

theorem closed_in_ambient_of_closed_subspace {S : Set X} (hS : IsClosed S)
    {A : Set S} (hA : IsClosed A) : IsClosed ((Subtype.val : S → X) '' A) :=
  hS.isClosedEmbedding_subtypeVal.isClosedMap A hA

theorem closure_in_subspace (S : Set X) (A : Set S) :
    closure A = (Subtype.val : S → X) ⁻¹' closure ((Subtype.val : S → X) '' A) :=
  IsInducing.subtypeVal.closure_eq_preimage_closure_image A

theorem closure_iff_open_neighborhoods (A : Set X) (x : X) :
    x ∈ closure A ↔ ∀ U, IsOpen U → x ∈ U → (U ∩ A).Nonempty :=
  mem_closure_iff

theorem closure_iff_basis_neighborhoods {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (A : Set X) (x : X) :
    x ∈ closure A ↔ ∀ U ∈ B, x ∈ U → (U ∩ A).Nonempty := by
  rw [mem_closure_iff]
  refine ⟨fun h U hU hx ↦ h U (hB.isOpen hU) hx, ?_⟩
  intro h U ho hx
  obtain ⟨V, hV, hxV, hVU⟩ := hB.isOpen_iff.mp ho x hx
  exact (h V hV hxV).mono (inter_subset_inter_left A hVU)

theorem closure_as_union_of_accumulation_points (A : Set X) :
    closure A = A ∪ {x | AccPt x (𝓟 A)} := by
  ext x
  rw [mem_union]
  constructor
  · intro hx
    by_cases hA : x ∈ A
    · exact Or.inl hA
    · right
      refine accPt_iff_nhds.mpr fun U hU ↦ ?_
      obtain ⟨y, hy⟩ := mem_closure_iff_nhds.mp hx U hU
      exact ⟨y, hy, fun he ↦ hA (he ▸ hy.2)⟩
  · rintro (hx | hx)
    · exact subset_closure hx
    · exact mem_closure_iff_nhds.mpr fun U hU ↦
        (accPt_iff_nhds.mp hx U hU).imp fun _ h ↦ h.1

theorem closed_iff_contains_accumulation_points (A : Set X) :
    IsClosed A ↔ ∀ x, AccPt x (𝓟 A) → x ∈ A := by
  rw [← closure_subset_iff_isClosed, closure_as_union_of_accumulation_points, union_subset_iff]
  exact ⟨fun h ↦ fun _ hx ↦ h.2 hx, fun h ↦ ⟨subset_rfl, fun _ hx ↦ h _ hx⟩⟩

theorem finite_sets_closed_in_hausdorff [T2Space X] {A : Set X} (hA : A.Finite) : IsClosed A :=
  hA.isClosed

theorem accumulation_iff_infinite_in_neighborhoods [T1Space X] (A : Set X) (x : X) :
    AccPt x (𝓟 A) ↔ ∀ U ∈ 𝓝 x, (U ∩ A).Infinite := by
  rw [accPt_iff_nhds]
  refine ⟨?_, fun h U hU ↦ ?_⟩
  · intro h U hU hfin
    let F := (U ∩ A) \ {x}
    have hf : F.Finite := hfin.subset sdiff_subset
    have hx : x ∈ Fᶜ := by simp [F]
    obtain ⟨y, hy, hne⟩ := h (U ∩ Fᶜ) (inter_mem hU (hf.isClosed.isOpen_compl.mem_nhds hx))
    exact hy.1.2 ⟨⟨hy.1.1, hy.2⟩, hne⟩
  · have hi := (h U hU).sdiff (finite_singleton x)
    obtain ⟨y, hy⟩ := hi.nonempty
    exact ⟨y, hy.1, hy.2⟩

theorem hausdorff_sequence_limit_unique [T2Space X] {u : ℕ → X} {x y : X}
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto u atTop (𝓝 y)) : x = y :=
  tendsto_nhds_unique hx hy

theorem linear_order_topology_hausdorff (L : Type*) [TopologicalSpace L] [LinearOrder L]
    [OrderTopology L] : T2Space L :=
  inferInstance

end Closure

section Continuity

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem continuous_iff_closure_images (f : X → Y) :
    Continuous f ↔ ∀ A, f '' closure A ⊆ closure (f '' A) :=
  continuous_iff_image_closure_subset_closure_image

theorem continuous_iff_closed_preimages (f : X → Y) :
    Continuous f ↔ ∀ B, IsClosed B → IsClosed (f ⁻¹' B) :=
  continuous_iff_isClosed

theorem continuous_iff_neighborhood_images (f : X → Y) :
    Continuous f ↔ ∀ x, ∀ V ∈ 𝓝 (f x), ∃ U ∈ 𝓝 x, f '' U ⊆ V := by
  rw [continuous_iff_continuousAt]
  constructor
  · intro h x V hV
    exact ⟨f ⁻¹' V, (h x).preimage_mem_nhds hV, image_preimage_subset f V⟩
  · intro h x
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨U, hU, hUV⟩ := h x V hV
    exact mem_of_superset hU (fun y hy ↦ hUV ⟨y, hy, rfl⟩)

theorem continuous_composition {f : X → Y} {g : Y → Z} (hf : Continuous f)
    (hg : Continuous g) : Continuous (g ∘ f) :=
  hg.comp hf

theorem continuous_restriction {f : X → Y} (hf : Continuous f) (A : Set X) :
    Continuous (fun x : A ↦ f x) :=
  hf.comp continuous_subtypeVal

theorem continuous_into_subspace_iff {S : Set Y} (f : X → S) :
    Continuous f ↔ Continuous (fun x ↦ (f x : Y)) :=
  IsInducing.subtypeVal.continuous_iff

theorem closed_pasting {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : A ∪ B = univ) {f : X → Y} (hfA : ContinuousOn f A)
    (hfB : ContinuousOn f B) : Continuous f := by
  rw [← continuousOn_univ, ← hcov]
  exact hfA.union_of_isClosed hfB hA hB

theorem continuous_pair_iff (f : X → Y) (g : X → Z) :
    Continuous (fun x ↦ (f x, g x)) ↔ Continuous f ∧ Continuous g :=
  ⟨fun h ↦ ⟨continuous_fst.comp h, continuous_snd.comp h⟩, fun ⟨hf, hg⟩ ↦ hf.prodMk hg⟩

end Continuity

section Products

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

theorem product_finite_support_basis {B : ∀ i, Set (Set (X i))}
    (hB : ∀ i, IsTopologicalBasis (B i)) :
    IsTopologicalBasis {S : Set (∀ i, X i) | ∃ (U : ∀ i, Set (X i)) (F : Finset ι),
      (∀ i, i ∈ F → U i ∈ B i) ∧ S = (F : Set ι).pi U} :=
  isTopologicalBasis_pi hB

theorem product_closure (A : ∀ i, Set (X i)) :
    closure (univ.pi A) = univ.pi (fun i ↦ closure (A i)) :=
  closure_pi_set univ A

theorem product_hausdorff [∀ i, T2Space (X i)] : T2Space (∀ i, X i) :=
  inferInstance

theorem continuous_into_product_iff {T : Type*} [TopologicalSpace T] (f : T → (∀ i, X i)) :
    Continuous f ↔ ∀ i, Continuous (fun x ↦ f x i) :=
  continuous_pi_iff

end Products

section Metrics

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem epsilon_delta_continuity_at (f : X → Y) (x : X) :
    ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0, ∀ y, dist y x < δ → dist (f y) (f x) < ε :=
  Metric.continuousAt_iff

theorem metric_closure_iff_sequence (A : Set X) (x : X) :
    x ∈ closure A ↔ ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x) :=
  mem_closure_iff_seq_limit

theorem metric_sequential_continuity (f : X → Y) :
    Continuous f ↔ SeqContinuous f :=
  continuous_iff_seqContinuous

theorem real_addition_continuous : Continuous (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
  continuous_fst.add continuous_snd

theorem real_subtraction_continuous : Continuous (fun p : ℝ × ℝ ↦ p.1 - p.2) :=
  continuous_fst.sub continuous_snd

theorem real_multiplication_continuous : Continuous (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
  continuous_fst.mul continuous_snd

theorem real_quotient_continuous_on_nonzero_denominator {T : Type*} [TopologicalSpace T]
    {f g : T → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ContinuousOn (fun x ↦ f x / g x) {x | g x ≠ 0} :=
  hf.continuousOn.div hg.continuousOn (fun _ hx ↦ hx)

theorem uniform_limit_continuous {T : Type*} [TopologicalSpace T] {F : ℕ → T → X} {f : T → X}
    (h : TendstoUniformly F f atTop) (hF : ∀ n, Continuous (F n)) : Continuous f :=
  h.continuous (Eventually.of_forall hF).frequently

theorem euclidean_and_product_homeomorphic (n : ℕ) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ)) :=
  ⟨PiLp.homeomorph 2 _⟩

theorem countable_real_product_metrizable : MetrizableSpace (ℕ → ℝ) :=
  inferInstance

end Metrics

section Quotients

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem quotient_continuity_test {p : X → Y} (hp : IsQuotientMap p) (f : Y → Z) :
    Continuous f ↔ Continuous (f ∘ p) :=
  hp.continuous_iff

theorem quotient_composition_test {p : X → Y} (hp : IsQuotientMap p) (f : Y → Z) :
    IsQuotientMap f ↔ IsQuotientMap (f ∘ p) :=
  ⟨fun hf ↦ hf.comp hp, fun h ↦ h.of_comp_of_isCoinducing hp.isCoinducing⟩

omit [TopologicalSpace Z] in
theorem quotient_descent {p : X → Y} (hp : IsQuotientMap p) (g : X → Z)
    (hg : ∀ x y, p x = p y → g x = g y) :
    ∃! f : Y → Z, f ∘ p = g := by
  classical
  let f := g ∘ surjInv hp.surjective
  have he : f ∘ p = g := by
    funext x
    exact hg _ _ (surjInv_eq hp.surjective (p x))
  exact ⟨f, he, fun h hh ↦ hp.surjective.injective_comp_right (hh.trans he.symm)⟩

theorem quotient_restriction_open_map {p : X → Y} (hp : IsQuotientMap p)
    (ho : IsOpenMap p) (B : Set Y) : IsQuotientMap (B.restrictPreimage p) :=
  (ho.restrictPreimage B).isQuotientMap hp.continuous.restrictPreimage
    (hp.surjective.restrictPreimage B)

theorem quotient_restriction_closed_map {p : X → Y} (hp : IsQuotientMap p)
    (hc : IsClosedMap p) (B : Set Y) : IsQuotientMap (B.restrictPreimage p) :=
  (hc.restrictPreimage B).isQuotientMap hp.continuous.restrictPreimage
    (hp.surjective.restrictPreimage B)

theorem quotient_restriction_open_target {p : X → Y} (hp : IsQuotientMap p)
    {B : Set Y} (hB : IsOpen B) : IsQuotientMap (B.restrictPreimage p) :=
  hp.restrictPreimage_isOpen hB

theorem quotient_restriction_closed_target {p : X → Y} (hp : IsQuotientMap p)
    {B : Set Y} (hB : IsClosed B) : IsQuotientMap (B.restrictPreimage p) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨hp.surjective.restrictPreimage _, fun U ↦ ?_⟩
  rw [hB.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    (hB.preimage hp.continuous).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    image_val_preimage_restrictPreimage, hp.isClosed_preimage]

theorem quotient_by_fibers_homeomorphic {p : X → Y} (hp : IsQuotientMap p) :
    Nonempty (Quotient (Setoid.ker p) ≃ₜ Y) := by
  let f : C(X, Y) := ⟨p, hp.continuous⟩
  exact ⟨Topology.IsQuotientMap.homeomorph (f := f) hp⟩

end Quotients

section Box

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

def boxRectangles : Set (Set (∀ i, X i)) :=
  {W | ∃ U : ∀ i, Set (X i), (∀ i, IsOpen (U i)) ∧ W = univ.pi U}

@[instance_reducible] def boxTopology : TopologicalSpace (∀ i, X i) :=
  generateFrom (boxRectangles (X := X))

theorem box_rectangles_basis : @IsTopologicalBasis (∀ i, X i)
    (boxTopology (X := X)) (boxRectangles (X := X)) := by
  have hU : (univ : Set (∀ i, X i)) ∈ boxRectangles := by
    exact ⟨fun _ ↦ univ, fun _ ↦ isOpen_univ, by simp⟩
  have hin : ∀ ⦃U⦄, U ∈ boxRectangles (X := X) →
      ∀ ⦃V⦄, V ∈ boxRectangles (X := X) → U ∩ V ∈ boxRectangles (X := X) := by
    rintro _ ⟨U, ho, rfl⟩ _ ⟨V, hv, rfl⟩
    refine ⟨fun i ↦ U i ∩ V i, fun i ↦ (ho i).inter (hv i), ?_⟩
    ext x
    simp only [mem_inter_iff, mem_univ_pi]
    exact forall_and.symm
  simpa only [insert_eq_of_mem hU] using
    (@isTopologicalBasis_of_subbasis_of_inter _ (boxTopology (X := X)) _ rfl hin)

theorem box_finer_than_product :
    boxTopology (X := X) ≤ (inferInstance : TopologicalSpace (∀ i, X i)) := by
  let t := boxTopology (X := X)
  have h (i : ι) : @Continuous (∀ i, X i) (X i) t _ (fun x ↦ x i) := by
    refine continuous_def.mpr fun V hV ↦ ?_
    classical
    let U (j : ι) : Set (X j) := if h : j = i then h ▸ V else univ
    have ho (j : ι) : IsOpen (U j) := by
      by_cases h : j = i
      · subst j; simpa [U] using hV
      · simp [U, h]
    apply box_rectangles_basis.isOpen
    refine ⟨U, ho, ?_⟩
    ext x
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst j; simpa [U] using hx
      · simp [U, hj]
    · intro hx
      simpa [U] using hx i
  simpa only [induced_fun_id] using continuous_iff_le_induced.mp (continuous_pi_iff.mpr h)

theorem finite_box_eq_product [Finite ι] :
    boxTopology (X := X) = (inferInstance : TopologicalSpace (∀ i, X i)) := by
  refine le_antisymm box_finer_than_product ?_
  apply le_generateFrom
  rintro _ ⟨U, hU, rfl⟩
  exact isOpen_set_pi finite_univ (fun i _ ↦ hU i)

theorem box_product_closure (A : ∀ i, Set (X i)) :
    @closure _ (boxTopology (X := X)) (univ.pi A) = univ.pi (fun i ↦ closure (A i)) := by
  let t := boxTopology (X := X)
  ext x
  change x ∈ @closure _ t (univ.pi A) ↔ x ∈ univ.pi (fun i ↦ closure (A i))
  constructor
  · intro hx
    rw [← product_closure A]
    exact closure.mono box_finer_than_product hx
  · intro hx
    apply @mem_closure_iff _ t _ _ |>.mpr
    intro O hO hxO
    obtain ⟨W, ⟨U, hU, rfl⟩, hxU, hWO⟩ :=
      box_rectangles_basis.isOpen_iff.mp hO x hxO
    have hi (i : ι) : (U i ∩ A i).Nonempty :=
      mem_closure_iff.mp (mem_univ_pi.mp hx i) (U i) (hU i) (mem_univ_pi.mp hxU i)
    choose y hy using hi
    exact ⟨y, hWO (mem_univ_pi.mpr fun i ↦ (hy i).1), mem_univ_pi.mpr fun i ↦ (hy i).2⟩

end Box


/-- Section 20's standard bounded metric, with the original topology. -/
@[instance_reducible] def standardBoundedMetric (X : Type*) [MetricSpace X] : MetricSpace X := by
  apply MetricSpace.ofDistTopology (fun x y : X ↦ min (dist x y) 1)
  · intro x; simp
  · intro x y; rw [dist_comm]
  · intro x y z
    by_cases hxy : dist x y ≤ 1
    · by_cases hyz : dist y z ≤ 1
      · simpa only [min_eq_left hxy, min_eq_left hyz] using
          (min_le_left (dist x z) 1).trans (dist_triangle x y z)
      · rw [min_eq_right (le_of_not_ge hyz), min_eq_left hxy]
        exact (min_le_right _ _).trans (by linarith [dist_nonneg (x := x) (y := y)])
    · rw [min_eq_right (le_of_not_ge hxy)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min dist_nonneg zero_le_one))
  · intro A
    rw [Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨ε, hε, hb⟩ := h x hx
      refine ⟨min ε 1, lt_min hε zero_lt_one, fun y hy ↦ hb ?_⟩
      rw [Metric.mem_ball, dist_comm]
      rcases min_lt_iff.mp hy with hd | hd
      · exact hd.trans_le (min_le_left _ _)
      · exact (not_lt_of_ge (min_le_right _ _) hd).elim
    · intro h x hx
      obtain ⟨ε, hε, hb⟩ := h x hx
      exact ⟨ε, hε, fun y hy ↦ hb y ((min_le_left _ _).trans_lt (by simpa [Metric.mem_ball, dist_comm] using hy))⟩
  · intro x y h
    rcases le_total (dist x y) 1 with hxy | hxy
    · exact dist_eq_zero.mp (by simpa only [min_eq_left hxy] using h)
    · simp only [min_eq_right hxy, one_ne_zero] at h

theorem standard_bounded_metric_distance (X : Type*) [MetricSpace X] (x y : X) :
    @dist X (standardBoundedMetric X).toDist x y = min (dist x y) 1 :=
  rfl


/-- Section 20.5's supremum metric, with coordinate n corresponding to book coordinate n+1. -/
noncomputable def weightedProductDist (x y : ℕ → ℝ) : ℝ :=
  ⨆ n : ℕ, min (dist (x n) (y n)) 1 / ((n : ℝ) + 1)

private theorem weighted_term_bounded (x y : ℕ → ℝ) :
    BddAbove (range fun n : ℕ ↦ min (dist (x n) (y n)) 1 / ((n : ℝ) + 1)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  apply (div_le_iff₀ (by positivity)).mpr
  exact (min_le_right _ _).trans (by simp)

theorem weighted_product_coordinate_le (x y : ℕ → ℝ) (n : ℕ) :
    min (dist (x n) (y n)) 1 / ((n : ℝ) + 1) ≤ weightedProductDist x y :=
  le_ciSup (weighted_term_bounded x y) n

@[instance_reducible] noncomputable def weightedProductMetric : MetricSpace (ℕ → ℝ) where
  dist := weightedProductDist
  dist_self x := by simp [weightedProductDist]
  dist_comm x y := by simp [weightedProductDist, dist_comm]
  dist_triangle x y z := by
    apply ciSup_le
    intro n
    have h : min (dist (x n) (z n)) 1 ≤ min (dist (x n) (y n)) 1 + min (dist (y n) (z n)) 1 :=
      @dist_triangle ℝ (standardBoundedMetric ℝ).toPseudoMetricSpace (x n) (y n) (z n)
    exact ((div_le_div_iff_of_pos_right (by positivity : 0 < (n : ℝ) + 1)).mpr h).trans
      (by
        rw [add_div]
        exact add_le_add (weighted_product_coordinate_le x y n) (weighted_product_coordinate_le y z n))
  eq_of_dist_eq_zero := by
    intro x y h
    funext n
    have hp := weighted_product_coordinate_le x y n
    rw [h, div_le_iff₀ (by positivity), zero_mul] at hp
    exact dist_eq_zero.mp ((min_le_iff.mp hp).resolve_right (by norm_num) |>.antisymm dist_nonneg)

theorem weighted_product_metric_topology :
    weightedProductMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℕ → ℝ)) := by
  let t : TopologicalSpace (ℕ → ℝ) := Pi.topologicalSpace
  let _ : MetricSpace (ℕ → ℝ) := weightedProductMetric
  refine le_antisymm ?_ ?_
  · have hc (i : ℕ) : @Continuous (ℕ → ℝ) ℝ
        weightedProductMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (fun x ↦ x i) := by
      apply (@continuous_iff_continuousAt _ _ weightedProductMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _).mpr
      intro x
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      refine ⟨min ε 1 / ((i : ℝ) + 1), by positivity, fun y hy ↦ ?_⟩
      have h := (weighted_product_coordinate_le y x i).trans_lt hy
      have hh := (div_lt_div_iff_of_pos_right (by positivity : 0 < (i : ℝ) + 1)).mp h
      rcases min_lt_iff.mp hh with hh | hh
      · exact hh.trans_le (min_le_left _ _)
      · exact (not_lt_of_ge (min_le_right _ _) hh).elim
    have ht : @Continuous _ _ weightedProductMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace t id :=
      (@continuous_pi_iff _ ℕ (fun _ ↦ ℝ) weightedProductMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ id).mpr hc
    exact (continuous_iff_le_induced.mp ht).trans_eq induced_id
  · intro U hU
    refine @isOpen_iff_mem_nhds _ t U |>.mpr ?_
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    let V := (Finset.range N : Set ℕ).pi (fun i ↦ Metric.ball (x i) (ε / 2))
    have ho : IsOpen[t] V := isOpen_set_pi (Finset.finite_toSet _) (fun _ _ ↦ Metric.isOpen_ball)
    have hxV : x ∈ V := fun _ _ ↦ Metric.mem_ball_self (by positivity)
    refine mem_of_superset (ho.mem_nhds hxV) fun y hy ↦ hball ?_
    apply Metric.mem_ball.mpr
    change weightedProductDist y x < ε
    refine lt_of_le_of_lt (b := ε / 2) (ciSup_le fun i ↦ ?_) (by linarith)
    apply (div_le_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mpr
    by_cases hi : i < N
    · have hd : dist (y i) (x i) < ε / 2 := Metric.mem_ball.mp (hy i (Finset.mem_range.mpr hi))
      have hprod : ε / 2 ≤ ε / 2 * ((i : ℝ) + 1) := by nlinarith
      exact ((min_le_left _ _).trans hd.le).trans hprod
    · have hni : (N : ℝ) ≤ i := by exact_mod_cast le_of_not_gt hi
      have hh : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      exact (min_le_right _ _).trans (by nlinarith)


section UniformComparison

open scoped UniformConvergence

@[instance_reducible] def uniformRealSequenceTopology : TopologicalSpace (ℕ → ℝ) :=
  induced (UniformFun.ofFun : (ℕ → ℝ) → (ℕ →ᵤ ℝ)) inferInstance

private theorem uniform_sequence_tendsto_iff {u : ℕ → ℕ → ℝ} {x : ℕ → ℝ} :
    Tendsto u atTop (@nhds _ uniformRealSequenceTopology x) ↔ TendstoUniformly u x atTop := by
  unfold uniformRealSequenceTopology
  rw [nhds_induced]
  change map u atTop ≤ comap _ _ ↔ _
  rw [← map_le_iff_le_comap, map_map]
  exact UniformFun.tendsto_iff_tendstoUniformly

local notation "boxReal" => (boxTopology (X := fun _ : ℕ ↦ ℝ))

theorem box_finer_than_uniform_sequences :
    boxTopology (X := fun _ : ℕ ↦ ℝ) ≤ uniformRealSequenceTopology := by
  apply continuous_iff_le_induced.mp
  apply (@continuous_iff_continuousAt _ _ boxReal _ _).mpr
  intro x
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨ε, hε, he⟩ := (UniformFun.hasBasis_nhds_of_basis ℕ ℝ
    (UniformFun.ofFun x) Metric.uniformity_basis_dist).mem_iff.mp hV
  let W := univ.pi (fun i ↦ Metric.ball (x i) ε)
  have ho : IsOpen[boxTopology (X := fun _ : ℕ ↦ ℝ)] W :=
    @IsTopologicalBasis.isOpen _ boxReal W _ box_rectangles_basis
      ⟨_, fun _ ↦ Metric.isOpen_ball, rfl⟩
  have hx : x ∈ W := mem_univ_pi.mpr fun _ ↦ Metric.mem_ball_self hε
  refine mem_of_superset (@IsOpen.mem_nhds _ boxReal _ _ ho hx) fun y hy ↦ he ?_
  intro i
  exact (dist_comm _ _).trans_lt (Metric.mem_ball.mp (mem_univ_pi.mp hy i))

theorem uniform_finer_than_product_sequences :
    uniformRealSequenceTopology ≤ (inferInstance : TopologicalSpace (ℕ → ℝ)) := by
  have hc (i : ℕ) : @Continuous (ℕ → ℝ) ℝ uniformRealSequenceTopology _ (fun x ↦ x i) := by
    have he : Continuous (fun f : ℕ →ᵤ ℝ ↦ UniformFun.toFun f i) :=
      (UniformFun.uniformContinuous_eval ℝ i).continuous
    have hu : @Continuous (ℕ → ℝ) (ℕ →ᵤ ℝ) uniformRealSequenceTopology _ UniformFun.ofFun :=
      continuous_induced_dom
    have hcomp := @Continuous.comp _ _ _ uniformRealSequenceTopology _ _ _ _ he hu
    change @Continuous (ℕ → ℝ) ℝ uniformRealSequenceTopology _ (fun x ↦ x i) at hcomp
    exact hcomp
  have h : @Continuous _ _ uniformRealSequenceTopology
      (inferInstance : TopologicalSpace (ℕ → ℝ)) id :=
    (@continuous_pi_iff _ ℕ (fun _ ↦ ℝ) uniformRealSequenceTopology _ id).mpr hc
  exact (continuous_iff_le_induced.mp h).trans_eq (@induced_id _ Pi.topologicalSpace)

theorem uniform_strictly_finer_than_product_sequences :
    uniformRealSequenceTopology < (inferInstance : TopologicalSpace (ℕ → ℝ)) := by
  classical
  refine lt_of_le_not_ge uniform_finer_than_product_sequences ?_
  intro h
  let u (n i : ℕ) : ℝ := if i = n then 1 else 0
  let z : ℕ → ℝ := fun _ ↦ 0
  have ht : Tendsto u atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [u, z, hn.ne]
  have hu := uniform_sequence_tendsto_iff.mp (ht.mono_right (nhds_mono h))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one).exists
  simpa [u, z, Real.dist_eq] using hn n

theorem box_strictly_finer_than_uniform_sequences :
    boxTopology (X := fun _ : ℕ ↦ ℝ) < uniformRealSequenceTopology := by
  refine lt_of_le_not_ge box_finer_than_uniform_sequences ?_
  intro h
  let u (n _ : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let z : ℕ → ℝ := fun _ ↦ 0
  have ht : TendstoUniformly u z atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hε)] with n hn i
    simpa [u, z, Metric.mem_ball, dist_comm] using hn
  have hb := (uniform_sequence_tendsto_iff.mpr ht).mono_right (nhds_mono h)
  let W : Set (ℕ → ℝ) := univ.pi (fun i ↦ Metric.ball (0 : ℝ) (1 / ((i : ℝ) + 1)))
  have ho : IsOpen[boxTopology (X := fun _ : ℕ ↦ ℝ)] W :=
    @IsTopologicalBasis.isOpen _ boxReal W _ box_rectangles_basis
      ⟨_, fun _ ↦ Metric.isOpen_ball, rfl⟩
  have hz : z ∈ W := mem_univ_pi.mpr fun i ↦ Metric.mem_ball_self (by positivity)
  obtain ⟨n, hn⟩ := (hb.eventually (@IsOpen.mem_nhds _ boxReal _ _ ho hz)).exists
  have hh := mem_univ_pi.mp hn n
  have hpos : 0 ≤ (n : ℝ) + 1 := by positivity
  simp [u, abs_of_nonneg hpos] at hh

end UniformComparison
end MunkresTopology.Chapter02
