import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.T5
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

/-! Selected results from Munkres, *Topology*, Chapter 4, §§30–36. -/

open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace MunkresTopology.Chapter04

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- §30. The countability axioms

theorem first_countable_closure [FirstCountableTopology X] {A : Set X} {x : X} :
    x ∈ closure A ↔ ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x) :=
  mem_closure_iff_seq_limit

theorem first_countable_continuity [FirstCountableTopology X] {f : X → Y} :
    Continuous f ↔ SeqContinuous f :=
  continuous_iff_seqContinuous

theorem second_countable_basis [SecondCountableTopology X] :
    ∃ B : Set (Set X), B.Countable ∧ IsTopologicalBasis B := by
  obtain ⟨B, hc, _, hb⟩ := exists_countable_basis X
  exact ⟨B, hc, hb⟩

theorem second_countable_countable_subcover [SecondCountableTopology X] {ι : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ J : Set ι, J.Countable ∧ ⋃ i ∈ J, U i = univ := by
  rw [← hc]
  exact isOpen_iUnion_countable U hU

theorem second_countable_countable_dense [SecondCountableTopology X] :
    ∃ D : Set X, D.Countable ∧ Dense D :=
  exists_countable_dense X

theorem second_countable_first_countable [SecondCountableTopology X] :
    FirstCountableTopology X :=
  inferInstance

theorem first_countable_subspace [FirstCountableTopology X] (A : Set X) :
    FirstCountableTopology A :=
  inferInstance

theorem second_countable_subspace [SecondCountableTopology X] (A : Set X) :
    SecondCountableTopology A :=
  inferInstance

theorem first_countable_product {ι : Type*} [Countable ι] {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, FirstCountableTopology (Z i)] :
    FirstCountableTopology (∀ i, Z i) :=
  inferInstance

theorem second_countable_product {ι : Type*} [Countable ι] {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, SecondCountableTopology (Z i)] :
    SecondCountableTopology (∀ i, Z i) :=
  inferInstance

-- §31. The separation axioms

theorem regular_shrink [T3Space X] {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U := by
  obtain ⟨V, hV, hxV, hVU⟩ :=
    (isTopologicalBasis_opens (α := X)).exists_closure_subset (hU.mem_nhds hx)
  exact ⟨V, hV, hxV, hVU⟩

theorem normal_shrink [T4Space X] {A U : Set X} (hA : IsClosed A)
    (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ closure V ⊆ U :=
  normal_exists_closure_subset hA hU hAU

theorem hausdorff_subspace [T2Space X] (A : Set X) : T2Space A := inferInstance

theorem hausdorff_product {ι : Type*} {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)] : T2Space (∀ i, Z i) :=
  inferInstance

theorem regular_subspace [T3Space X] (A : Set X) : T3Space A := inferInstance

theorem regular_product {ι : Type*} {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, T3Space (Z i)] : T3Space (∀ i, Z i) :=
  inferInstance

-- §32. Normal spaces

theorem regular_second_countable_normal [T3Space X] [SecondCountableTopology X] :
    T4Space X :=
  inferInstance

theorem compact_hausdorff_normal [CompactSpace X] [T2Space X] : T4Space X := inferInstance

theorem metric_normal (M : Type*) [MetricSpace M] : T4Space M := inferInstance

theorem order_topology_normal (L : Type*) [LinearOrder L] [TopologicalSpace L]
    [OrderTopology L] : T4Space L := inferInstance

theorem normal_closed_subspace [T4Space X] {A : Set X} (hA : IsClosed A) : T4Space A :=
  hA.isClosedEmbedding_subtypeVal.t4Space

-- §33. Urysohn's lemma and complete regularity

theorem urysohn [T4Space X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) :
    ∃ f : C(X, ℝ), EqOn f 0 A ∧ EqOn f 1 B ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
  exists_continuous_zero_one_of_isClosed hA hB hd

theorem urysohn_interval [T4Space X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) {a b : ℝ} (hab : a ≤ b) :
    ∃ f : X → ℝ, Continuous f ∧ EqOn f (fun _ ↦ a) A ∧
      EqOn f (fun _ ↦ b) B ∧ ∀ x, f x ∈ Icc a b := by
  obtain ⟨g, h₀, h₁, hg⟩ := urysohn hA hB hd
  have hba := sub_nonneg.mpr hab
  refine ⟨fun x ↦ a + (b - a) * g x, continuous_const.add (continuous_const.mul g.continuous),
    ?_, ?_, fun x ↦ ?_⟩
  · intro x hx
    have hz : g x = 0 := h₀ hx
    simp [hz]
  · intro x hx
    have ho : g x = 1 := h₁ hx
    simp [ho]
  · have hlo := mul_nonneg hba (hg x).1
    have hhi := mul_le_mul_of_nonneg_left (hg x).2 hba
    constructor <;> linarith

theorem normal_completely_regular [T4Space X] : T35Space X := inferInstance

theorem completely_regular_subspace [T35Space X] (A : Set X) : T35Space A := inferInstance

theorem completely_regular_product {ι : Type*} {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, T35Space (Z i)] : T35Space (∀ i, Z i) :=
  inferInstance

-- §34. Metrization and embeddings into cubes

theorem cube_embedding_of_separating_family [T1Space X] {ι : Type*}
    (f : ι → C(X, I))
    (h : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ i, f i x ≠ 1 ∧ EqOn (f i) 1 Uᶜ) :
    IsEmbedding (fun x i ↦ f i x) := by
  let F : X → ι → I := fun x i ↦ f i x
  have hc : Continuous F := continuous_pi fun i ↦ (f i).continuous
  have hind : IsInducing F := by
    refine isInducing_iff_nhds.mpr fun x ↦ le_antisymm
      (Filter.map_le_iff_le_comap.mp (hc.tendsto x)) ?_
    intro U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨i, hi, hiV⟩ := h x V hVo hxV
    let W : Set (ι → I) := (fun z : ι → I ↦ z i) ⁻¹' ({1}ᶜ)
    have hWo : IsOpen W := isOpen_compl_singleton.preimage (continuous_apply i)
    have hxW : F x ∈ W := hi
    refine mem_comap.mpr ⟨W, hWo.mem_nhds hxW, fun y hy ↦ hVU ?_⟩
    by_contra hyV
    exact hy (hiV hyV)
  exact hind.isEmbedding

theorem completely_regular_cube_embedding [T35Space X] :
    ∃ F : X → C(X, I) → I, IsEmbedding F := by
  refine ⟨fun x f ↦ f x, cube_embedding_of_separating_family id ?_⟩
  intro x U hU hx
  obtain ⟨f, hf, h₀, h₁⟩ :=
    CompletelyRegularSpace.completely_regular x Uᶜ hU.isClosed_compl (by simpa using hx)
  exact ⟨⟨f, hf⟩, by simp [h₀], h₁⟩

theorem second_countable_cube_embedding [T3Space X] [SecondCountableTopology X] :
    ∃ F : X → (ℕ × ℕ) → I, IsEmbedding F := by
  classical
  obtain ⟨B, hB⟩ := exists_seq_basis X
  have hOpen (i : ℕ) : IsOpen (B i) := hB.isOpen (mem_range_self i)
  have hcoord (p : ℕ × ℕ) :
      ∃ f : C(X, I), closure (B p.1) ⊆ B p.2 →
        EqOn f 0 (closure (B p.1)) ∧ EqOn f 1 (B p.2)ᶜ := by
    by_cases hp : closure (B p.1) ⊆ B p.2
    · obtain ⟨g, hg₀, hg₁, hg⟩ := urysohn isClosed_closure (hOpen p.2).isClosed_compl
        (disjoint_compl_right.mono_left hp)
      refine ⟨⟨fun x ↦ ⟨g x, hg x⟩, g.continuous.subtype_mk hg⟩, fun _ ↦ ⟨?_, ?_⟩⟩
      · intro x hx
        exact Subtype.ext (hg₀ hx)
      · intro x hx
        exact Subtype.ext (hg₁ hx)
    · exact ⟨0, fun h ↦ (hp h).elim⟩
  choose f hf using hcoord
  refine ⟨fun x i ↦ f i x, cube_embedding_of_separating_family f ?_⟩
  intro x U hU hx
  obtain ⟨_, ⟨j, rfl⟩, hxj, hjU⟩ := hB.exists_subset_of_mem_open hx hU
  obtain ⟨_, ⟨i, rfl⟩, hxi, hij⟩ := hB.exists_closure_subset ((hOpen j).mem_nhds hxj)
  obtain ⟨h₀, h₁⟩ := hf (i, j) hij
  exact ⟨(i, j), by simp [h₀ (subset_closure hxi)], h₁.mono (compl_subset_compl.mpr hjU)⟩

theorem urysohn_metrization [T3Space X] [SecondCountableTopology X] : MetrizableSpace X :=
  inferInstance

-- §35. The Tietze extension theorem

theorem tietze_real [T4Space X] {A : Set X} (hA : IsClosed A) (f : C(A, ℝ)) :
    ∃ g : C(X, ℝ), g.restrict A = f :=
  f.exists_restrict_eq hA

theorem tietze_closed_interval [T4Space X] {A : Set X} (hA : IsClosed A)
    (f : C(A, ℝ)) {a b : ℝ} (hab : a ≤ b) (hf : ∀ x, f x ∈ Icc a b) :
    ∃ g : C(X, ℝ), (∀ x, g x ∈ Icc a b) ∧ g.restrict A = f :=
  f.exists_restrict_eq_forall_mem_of_closed hf ⟨a, le_rfl, hab⟩ hA

-- §36. Embeddings of compact topological manifolds

theorem finite_partition_of_unity [T4Space X] {ι : Type*} [Finite ι]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ p : PartitionOfUnity ι X univ, p.IsSubordinate U :=
  PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hU
    (locallyFinite_of_finite U) (by rw [hc])

/-- Local continuous injective coordinates suffice. In particular, the hypotheses hold for
a compact Hausdorff topological manifold with charts in real coordinate space. -/
theorem compact_embedding_of_local_real_coordinates [CompactSpace X] [T2Space X] (n : ℕ)
    (hchart : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ f : C(U, Fin n → ℝ), Function.Injective f) :
    ∃ m : ℕ, ∃ F : X → (Fin m → ℝ), IsEmbedding F := by
  classical
  have hlocal (x : X) :
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        ∃ g : C(X, Fin n → ℝ), InjOn g (closure V) := by
    obtain ⟨U, hU, hxU, f, hf⟩ := hchart x
    obtain ⟨V, hV, hxV, hVU⟩ := regular_shrink hU hxU
    let e : closure V → U := fun y ↦ ⟨y, hVU y.property⟩
    have he : Continuous e := continuous_subtypeVal.subtype_mk _
    let g₀ : C(closure V, Fin n → ℝ) := f.comp ⟨e, he⟩
    obtain ⟨g, hg⟩ := g₀.exists_restrict_eq isClosed_closure
    refine ⟨V, hV, hxV, g, fun a ha b hb hab ↦ ?_⟩
    have hga : g a = f (e ⟨a, ha⟩) := DFunLike.congr_fun hg ⟨a, ha⟩
    have hgb : g b = f (e ⟨b, hb⟩) := DFunLike.congr_fun hg ⟨b, hb⟩
    exact congrArg Subtype.val (hf (hga.symm.trans (hab.trans hgb)))
  choose V hV hxV g hg using hlocal
  have hcover : (univ : Set X) ⊆ ⋃ x, V x := fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hV hcover
  have hshrink (x : X) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ i : S, closure W ⊆ V i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS (mem_univ x))
    obtain ⟨hiS, hxi⟩ := mem_iUnion.mp hi
    obtain ⟨W, hW, hxW, hWV⟩ := regular_shrink (hV i) hxi
    exact ⟨W, hW, hxW, ⟨i, hiS⟩, hWV⟩
  choose W hW hxW i hWV using hshrink
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxW x⟩)
  have hmarker (j : T) : ∃ p : C(X, ℝ), EqOn p 0 (closure (W j)) ∧
      EqOn p 1 (V (i j))ᶜ := by
    obtain ⟨p, hp₀, hp₁, _⟩ := urysohn isClosed_closure (hV (i j)).isClosed_compl
      (disjoint_compl_right.mono_left (hWV j))
    exact ⟨p, hp₀, hp₁⟩
  choose p hp₀ hp₁ using hmarker
  let F : X → (T × Option (Fin n)) → ℝ := fun x k ↦
    k.2.elim (p k.1 x) (fun l ↦ g (i k.1) x l)
  have hF : Continuous F := by
    apply continuous_pi
    intro k
    cases hk : k.2 with
    | none => simpa [F, hk] using (p k.1).continuous
    | some l => simpa [F, hk, Function.comp_def] using (continuous_apply l).comp (g (i k.1)).continuous
  have hFinj : Function.Injective F := by
    intro a b hab
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hT (mem_univ a))
    obtain ⟨hjT, haW⟩ := mem_iUnion.mp hj
    let k : T := ⟨j, hjT⟩
    have ha : a ∈ V (i k) := hWV k (subset_closure haW)
    have hm : p k a = p k b := congrFun hab (k, none)
    have hb : b ∈ V (i k) := by
      by_contra h
      have ha₀ : p k a = 0 := hp₀ k (subset_closure haW)
      have hb₁ : p k b = 1 := hp₁ k h
      rw [ha₀, hb₁] at hm
      exact zero_ne_one hm
    apply hg (i k) (subset_closure ha) (subset_closure hb)
    funext l
    exact congrFun hab (k, some l)
  let e := Fintype.equivFin (T × Option (Fin n))
  refine ⟨_, (fun x l ↦ F x (e.symm l)), ?_⟩
  apply Continuous.isClosedEmbedding _ _ |>.isEmbedding
  · exact continuous_pi fun l ↦ (continuous_apply (e.symm l)).comp hF
  · intro a b hab
    apply hFinj
    funext k
    simpa using congrFun hab (e k)

theorem compact_topological_manifold_embedding [CompactSpace X] [T2Space X] (n : ℕ)
    [ChartedSpace (Fin n → ℝ) X] :
    ∃ m > 0, ∃ F : X → (Fin m → ℝ), IsEmbedding F := by
  obtain ⟨m, F, hF⟩ := compact_embedding_of_local_real_coordinates (X := X) n (fun x ↦ by
    let e := chartAt (Fin n → ℝ) x
    refine ⟨e.source, e.open_source, mem_chart_source _ x,
      ⟨fun y ↦ e y, continuousOn_iff_continuous_domRestrict.mp e.continuousOn⟩, ?_⟩
    intro a b hab
    exact Subtype.ext (e.injOn a.property b.property hab))
  refine ⟨m + 1, Nat.succ_pos _, fun x ↦ Fin.lastCases 0 (F x), ?_⟩
  apply Continuous.isClosedEmbedding _ _ |>.isEmbedding
  · apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simpa using (continuous_const : Continuous (fun _ : X ↦ (0 : ℝ)))
    | cast j =>
      simpa [Function.comp_def] using (continuous_apply j).comp hF.continuous
  · intro a b hab
    apply hF.injective
    funext j
    simpa using congrFun hab j.castSucc

end MunkresTopology.Chapter04
