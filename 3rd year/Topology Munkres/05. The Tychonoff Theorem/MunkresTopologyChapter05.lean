import Mathlib.Topology.Separation.CompletelyRegular

/-! Munkres, *Topology*, Chapter 5, §§37–38. -/

open Set Filter Topology

namespace MunkresTopology.Chapter05

/-- Every finite subfamily, including the empty subfamily, has nonempty intersection. -/
def HasFiniteIntersectionProperty {X : Type*} (A : Set (Set X)) : Prop :=
  ∀ B ⊆ A, B.Finite → (⋂₀ B).Nonempty

section Tychonoff

variable {X : Type*}

/-- A maximal family with the finite intersection property containing the given family. -/
theorem exists_maximal_fip {A : Set (Set X)} (hA : HasFiniteIntersectionProperty A) :
    ∃ M : Set (Set X), A ⊆ M ∧ HasFiniteIntersectionProperty M ∧
      ∀ N : Set (Set X), M ⊆ N → HasFiniteIntersectionProperty N → N = M := by
  obtain ⟨u, hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty A
    (fun B hB ↦ hA B hB B.finite_toSet)
  have hF (B : Set (Set X)) (hB : B ⊆ u.sets) (hf : B.Finite) : ⋂₀ B ∈ u :=
    (Filter.sInter_mem hf).mpr hB
  refine ⟨u.sets, hu, fun B hB hf ↦ Filter.nonempty_of_mem (hF B hB hf), ?_⟩
  intro N hMN hN
  refine Subset.antisymm (fun s hs ↦ ?_) hMN
  rcases u.mem_or_compl_mem s with h | h
  · exact h
  · obtain ⟨x, hx⟩ := hN {s, sᶜ} (by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hs, hMN h⟩) (finite_singleton _ |>.insert _)
    simp only [sInter_insert, sInter_singleton, mem_inter_iff] at hx
    exact (hx.2 hx.1).elim

theorem maximal_fip_rules {M : Set (Set X)} (hM : HasFiniteIntersectionProperty M)
    (hmax : ∀ N : Set (Set X), M ⊆ N → HasFiniteIntersectionProperty N → N = M) :
    (∀ A ⊆ M, A.Finite → ⋂₀ A ∈ M) ∧
      (∀ s : Set X, (∀ t ∈ M, (s ∩ t).Nonempty) → s ∈ M) := by
  obtain ⟨u, hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty M
    (fun B hB ↦ hM B hB B.finite_toSet)
  have hMu : M = u.sets := (hmax _ hu (fun B hB hfin ↦
    Filter.nonempty_of_mem ((Filter.sInter_mem hfin).mpr hB))).symm
  rw [hMu]
  refine ⟨fun A hA hfin ↦ (Filter.sInter_mem hfin).mpr hA, ?_⟩
  intro s hs
  rcases u.mem_or_compl_mem s with h | h
  · exact h
  · obtain ⟨x, hx, hxc⟩ := hs _ h
    exact (hxc hx).elim

variable {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]

/-- Tychonoff's theorem, including non-Hausdorff factors and arbitrary index sets. -/
theorem tychonoff [∀ i, CompactSpace (Z i)] : CompactSpace (∀ i, Z i) := by
  classical
  refine isCompact_univ_iff.mp (isCompact_iff_ultrafilter_le_nhds'.mpr ?_)
  intro u hu0
  have hcoord (i : ι) : ∃ x : Z i, Tendsto (Function.eval i) u (𝓝 x) := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.ultrafilter_le_nhds' (u.map (Function.eval i)) (by simpa using hu0)
    exact ⟨x, hx⟩
  choose x hx using hcoord
  exact ⟨x, mem_univ _, tendsto_pi_nhds.mpr hx⟩

theorem compact_product_of_compact_sets {A : ∀ i, Set (Z i)}
    (hA : ∀ i, IsCompact (A i)) : IsCompact (univ.pi A) :=
  isCompact_univ_pi hA

theorem closed_fip_in_product [∀ i, CompactSpace (Z i)]
    {A : Set (Set (∀ i, Z i))} (hc : ∀ s ∈ A, IsClosed s)
    (hA : HasFiniteIntersectionProperty A) : (⋂₀ A).Nonempty := by
  let _ : CompactSpace (∀ i, Z i) := tychonoff
  exact CompactSpace.nonempty_sInter hc hA

end Tychonoff

section Compactification

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem closure_compactification [CompactSpace Y] [T2Space Y] {j : X → Y}
    (hj : IsEmbedding j) :
    CompactSpace (closure (range j)) ∧ T2Space (closure (range j)) ∧
      IsDenseEmbedding (fun x ↦ (⟨j x, subset_closure (mem_range_self x)⟩ :
        closure (range j))) := by
  let e : X → closure (range j) := fun x ↦ ⟨j x, subset_closure (mem_range_self x)⟩
  have hei : IsEmbedding e :=
    IsEmbedding.subtypeVal.of_comp_iff.mp hj
  have hd : DenseRange e := by
    apply (denseRange_iff_closure_range).mpr
    rw [(IsEmbedding.subtypeVal (p := fun x ↦ x ∈ closure (range j))).isInducing.closure_eq_preimage_closure_image,
      ← range_comp]
    change (Subtype.val ⁻¹' closure (range j) : Set (closure (range j))) = univ
    ext y
    simp
  exact ⟨isCompact_iff_compactSpace.mp isClosed_closure.isCompact, inferInstance,
    ⟨⟨hei.isInducing, hd⟩, hei.injective⟩⟩

omit [TopologicalSpace X] in
theorem closure_compactification_unique [CompactSpace Y] [T2Space Y]
    {W : Type*} [TopologicalSpace W] [CompactSpace W] {f : X → W}
    (hd : DenseRange f) {j : W → Y} (hj : IsEmbedding j) :
    ∃ e : W ≃ₜ closure (range (j ∘ f)), ∀ x, (e (f x) : Y) = j (f x) := by
  have hr : range j = closure (range (j ∘ f)) := by
    apply Subset.antisymm
    · rw [range_comp]
      exact hj.continuous.range_subset_closure_image_dense hd
    · apply closure_minimal _ (isCompact_range hj.continuous).isClosed
      rintro _ ⟨x, rfl⟩
      exact mem_range_self (f x)
  refine ⟨hj.toHomeomorph.trans (Homeomorph.setCongr hr), ?_⟩
  intro x
  change (hj.toHomeomorph (f x) : Y) = j (f x)
  rfl

omit [TopologicalSpace X] in
theorem dense_extension_unique {W : Type*} [TopologicalSpace W] [T2Space W]
    {j : X → Y} (hd : DenseRange j) {f g : Y → W}
    (hf : Continuous f) (hg : Continuous g) (h : f ∘ j = g ∘ j) : f = g := by
  apply hf.ext_on hd hg
  rintro _ ⟨x, rfl⟩
  exact congrFun h x

theorem stone_cech_compact_hausdorff :
    CompactSpace (StoneCech X) ∧ T2Space (StoneCech X) :=
  ⟨inferInstance, inferInstance⟩

theorem stone_cech_dense_embedding [T35Space X] :
    IsDenseEmbedding (stoneCechUnit : X → StoneCech X) :=
  isDenseEmbedding_stoneCechUnit

theorem stone_cech_embedding_iff :
    IsEmbedding (stoneCechUnit : X → StoneCech X) ↔ T35Space X :=
  t35Space_iff_isEmbedding_stoneCechUnit.symm

theorem stone_cech_unique_extension [CompactSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) :
    ∃! g : StoneCech X → Y, Continuous g ∧ g ∘ stoneCechUnit = f := by
  refine ⟨stoneCechExtend hf, ⟨continuous_stoneCechExtend hf, stoneCechExtend_extends hf⟩, ?_⟩
  intro g hg
  exact stoneCech_hom_ext hg.1 (continuous_stoneCechExtend hf)
    (hg.2.trans (stoneCechExtend_extends hf).symm)

theorem stone_cech_closed_interval_extension {f : X → ℝ} (hf : Continuous f)
    {a b : ℝ} (hb : ∀ x, f x ∈ Icc a b) :
    ∃! g : StoneCech X → ℝ,
      Continuous g ∧ g ∘ stoneCechUnit = f ∧ ∀ y, g y ∈ Icc a b := by
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f₀ : X → Icc a b := fun x ↦ ⟨f x, hb x⟩
  have hf₀ : Continuous f₀ := hf.subtype_mk hb
  let g := stoneCechExtend hf₀
  have hg : Continuous (fun y ↦ (g y : ℝ)) :=
    continuous_subtypeVal.comp (continuous_stoneCechExtend hf₀)
  have he : (fun y ↦ (g y : ℝ)) ∘ stoneCechUnit = f :=
    funext fun x ↦ congrArg Subtype.val (stoneCechExtend_stoneCechUnit hf₀ x)
  exact ⟨_, ⟨hg, he, fun y ↦ (g y).property⟩,
    fun _ hh ↦ stoneCech_hom_ext hh.1 hg (hh.2.1.trans he.symm)⟩

theorem stone_cech_bounded_real_extension {f : X → ℝ} (hf : Continuous f)
    (hb : ∃ a b : ℝ, ∀ x, f x ∈ Icc a b) :
    ∃! g : StoneCech X → ℝ, Continuous g ∧ g ∘ stoneCechUnit = f := by
  obtain ⟨a, b, h⟩ := hb
  obtain ⟨g, hg, _⟩ := stone_cech_closed_interval_extension hf h
  exact ⟨g, ⟨hg.1, hg.2.1⟩, fun _ hk ↦
    stoneCech_hom_ext hk.1 hg.1 (hk.2.trans hg.2.1.symm)⟩

theorem stone_cech_maps_onto [CompactSpace Y] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hd : DenseRange f) :
    Function.Surjective (stoneCechExtend hf) := by
  have hi : range f ⊆ range (stoneCechExtend hf) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨stoneCechUnit x, stoneCechExtend_stoneCechUnit hf x⟩
  have hcl : IsClosed (range (stoneCechExtend hf)) :=
    (isCompact_range (continuous_stoneCechExtend hf)).isClosed
  intro y
  exact closure_minimal hi hcl (hd y)

theorem stone_cech_unique_compactification [CompactSpace Y] [T2Space Y]
    {j : X → Y} (hj : Continuous j) (hd : DenseRange j)
    (hext : ∃ h : Y → StoneCech X, Continuous h ∧ h ∘ j = stoneCechUnit) :
    ∃ e : StoneCech X ≃ₜ Y, ∀ x, e (stoneCechUnit x) = j x := by
  obtain ⟨h, hh, hcomp⟩ := hext
  let g := stoneCechExtend hj
  have hg : Continuous g := continuous_stoneCechExtend hj
  have hjg (x : X) : g (stoneCechUnit x) = j x :=
    stoneCechExtend_stoneCechUnit hj x
  have hhj (x : X) : h (j x) = stoneCechUnit x := congrFun hcomp x
  have hl : h ∘ g = id := by
    apply stoneCech_hom_ext (hh.comp hg) continuous_id
    funext x
    exact (congrArg h (hjg x)).trans (hhj x)
  have hr : g ∘ h = id := by
    apply (hg.comp hh).ext_on hd continuous_id
    rintro _ ⟨x, rfl⟩
    exact (congrArg g (hhj x)).trans (hjg x)
  exact ⟨⟨⟨g, h, congrFun hl, congrFun hr⟩, hg, hh⟩, hjg⟩

/-- Extending every continuous map into the real unit interval suffices to extend maps
into every compact Hausdorff target. -/
theorem compact_target_extension_of_interval_extension [T2Space Y]
    {j : X → Y} (hd : DenseRange j)
    (hext : ∀ f : X → ℝ, Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ∃ g : Y → ℝ, Continuous g ∧ g ∘ j = f)
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {f : X → W} (hf : Continuous f) :
    ∃! g : Y → W, Continuous g ∧ g ∘ j = f := by
  classical
  let I := C(W, Set.Icc (0 : ℝ) 1)
  let e : W → I → ℝ := fun w i ↦ (i w : ℝ)
  have hec : Continuous e := continuous_pi fun i ↦ continuous_subtypeVal.comp i.continuous
  have hei : IsEmbedding e := (hec.isClosedEmbedding (by
    intro a b hab
    by_contra hne
    obtain ⟨u, hu, huv⟩ := separatesPoints_continuous_of_t35Space_Icc hne
    exact huv (Subtype.ext (congrFun hab (⟨u, hu⟩ : I))))).isEmbedding
  have hcoord (i : I) : ∃ g : Y → ℝ, Continuous g ∧ g ∘ j = fun x ↦ e (f x) i :=
    hext _ ((continuous_subtypeVal.comp i.continuous).comp hf) (fun x ↦ (i (f x)).property)
  choose G hG using hcoord
  let F : Y → I → ℝ := fun y i ↦ G i y
  have hFc : Continuous F := continuous_pi fun i ↦ (hG i).1
  have hF (x : X) : F (j x) = e (f x) := funext fun i ↦ congrFun (hG i).2 x
  have hmem (y : Y) : F y ∈ range e := by
    refine closure_minimal ?_ (isCompact_range hec).isClosed
      (hFc.range_subset_closure_image_dense hd (mem_range_self y))
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨f x, (hF x).symm⟩
  let g : Y → W := fun y ↦ hei.toHomeomorph.symm ⟨F y, hmem y⟩
  have hg : Continuous g := hei.toHomeomorph.symm.continuous.comp (hFc.subtype_mk hmem)
  have hgj : g ∘ j = f := by
    funext x
    change hei.toHomeomorph.symm ⟨F (j x), _⟩ = f x
    have hh : (⟨F (j x), hmem (j x)⟩ : range e) = ⟨e (f x), mem_range_self _⟩ :=
      Subtype.ext (hF x)
    rw [hh, hei.toHomeomorph_symm_apply]
  exact ⟨g, ⟨hg, hgj⟩, fun _ hk ↦ dense_extension_unique hd hk.1 hg (hk.2.trans hgj.symm)⟩

theorem stone_cech_characterization [CompactSpace Y] [T2Space Y]
    {j : X → Y} (hj : Continuous j) (hd : DenseRange j)
    (hext : ∀ f : X → ℝ, Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      ∃ g : Y → ℝ, Continuous g ∧ g ∘ j = f) :
    ∃ e : StoneCech X ≃ₜ Y, ∀ x, e (stoneCechUnit x) = j x := by
  obtain ⟨h, hh, _⟩ := compact_target_extension_of_interval_extension hd hext
    (continuous_stoneCechUnit (α := X))
  exact stone_cech_unique_compactification hj hd ⟨h, hh⟩

end Compactification

end MunkresTopology.Chapter05
