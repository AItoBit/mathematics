import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Homotopy.Lifting

/-! Selected results from Munkres, *Topology*, Chapter 13. -/

open Set Topology Function
open scoped Pointwise
open FundamentalGroup

namespace MunkresTopology.Chapter13

variable {X A E E' : Type*} [TopologicalSpace X] [TopologicalSpace A]
  [TopologicalSpace E] [TopologicalSpace E']

section Lifting

theorem lifts_agree_from_one_point [PreconnectedSpace A] {p : E → X}
    (hp : IsCoveringMap p) (f g : C(A, E))
    (h : p ∘ f = p ∘ g) (a : A) (ha : f a = g a) : f = g :=
  DFunLike.coe_injective (hp.eq_of_comp_eq f.continuous g.continuous h a ha)

theorem induced_range_le_of_lift {p : E → X} (hp : IsCoveringMap p)
    {f : C(A, X)} {a : A} {e : E} (he : p e = f a)
    (F : C(A, E)) (hFa : F a = e) (hF : p ∘ F = f) :
    (map f a).range ≤ (mapOfEq ⟨p, hp.continuous⟩ he).range := by
  have hcomp : (⟨p, hp.continuous⟩ : C(E, X)).comp F = f := DFunLike.coe_injective hF
  subst e
  subst f
  rintro _ ⟨γ, rfl⟩
  refine ⟨map F a γ, ?_⟩
  apply CategoryTheory.End.ext
  rw [mapOfEq_apply]
  change ((γ.toPath.map F).map ⟨p, hp.continuous⟩).cast rfl rfl =
    γ.toPath.map ((⟨p, hp.continuous⟩ : C(E, X)).comp F)
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp]

theorem lifting_criterion [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} (hp : IsCoveringMap p) {f : C(A, X)} {a : A} {e : E} (he : p e = f a) :
    (∃! F : C(A, E), F a = e ∧ p ∘ F = f) ↔
      (map f a).range ≤ (mapOfEq ⟨p, hp.continuous⟩ he).range := by
  refine ⟨fun ⟨F, hF, _⟩ ↦ induced_range_le_of_lift hp he F hF.1 hF.2, ?_⟩
  exact hp.existsUnique_continuousMap_lifts_of_range_le he

theorem simply_connected_lift [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} (hp : IsCoveringMap p) (f : C(A, X)) (a : A) (e : E)
    (he : p e = f a) : ∃! F : C(A, E), F a = e ∧ p ∘ F = f :=
  hp.existsUnique_continuousMap_lifts f a e he

theorem covering_induces_injection {p : E → X} (hp : IsCoveringMap p) (e : E) :
    Injective (map ⟨p, hp.continuous⟩ e) := by
  intro a b h
  apply CategoryTheory.End.ext
  exact hp.injective_path_homotopic_map e e (congrArg CategoryTheory.End.asHom h)

set_option backward.isDefEq.respectTransparency.types false in
theorem monodromy_fixed_iff_induced_range {p : E → X} (hp : IsCoveringMap p)
    {x : X} (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    hp.monodromy γ.toPath e = e ↔ γ ∈ (mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  constructor
  · intro h
    refine ⟨.of ((hp.liftPathQuotient γ.toPath e).cast rfl (congrArg Subtype.val h.symm)), ?_⟩
    rw [mapOfEq_apply, Path.Homotopic.Quotient.map_cast, IsCoveringMap.map_liftPathQuotient]
    aesop
  · rintro ⟨a, rfl⟩
    refine hp.monodromy_eq_of_map_eq a.toPath ?_
    rw [mapOfEq_apply]
    change a.toPath.map ⟨p, hp.continuous⟩ =
      ((a.toPath.map ⟨p, hp.continuous⟩).cast e.property.symm e.property.symm).cast
        e.property e.property
    exact ((Path.Homotopic.Quotient.cast_cast _ e.property.symm e.property.symm
      e.property e.property).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

end Lifting

section Classification

variable {p : E → X} {q : E' → X}

/-- Two pointed covering maps with inclusion of the associated subgroups admit a unique
pointed continuous map over the base. -/
theorem pointed_cover_map [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} {a : E} {b : E'} (ha : p a = x) (hb : q b = x)
    (h : (mapOfEq ⟨p, hp.continuous⟩ ha).range ≤
      (mapOfEq ⟨q, hq.continuous⟩ hb).range) :
    ∃! k : C(E, E'), k a = b ∧ q ∘ k = p := by
  subst x
  apply hq.existsUnique_continuousMap_lifts_of_range_le (f := ⟨p, hp.continuous⟩) hb
  refine le_trans ?_ h
  intro z hz
  obtain ⟨γ, rfl⟩ := hz
  exact ⟨γ, by
    rw [mapOfEq_apply]
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.cast_rfl_rfl _⟩

private theorem covering_homeomorph_of_mutual_maps [PathConnectedSpace E] [PathConnectedSpace E']
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (a : E) (b : E')
    (f : C(E, E')) (g : C(E', E))
    (hf : f a = b ∧ q ∘ f = p) (hg : g b = a ∧ p ∘ g = q) :
    ∃ h : E ≃ₜ E', h a = b ∧ q ∘ h = p := by
  have hl : g.comp f = ContinuousMap.id E :=
    lifts_agree_from_one_point hp _ _
      (by ext x; exact (congrFun hg.2 (f x)).trans (congrFun hf.2 x)) a
      (by change g (f a) = a; rw [hf.1, hg.1])
  have hr : f.comp g = ContinuousMap.id E' :=
    lifts_agree_from_one_point hq _ _
      (by ext x; exact (congrFun hf.2 (g x)).trans (congrFun hg.2 x)) b
      (by change f (g b) = b; rw [hg.1, hf.1])
  exact ⟨⟨⟨f, g, DFunLike.congr_fun hl, DFunLike.congr_fun hr⟩, f.continuous, g.continuous⟩, hf⟩

theorem pointed_cover_equivalence_of_eq [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace E'] [LocallyPathConnectedSpace E']
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} {a : E} {b : E'} (ha : p a = x) (hb : q b = x)
    (h : (mapOfEq ⟨p, hp.continuous⟩ ha).range = (mapOfEq ⟨q, hq.continuous⟩ hb).range) :
    ∃ H : E ≃ₜ E', H a = b ∧ q ∘ H = p := by
  obtain ⟨f, hf, _⟩ := pointed_cover_map hp hq ha hb h.le
  obtain ⟨g, hg, _⟩ := pointed_cover_map hq hp hb ha h.ge
  exact covering_homeomorph_of_mutual_maps hp hq a b f g hf hg

private theorem pointed_range_le (P : C(E, X)) (Q : C(E', X))
    {x : X} {a : E} {b : E'} (ha : P a = x) (hb : Q b = x)
    (F : C(E, E')) (hF : F a = b) (hc : Q.comp F = P) :
    (mapOfEq P ha).range ≤ (mapOfEq Q hb).range := by
  subst P
  subst b
  rintro _ ⟨γ, rfl⟩
  refine ⟨map F a γ, ?_⟩
  rw [mapOfEq_apply, mapOfEq_apply]
  apply CategoryTheory.End.ext
  exact congrArg (fun l : Path.Homotopic.Quotient (Q (F a)) (Q (F a)) ↦
    l.cast hb.symm hb.symm) Path.Homotopic.Quotient.map_comp.symm

theorem pointed_cover_equivalence_iff [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace E'] [LocallyPathConnectedSpace E']
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} {a : E} {b : E'} (ha : p a = x) (hb : q b = x) :
    (∃ H : E ≃ₜ E', H a = b ∧ q ∘ H = p) ↔
      (mapOfEq ⟨p, hp.continuous⟩ ha).range = (mapOfEq ⟨q, hq.continuous⟩ hb).range := by
  refine ⟨?_, pointed_cover_equivalence_of_eq hp hq ha hb⟩
  rintro ⟨H, hHb, hHp⟩
  refine le_antisymm
    (pointed_range_le ⟨p, hp.continuous⟩ ⟨q, hq.continuous⟩ ha hb H.toContinuousMap hHb
      (DFunLike.coe_injective hHp)) ?_
  refine pointed_range_le ⟨q, hq.continuous⟩ ⟨p, hp.continuous⟩ hb ha
    H.symm.toContinuousMap (H.symm_apply_eq.mpr hHb.symm) ?_
  ext y
  simpa using (congrFun hHp (H.symm y)).symm

theorem map_from_universal_cover [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (a : E) (b : E') (h : q b = p a) :
    ∃! F : C(E, E'), F a = b ∧ q ∘ F = p :=
  simply_connected_lift hq ⟨p, hp.continuous⟩ a b h

theorem universal_cover_unique [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace E'] [LocallyPathConnectedSpace E']
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (a : E) (b : E') (h : q b = p a) :
    ∃ F : E ≃ₜ E', F a = b ∧ q ∘ F = p := by
  obtain ⟨f, hf, _⟩ := map_from_universal_cover hp hq a b h
  obtain ⟨g, hg, _⟩ := map_from_universal_cover hq hp b a h.symm
  exact covering_homeomorph_of_mutual_maps hp hq a b f g hf hg

/-- Every point has an open neighborhood whose loops based there contract in the ambient space. -/
def SemilocallySimplyConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, ∃ hx : x ∈ U, IsOpen U ∧
    ∀ γ : Path (⟨x, hx⟩ : U) ⟨x, hx⟩,
      (γ.map continuous_subtypeVal).Homotopic (Path.refl x)

theorem universal_cover_semilocally_simply_connected [SimplyConnectedSpace E]
    (hp : IsCoveringMap p) (hs : Surjective p) : SemilocallySimplyConnected X := by
  intro x
  obtain ⟨e, rfl⟩ := hs x
  obtain ⟨P, he, hP⟩ := hp.isLocalHomeomorph e
  have hx : p e ∈ P.target := by rw [hP]; exact P.map_source he
  refine ⟨P.target, hx, P.open_target, fun γ ↦ ?_⟩
  let s : C(P.target, E) := ⟨fun z ↦ P.symm z, P.continuousOn_symm.domRestrict⟩
  have hsec (z : P.target) : p (s z) = z := by
    rw [hP]
    exact P.right_inv z.property
  let Pmap : C(E, X) := ⟨p, hp.continuous⟩
  have hh : (γ.map s.continuous).Homotopic (Path.refl (s ⟨p e, hx⟩)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hh' := ContinuousMap.HomotopicRel.comp_continuousMap hh Pmap
  change Nonempty (ContinuousMap.HomotopyRel _ _ _)
  have h₁ : Pmap.comp (γ.map s.continuous).toContinuousMap =
      (γ.map continuous_subtypeVal).toContinuousMap := by
    ext t
    exact hsec (γ t)
  have h₂ : Pmap.comp (Path.refl (s ⟨p e, hx⟩)).toContinuousMap =
      (Path.refl (p e)).toContinuousMap := by
    ext t
    exact hsec ⟨p e, hx⟩
  exact hh'.map fun H ↦ H.cast h₁ h₂

end Classification


section DeckTransformations

variable {p : E → X}

/-- Evaluation of a covering transformation at a specified point of the fiber. -/
def deckEvaluation {x : X} (a : p ⁻¹' {x}) (g : deck p) : p ⁻¹' {x} :=
  ⟨g • a.val, (deck.proj_smul g a.val).trans a.property⟩

theorem deck_evaluation_injective [PathConnectedSpace E] (hp : IsCoveringMap p)
    {x : X} (a : p ⁻¹' {x}) : Injective (deckEvaluation a) := by
  intro g h he
  apply Subtype.ext
  apply Homeomorph.ext
  exact congrFun (hp.eq_of_comp_eq g.val.continuous h.val.continuous
    (g.property.trans h.property.symm) a.val (congrArg Subtype.val he))

theorem universal_deck_evaluation_surjective [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {x : X} (a : p ⁻¹' {x}) :
    Surjective (deckEvaluation a) := by
  intro b
  obtain ⟨g, hgab, hg⟩ := universal_cover_unique hp hp a.val b.val
    (b.property.trans a.property.symm)
  exact ⟨⟨g, hg⟩, Subtype.ext hgab⟩

theorem universal_deck_evaluation_bijective [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {x : X} (a : p ⁻¹' {x}) : Bijective (deckEvaluation a) :=
  ⟨deck_evaluation_injective hp a, universal_deck_evaluation_surjective hp a⟩

theorem deck_action_disjoint_neighborhood [PathConnectedSpace E] (hp : IsCoveringMap p)
    (a : E) : ∃ U ∈ 𝓝 a, ∀ g : deck p, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  obtain ⟨U, hU, haU, hi⟩ := hp.isLocalHomeomorph.isLocallyInjective a
  refine ⟨U, hU.mem_nhds haU, fun g ⟨x, ⟨y, hyU, hgy⟩, hxU⟩ ↦ ?_⟩
  have hgyU : g • y ∈ U := by simpa only [show g • y = x from hgy] using hxU
  have he : g • y = y := hi hgyU hyU (deck.proj_smul g y)
  let u : p ⁻¹' {p y} := ⟨y, rfl⟩
  apply deck_evaluation_injective hp u
  exact Subtype.ext he

/-- If the deck action is transitive on each fiber, the base is the orbit space. -/
theorem deck_orbit_space_equiv_base (hp : IsCoveringMap p) (hs : Surjective p)
    (ht : ∀ a b : E, p a = p b → ∃ g : deck p, g • b = a) :
    ∃ H : Quotient (MulAction.orbitRel (deck p) E) ≃ₜ X,
      (H : Quotient (MulAction.orbitRel (deck p) E) → X) ∘ Quotient.mk _ = p := by
  let Q : E → Quotient (MulAction.orbitRel (deck p) E) := Quotient.mk _
  let F : Quotient (MulAction.orbitRel (deck p) E) → X :=
    Quotient.lift p (fun a b ⟨g, hg⟩ ↦ (congrArg p hg).symm.trans (deck.proj_smul g b))
  have hQ : Surjective Q := Quotient.mk_surjective
  have hF : Bijective F := by
    refine ⟨?_, fun x ↦ ?_⟩
    · intro a b hab
      obtain ⟨a, rfl⟩ := hQ a
      obtain ⟨b, rfl⟩ := hQ b
      exact Quotient.sound (ht a b hab)
    · obtain ⟨e, rfl⟩ := hs x
      exact ⟨Q e, rfl⟩
  have hc : Continuous F := isQuotientMap_quotient_mk'.continuous_iff.mpr hp.continuous
  have ho : IsOpenMap F := by
    intro U hU
    have he : p '' (Q ⁻¹' U) = F '' U := by
      ext x
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨Q e, he, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨e, rfl⟩ := hQ y
        exact ⟨e, hy, rfl⟩
    rw [← he]
    exact hp.isOpenMap _ (hU.preimage continuous_quotient_mk')
  exact ⟨(Equiv.ofBijective F hF).toHomeomorphOfContinuousOpen hc ho, rfl⟩

theorem universal_as_deck_quotient_covering [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hs : Surjective p) : IsQuotientCoveringMap p (deck p) where
  toIsQuotientMap := hp.isQuotientMap hs
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · intro he
      obtain ⟨g, hg⟩ := universal_deck_evaluation_surjective hp
        (⟨e₂, rfl⟩ : p ⁻¹' {p e₂}) (⟨e₁, he⟩ : p ⁻¹' {p e₂})
      exact ⟨g, congrArg Subtype.val hg⟩
    · rintro ⟨g, rfl⟩
      exact deck.proj_smul g e₂
  disjoint := deck_action_disjoint_neighborhood hp

noncomputable def universal_cover_deck_group [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (hp : IsCoveringMap p) (hs : Surjective p)
    (x : X) (a : p ⁻¹' {x}) : FundamentalGroup X x ≃* deck p :=
  ((universal_as_deck_quotient_covering hp hs).fundamentalGroupEquiv a).trans
    (MulEquiv.inv' (deck p)).symm

theorem orbit_projection_covering {G : Type*} [Group G] [MulAction G E]
    [ContinuousConstSMul G E]
    (h : ∀ e : E, ∃ U ∈ 𝓝 e, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1) :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel G E)) := by
  have hq : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      toContinuousConstSMul := inferInstance
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := h }
  exact hq.isCoveringMap

theorem deck_subgroup_orbit_projection_covering [PathConnectedSpace E]
    (hp : IsCoveringMap p) (S : Subgroup (deck p)) :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel S E)) := by
  let _ : ContinuousConstSMul S E := ⟨fun g ↦ g.val.val.continuous⟩
  apply orbit_projection_covering
  intro e
  obtain ⟨U, hU, hd⟩ := deck_action_disjoint_neighborhood hp e
  exact ⟨U, hU, fun g hg ↦ Subtype.ext (hd g.val hg)⟩

end DeckTransformations

end MunkresTopology.Chapter13
