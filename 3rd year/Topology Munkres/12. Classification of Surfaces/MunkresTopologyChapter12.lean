import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Topology.Connected.PathConnected

/-! Selected quotient constructions and algebraic calculations from Munkres, *Topology*, Chapter 12. -/

open Set Topology
open scoped BigOperators

namespace MunkresTopology.Chapter12

section Pasting

variable {ι D : Type*} [TopologicalSpace D]

/-- A pair of parametrized edges generates one identification for every parameter.
A reversed parametrization represents the opposite orientation. -/
def edgeIdentification (left right : ι → unitInterval → D) (x y : D) : Prop :=
  ∃ i t, left i t = x ∧ right i t = y

/-- The quotient obtained by identifying the paired parametrized edges. -/
def EdgeQuotient (left right : ι → unitInterval → D) :=
  Quot (edgeIdentification left right)

instance edgeQuotientTopology (left right : ι → unitInterval → D) : TopologicalSpace (EdgeQuotient left right) :=
  inferInstanceAs (TopologicalSpace (Quot _))

def edgeQuotientMap (left right : ι → unitInterval → D) : D → EdgeQuotient left right :=
  Quot.mk _

theorem edge_quotient_is_quotient_map (left right : ι → unitInterval → D) :
    IsQuotientMap (edgeQuotientMap left right) :=
  isQuotientMap_quot_mk

omit [TopologicalSpace D] in
theorem paired_edges_identified (left right : ι → unitInterval → D) (i : ι) (t : unitInterval) :
    edgeQuotientMap left right (left i t) = edgeQuotientMap left right (right i t) :=
  Quot.sound ⟨i, t, rfl, rfl⟩

theorem edge_quotient_compact [CompactSpace D] (left right : ι → unitInterval → D) :
    CompactSpace (EdgeQuotient left right) :=
  (edge_quotient_is_quotient_map left right).surjective.compactSpace
    (edge_quotient_is_quotient_map left right).continuous

theorem edge_quotient_path_connected [PathConnectedSpace D] (left right : ι → unitInterval → D) :
    PathConnectedSpace (EdgeQuotient left right) :=
  (edge_quotient_is_quotient_map left right).surjective.pathConnectedSpace
    (edge_quotient_is_quotient_map left right).continuous

theorem edge_quotient_descends {Y : Type*} [TopologicalSpace Y]
    (left right : ι → unitInterval → D) {f : D → Y} (hf : Continuous f)
    (h : ∀ i t, f (left i t) = f (right i t)) :
    ∃! g : EdgeQuotient left right → Y, Continuous g ∧ g ∘ edgeQuotientMap left right = f := by
  let g : EdgeQuotient left right → Y := Quot.lift f (by
    rintro _ _ ⟨i, t, rfl, rfl⟩
    exact h i t)
  have hp := edge_quotient_is_quotient_map left right
  refine ⟨g, ⟨hp.continuous_iff.mpr hf, rfl⟩, fun k hk ↦ ?_⟩
  funext y
  obtain ⟨x, rfl⟩ := hp.surjective y
  exact congrFun hk.2 x

/-- Relabeling the index of the paired edges preserves the quotient space. -/
def edge_quotient_reindex {κ : Type*} (e : κ ≃ ι) (left right : ι → unitInterval → D) :
    EdgeQuotient (left ∘ e) (right ∘ e) ≃ₜ EdgeQuotient left right := by
  have hf : ∀ a b, edgeIdentification (left ∘ e) (right ∘ e) a b →
      edgeIdentification left right (id a) (id b) := by
    rintro a b ⟨i, t, h₁, h₂⟩
    exact ⟨e i, t, h₁, h₂⟩
  have hg : ∀ a b, edgeIdentification left right a b →
      edgeIdentification (left ∘ e) (right ∘ e) (id a) (id b) := by
    rintro a b ⟨i, t, h₁, h₂⟩
    exact ⟨e.symm i, t, by simpa using h₁, by simpa using h₂⟩
  exact ⟨⟨Quot.map id hf, Quot.map id hg, fun x ↦ Quot.inductionOn x (fun _ ↦ rfl),
    fun x ↦ Quot.inductionOn x (fun _ ↦ rfl)⟩,
    continuous_quot_map hf continuous_id, continuous_quot_map hg continuous_id⟩

end Pasting

section Presentations


/-- The product of commutators in the torus-type polygon scheme. -/
def orientableRelator (n : ℕ) : FreeGroup (Fin n × Bool) :=
  (List.ofFn fun i : Fin n ↦
    FreeGroup.of (i, false) * FreeGroup.of (i, true) *
      (FreeGroup.of (i, false))⁻¹ * (FreeGroup.of (i, true))⁻¹).prod

/-- The product of squares in the projective-plane-type polygon scheme. -/
def nonorientableRelator (m : ℕ) : FreeGroup (Fin m) :=
  (List.ofFn fun i : Fin m ↦ FreeGroup.of i ^ 2).prod

abbrev OrientablePresentation (n : ℕ) :=
  PresentedGroup {orientableRelator n}

abbrev NonorientablePresentation (m : ℕ) :=
  PresentedGroup {nonorientableRelator m}

def abelianization_of_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    Group.Abelianization (G ⧸ N) ≃* Group.Abelianization G ⧸ N.map Group.Abelianization.of :=
  Group.Abelianization.quotientMulEquiv N

def abelianization_of_presentation {α : Type*} (R : Set (FreeGroup α)) :
    Group.Abelianization (PresentedGroup R) ≃*
      FreeCommGroup α ⧸ Subgroup.closure (Group.Abelianization.of '' R) :=
  (Group.Abelianization.quotientMulEquiv (Subgroup.normalClosure R)).trans
    (QuotientGroup.quotientMulEquivOfEq (by
      rw [Subgroup.map_normalClosure R _ (Group.Abelianization.surjective_of (FreeGroup α)),
        Subgroup.normalClosure_eq_closure]))

theorem orientable_relator_trivial_in_abelianization (n : ℕ) :
    (Group.Abelianization.of (orientableRelator n) : FreeCommGroup (Fin n × Bool)) = 1 := by
  classical
  unfold orientableRelator
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_eq_one
  intro i _
  simp only [Function.comp_apply, map_mul, map_inv]
  rw [mul_right_comm (Group.Abelianization.of (FreeGroup.of (i, false))) _
    ((Group.Abelianization.of (FreeGroup.of (i, false)))⁻¹)]
  simp

def orientable_abelianization (n : ℕ) :
    Group.Abelianization (OrientablePresentation n) ≃* FreeCommGroup (Fin n × Bool) := by
  let N : Subgroup (FreeCommGroup (Fin n × Bool)) :=
    Subgroup.closure (Group.Abelianization.of '' {orientableRelator n})
  have hN : N = ⊥ := by
    dsimp only [N]
    have he : (Group.Abelianization.of : FreeGroup (Fin n × Bool) →* FreeCommGroup (Fin n × Bool)) ''
        {orientableRelator n} = Set.singleton (1 : FreeCommGroup (Fin n × Bool)) :=
      (Set.image_singleton).trans (congrArg Set.singleton (orientable_relator_trivial_in_abelianization n))
    exact (congrArg Subgroup.closure he).trans Subgroup.closure_singleton_one
  exact (abelianization_of_presentation {orientableRelator n}).trans
    ((QuotientGroup.quotientMulEquivOfEq hN).trans (QuotientGroup.quotientBot
      (G := FreeCommGroup (Fin n × Bool))))

noncomputable def freeCommGroupIntegerCoordinates (α : Type*) [Finite α] :
    FreeCommGroup α ≃* Multiplicative (α → ℤ) :=
  FreeCommGroup.freeCommGroupEquivMultiplicative.trans
    (((FreeAddCommGroup.equivFinsupp α).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ α).toAddEquiv).toMultiplicative)

@[simp]
theorem free_integer_coordinates_generator (α : Type*) [Fintype α] [DecidableEq α]
    (i : α) : (freeCommGroupIntegerCoordinates α (FreeCommGroup.of i)).toAdd = Pi.single i 1 := by
  simp [freeCommGroupIntegerCoordinates, FreeCommGroup.freeCommGroupEquivMultiplicative]

noncomputable def orientable_integer_abelianization (n : ℕ) :
    Group.Abelianization (OrientablePresentation n) ≃* Multiplicative ((Fin n × Bool) → ℤ) :=
  (orientable_abelianization n).trans (freeCommGroupIntegerCoordinates _)

theorem orientable_presentations_distinct_genus {m n : ℕ}
    (e : OrientablePresentation m ≃* OrientablePresentation n) : m = n := by
  let f := (orientable_abelianization m).symm.trans
    (e.abelianizationCongr.trans (orientable_abelianization n))
  have hc := Fintype.card_congr (Equiv.ofFreeCommGroupEquiv f)
  simp at hc
  omega

theorem nonorientable_relator_abelianized (m : ℕ) :
    (Group.Abelianization.of (nonorientableRelator m) : FreeCommGroup (Fin m)) =
      (∏ i : Fin m, FreeCommGroup.of i) ^ 2 := by
  classical
  unfold nonorientableRelator
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  calc
    _ = ∏ i : Fin m, (FreeCommGroup.of i) ^ 2 :=
      Finset.prod_congr rfl fun i _ ↦ map_pow
        (Group.Abelianization.of : FreeGroup (Fin m) →* FreeCommGroup (Fin m)) _ _
    _ = _ := Finset.prod_pow _ _ _

private def crosscapCoordinates (n : ℕ) :
    (Fin (n + 1) → ℤ) →+ ((Fin n → ℤ) × ZMod 2) where
  toFun v := (fun i ↦ v i.succ - v 0, (v 0 : ZMod 2))
  map_zero' := by ext i <;> simp
  map_add' v w := by
    apply Prod.ext
    · funext i
      change (v i.succ + w i.succ) - (v 0 + w 0) = (v i.succ - v 0) + (w i.succ - w 0)
      ring
    · simp

private theorem crosscapCoordinates_surjective (n : ℕ) :
    Function.Surjective (crosscapCoordinates n) := by
  rintro ⟨v, z⟩
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective z
  refine ⟨Fin.cons a (fun i ↦ v i + a), ?_⟩
  apply Prod.ext
  · funext i
    simp [crosscapCoordinates]
  · simpa [crosscapCoordinates] using ha

private theorem crosscapCoordinates_ker (n : ℕ) :
    (crosscapCoordinates n).toMultiplicative.ker =
      Subgroup.closure {Multiplicative.ofAdd (fun _ : Fin (n + 1) ↦ (2 : ℤ))} := by
  ext v
  rw [MonoidHom.mem_ker, Subgroup.mem_closure_singleton]
  change crosscapCoordinates n v.toAdd = 0 ↔
    ∃ k : ℤ, Multiplicative.ofAdd (fun _ : Fin (n + 1) ↦ (2 : ℤ)) ^ k = v
  constructor
  · intro h
    have h₀ : (v.toAdd 0 : ZMod 2) = 0 := congrArg Prod.snd h
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h₀
    refine ⟨k, ?_⟩
    apply Multiplicative.toAdd.injective
    change (k • (fun _ : Fin (n + 1) ↦ (2 : ℤ))) = v.toAdd
    funext j
    have hv : v.toAdd j = v.toAdd 0 := by
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        have h' := congrFun (congrArg Prod.fst h) j
        exact sub_eq_zero.mp h'
    change k * 2 = v.toAdd j
    rw [hv, hk]
    ring
  · rintro ⟨k, rfl⟩
    change crosscapCoordinates n (k • (fun _ : Fin (n + 1) ↦ (2 : ℤ))) = 0
    apply Prod.ext
    · funext i
      change k * 2 - k * 2 = 0
      exact sub_self _
    · change ((k * 2 : ℤ) : ZMod 2) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨k, by ring⟩

private theorem nonorientable_relator_coordinates (m : ℕ) :
    freeCommGroupIntegerCoordinates (Fin m) (Group.Abelianization.of (nonorientableRelator m)) =
      Multiplicative.ofAdd (fun _ : Fin m ↦ (2 : ℤ)) := by
  classical
  let e := freeCommGroupIntegerCoordinates (Fin m)
  have hp : e (Group.Abelianization.of (nonorientableRelator m)) =
      (∏ i : Fin m, e (FreeCommGroup.of i)) ^ 2 :=
    (congrArg e (nonorientable_relator_abelianized m)).trans
      ((map_pow e _ _).trans (congrArg (fun z ↦ z ^ (2 : ℕ)) (map_prod e _ _)))
  refine hp.trans (Multiplicative.toAdd.injective ?_)
  simp only [toAdd_pow, toAdd_prod, free_integer_coordinates_generator, e]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Abelianization of the presentation with n + 1 crosscaps.
The finite factor records the parity of the first coordinate. -/
noncomputable def nonorientable_integer_abelianization (n : ℕ) :
    Group.Abelianization (NonorientablePresentation (n + 1)) ≃*
      Multiplicative ((Fin n → ℤ) × ZMod 2) := by
  let e := freeCommGroupIntegerCoordinates (Fin (n + 1))
  let f := (crosscapCoordinates n).toMultiplicative
  let N : Subgroup (FreeCommGroup (Fin (n + 1))) :=
    Subgroup.closure (Group.Abelianization.of '' {nonorientableRelator (n + 1)})
  have hN : N.map e.toMonoidHom = f.ker := by
    dsimp only [N, f]
    rw [MonoidHom.map_closure, crosscapCoordinates_ker]
    apply congrArg Subgroup.closure
    have hh : (Group.Abelianization.of : FreeGroup (Fin (n + 1)) →*
        FreeCommGroup (Fin (n + 1))) '' {nonorientableRelator (n + 1)} =
          Set.singleton (Group.Abelianization.of (nonorientableRelator (n + 1))) :=
      Set.image_singleton
    exact (congrArg (fun S : Set (FreeCommGroup (Fin (n + 1))) ↦ e.toMonoidHom '' S) hh).trans
      ((Set.image_singleton).trans (congrArg Set.singleton (nonorientable_relator_coordinates _)))
  exact (abelianization_of_presentation {nonorientableRelator (n + 1)}).trans
    ((QuotientGroup.congr N f.ker e hN).trans
      (QuotientGroup.quotientKerEquivOfSurjective (φ := f) (crosscapCoordinates_surjective n)))

theorem orientable_abelianization_no_two_torsion (n : ℕ)
    (a : Group.Abelianization (OrientablePresentation n)) (ha : a ^ 2 = 1) :
    a = 1 := by
  let e := orientable_integer_abelianization n
  apply e.injective
  rw [map_one]
  apply Multiplicative.toAdd.injective
  funext i
  have h : e a ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  have hv := congrArg (fun v : Multiplicative ((Fin n × Bool) → ℤ) ↦ v.toAdd i) h
  change 2 * (e a).toAdd i = 0 at hv
  change (e a).toAdd i = 0
  omega

theorem nonorientable_abelianization_has_two_torsion (n : ℕ) :
    ∃ a : Group.Abelianization (NonorientablePresentation (n + 1)), a ≠ 1 ∧ a ^ 2 = 1 := by
  let e := nonorientable_integer_abelianization n
  let t := Multiplicative.ofAdd ((0 : Fin n → ℤ), (1 : ZMod 2))
  refine ⟨e.symm t, ?_, ?_⟩
  · intro h
    have ht : t = 1 := by simpa using congrArg e h
    have hz : (1 : ZMod 2) = 0 := congrArg (fun v ↦ v.toAdd.2) ht
    exact one_ne_zero hz
  · apply e.injective
    rw [map_pow, map_one, MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · change (0 : Fin n → ℤ) + 0 = 0
      simp
    · change (1 : ZMod 2) + 1 = 0
      decide

theorem orientable_nonorientable_presentations_distinct (n m : ℕ) :
    ¬ Nonempty (OrientablePresentation n ≃* NonorientablePresentation (m + 1)) := by
  rintro ⟨e⟩
  obtain ⟨a, hne, ha⟩ := nonorientable_abelianization_has_two_torsion m
  let f := e.abelianizationCongr.symm
  have hs : f a ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  exact hne (f.injective ((orientable_abelianization_no_two_torsion n (f a) hs).trans
    (map_one f).symm))

private theorem crosscap_torsion_first_zero {n m : ℕ}
    (e : ((Fin n → ℤ) × ZMod 2) ≃+ ((Fin m → ℤ) × ZMod 2)) (z : ZMod 2) :
    (e (0, z)).1 = 0 := by
  have hz : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have ht : ((0 : Fin n → ℤ), z) + (0, z) = 0 := Prod.ext (by simp) hz
  have he := congrArg e ht
  rw [map_add, map_zero] at he
  funext i
  have hh := congrArg (fun v : (Fin m → ℤ) × ZMod 2 ↦ v.1 i) he
  change (e (0, z)).1 i + (e (0, z)).1 i = 0 at hh
  change (e (0, z)).1 i = 0
  omega

private theorem crosscap_free_rank {n m : ℕ}
    (e : ((Fin n → ℤ) × ZMod 2) ≃+ ((Fin m → ℤ) × ZMod 2)) : n = m := by
  let f (v : Fin n → ℤ) := (e (v, 0)).1
  let g (v : Fin m → ℤ) := (e.symm (v, 0)).1
  have hsplit {k l : ℕ} (u : ((Fin k → ℤ) × ZMod 2) ≃+ ((Fin l → ℤ) × ZMod 2))
      (z : (Fin k → ℤ) × ZMod 2) : (u z).1 = (u (z.1, 0)).1 := by
    have he : z = (z.1, 0) + (0, z.2) := Prod.ext (by simp) (by simp)
    calc
      (u z).1 = (u ((z.1, 0) + (0, z.2))).1 := congrArg (fun p ↦ (u p).1) he
      _ = (u (z.1, 0)).1 + (u (0, z.2)).1 := by rw [map_add]; rfl
      _ = _ := by rw [crosscap_torsion_first_zero, add_zero]
  let k : (Fin n → ℤ) ≃+ (Fin m → ℤ) :=
    { toFun := f
      invFun := g
      left_inv := fun v ↦ by
        dsimp [f, g]
        rw [← hsplit e.symm (e (v, 0)), AddEquiv.symm_apply_apply]
      right_inv := fun v ↦ by
        dsimp [f, g]
        rw [← hsplit e (e.symm (v, 0)), AddEquiv.apply_symm_apply]
      map_add' := fun a b ↦ by
        change (e (a + b, 0)).1 = (e (a, 0)).1 + (e (b, 0)).1
        have he : (a + b, (0 : ZMod 2)) = (a, 0) + (b, 0) := Prod.ext rfl (by simp)
        rw [he, map_add]
        rfl }
  let E (j : ℕ) : FreeAddCommGroup (Fin j) ≃+ (Fin j → ℤ) :=
    (FreeAddCommGroup.equivFinsupp _).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ _).toAddEquiv
  have h := Fintype.card_congr (Equiv.ofFreeAddCommGroupEquiv
    ((E n).trans (k.trans (E m).symm)))
  simpa using h

theorem nonorientable_presentations_distinct_crosscap_count {n m : ℕ}
    (e : NonorientablePresentation (n + 1) ≃* NonorientablePresentation (m + 1)) :
    n = m := by
  let f := (nonorientable_integer_abelianization n).symm.trans
    (e.abelianizationCongr.trans (nonorientable_integer_abelianization m))
  exact crosscap_free_rank f.toAdditive

end Presentations

end MunkresTopology.Chapter12
