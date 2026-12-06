module
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Presentation

/-! # Dummit and Foote, Abstract Algebra, Chapter 6 -/

@[expose] public section

namespace DummitFoote.Chapter06

open Subgroup

variable {G H : Type*} [Group G] [Group H]

section PGroups

variable {p : ℕ} [Fact p.Prime] [Finite G]

/-- §6.1, Theorem 1(1). -/
theorem pgroup_center_nontrivial [Nontrivial G] (h : IsPGroup p G) :
    Nontrivial (center G) :=
  h.center_nontrivial

/-- Proposition 2, the nilpotence assertion. -/
theorem finite_pgroup_nilpotent (h : IsPGroup p G) : Group.IsNilpotent G :=
  h.isNilpotent

theorem pgroup_normal_intersects_center (h : IsPGroup p G) (N : Subgroup G)
    [N.Normal] (hn : N ≠ ⊥) : N ⊓ center G ≠ ⊥ := by
  let := h.isNilpotent
  exact Group.IsNilpotent.inf_center_ne_bot_of_normal hn

theorem pgroup_normal_subgroup_of_prime_power_order (h : IsPGroup p G) (a : ℕ)
    (ha : p ^ a ∣ Nat.card G) :
    ∃ N : Subgroup G, Nat.card N = p ^ a ∧ N.Normal := by
  let := h.isNilpotent
  exact Group.IsNilpotent.exists_normal_card_eq_of_dvd_card ha

theorem pgroup_normalizer_condition (h : IsPGroup p G) : NormalizerCondition G := by
  let := h.isNilpotent
  exact Group.normalizerCondition_of_isNilpotent

end PGroups

/-- Theorem 3 and Proposition 7, including the maximal-subgroup condition. -/
theorem finite_nilpotent_characterizations [Finite G] :
    List.TFAE [Group.IsNilpotent G, NormalizerCondition G,
      ∀ M : Subgroup G, IsCoatom M → M.Normal,
      ∀ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), P.toSubgroup.Normal,
      Nonempty ((∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, P.toSubgroup) ≃* G)] :=
  Group.isNilpotent_of_finite_tfae

theorem nilpotent_iff_maximal_normal [Finite G] :
    Group.IsNilpotent G ↔ ∀ M : Subgroup G, IsCoatom M → M.Normal :=
  (finite_nilpotent_characterizations (G := G)).out 1 3 rfl rfl

/-- Corollary 4. -/
noncomputable def finiteAbelianSylowProduct (A : Type*) [CommGroup A] [Finite A] :
    (∀ p : (Nat.card A).primeFactors, ∀ P : Sylow p A, P.toSubgroup) ≃* A :=
  Sylow.directProductOfNormal fun {_} _ _ => inferInstance

/-- Proposition 5, it suffices to bound the root count at divisors of the group order. -/
theorem cyclic_of_few_roots [Fintype G] [DecidableEq G]
    (h : ∀ n : ℕ, n ∣ Fintype.card G →
      (Finset.univ.filter fun x : G => x ^ n = 1).card ≤ n) : IsCyclic G := by
  apply isCyclic_of_card_pow_eq_one_le
  intro n hn
  let d := n.gcd (Fintype.card G)
  have hr (x : G) : x ^ n = 1 ↔ x ^ d = 1 := by
    simp only [← orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun hx => Nat.dvd_gcd hx (orderOf_dvd_card (x := x)),
      fun hx => hx.trans (Nat.gcd_dvd_left _ _)⟩
  simp_rw [hr]
  exact (h d (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_le_left _ hn)

/-- Proposition 6, Frattini's argument. -/
theorem frattini_argument [Finite G] {p : ℕ} [Fact p.Prime] (N : Subgroup G)
    [N.Normal] (P : Sylow p N) :
    normalizer (P.toSubgroup.map N.subtype : Set G) ⊔ N = ⊤ :=
  P.normalizer_sup_eq_top

theorem frattini_index_dvd [Finite G] {p : ℕ} [Fact p.Prime] (N : Subgroup G)
    [N.Normal] (P : Sylow p N) :
    N.index ∣ Nat.card (normalizer (P.toSubgroup.map N.subtype : Set G)) := by
  let K := normalizer (P.toSubgroup.map N.subtype : Set G)
  have he : N.relIndex K = N.index := by
    rw [← Subgroup.relIndex_sup_right, show K ⊔ N = ⊤ from frattini_argument N P,
      Subgroup.relIndex_top_right]
  rw [← he]
  exact (N.subgroupOf K).index_dvd_card

/-- Theorem 8, the lower central series criterion. -/
theorem nilpotent_iff_lower_central_series :
    Group.IsNilpotent G ↔ ∃ n : ℕ, Subgroup.lowerCentralSeries (⊤ : Subgroup G) n = ⊥ :=
  Subgroup.nilpotent_iff_lowerCentralSeries

theorem lower_central_series_class_bound [Group.IsNilpotent G] (n : ℕ) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup G) n = ⊥ ↔ Group.nilpotencyClass G ≤ n :=
  Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le

/-- Theorem 9, the derived-series criterion. -/
theorem solvable_iff_derived_series :
    Group.IsSolvable G ↔ ∃ n : ℕ, derivedSeries G n = ⊥ :=
  ⟨fun h => h.solvable, fun h => ⟨h⟩⟩

/-- Proposition 10, subgroups and surjective homomorphisms. -/
theorem derived_subgroup_le (K : Subgroup G) (n : ℕ) :
    (derivedSeries K n).map K.subtype ≤ derivedSeries G n :=
  map_derivedSeries_le_derivedSeries K.subtype n

theorem derived_image_eq (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    (derivedSeries G n).map f = derivedSeries H n :=
  map_derivedSeries_eq hf n

theorem solvable_subgroup [Group.IsSolvable G] (K : Subgroup G) :
    Group.IsSolvable K :=
  inferInstance

theorem solvable_image [Group.IsSolvable G] (f : G →* H)
    (hf : Function.Surjective f) : Group.IsSolvable H :=
  Group.isSolvable_of_surjective (f := f) hf

theorem solvable_extension_iff (N : Subgroup G) [N.Normal] :
    Group.IsSolvable G ↔ Group.IsSolvable N ∧ Group.IsSolvable (G ⧸ N) :=
  Group.isSolvable_iff_subgroup_quotient N

/-- §6.2, Proposition 12(1), when the permutation domain is nontrivial. -/
theorem subgroup_le_alternating_of_no_index_two {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] (K : Subgroup (Equiv.Perm α))
    (h : ∀ L : Subgroup K, L.index ≠ 2) : K ≤ alternatingGroup α := by
  by_contra hK
  have hsup : K ⊔ alternatingGroup α = ⊤ := by
    apply top_unique
    have hh := alternatingGroup.index_eq_two (α := α)
    have hd := index_dvd_of_le (le_sup_right : alternatingGroup α ≤ K ⊔ alternatingGroup α)
    rw [hh, Nat.dvd_prime Nat.prime_two] at hd
    rcases hd with h1 | h2
    · exact (index_eq_one.mp h1).ge
    · have he : alternatingGroup α = K ⊔ alternatingGroup α := by
        by_contra hne
        have hlt := index_strictAnti
          (lt_of_le_of_ne (le_sup_right : alternatingGroup α ≤ K ⊔ alternatingGroup α) hne)
        rw [hh, h2] at hlt
        exact (Nat.lt_irrefl 2) hlt
      exact (hK (he.symm ▸ le_sup_left)).elim
  have hi : (alternatingGroup α).relIndex K = 2 := by
    rw [← relIndex_sup_right, hsup, relIndex_top_right, alternatingGroup.index_eq_two]
  exact h ((alternatingGroup α).subgroupOf K) hi

section Free

variable {S : Type*}

/-- Theorem 16, multiplication is concatenation followed by free reduction. -/
theorem free_word_mul [DecidableEq S] (x y : FreeGroup S) :
    (x * y).toWord = FreeGroup.reduce (x.toWord ++ y.toWord) :=
  FreeGroup.toWord_mul x y

/-- §6.3, Theorem 17, freely extending a function on the generators. -/
def freeExtension : (S → G) ≃ (FreeGroup S →* G) :=
  FreeGroup.lift

theorem free_extension_on_generator (f : S → G) (s : S) :
    freeExtension f (FreeGroup.of s) = f s :=
  FreeGroup.lift_apply_of

theorem free_extension_exists_unique (f : S → G) :
    ∃! F : FreeGroup S →* G, ∀ s : S, F (FreeGroup.of s) = f s := by
  refine ⟨freeExtension f, free_extension_on_generator f, fun F h => ?_⟩
  ext w
  exact FreeGroup.lift_unique F h

/-- Corollary 18, a group with the same universal property is free on the given generators. -/
noncomputable def freeGroupUniqueness {S A : Type u} [Group A] (i : S → A)
    (h : ∀ (K : Type u) [Group K] (f : S → K),
      ∃! F : A →* K, ∀ s, F (i s) = f s) :
    FreeGroup S ≃* A := by
  let f := freeExtension i
  let g := Classical.choose (h (FreeGroup S) FreeGroup.of)
  have hg := (Classical.choose_spec (h (FreeGroup S) FreeGroup.of)).1
  have hl : g.comp f = MonoidHom.id (FreeGroup S) := by
    apply (free_extension_exists_unique (G := FreeGroup S) FreeGroup.of).unique
    · intro s
      exact (congrArg g (free_extension_on_generator i s)).trans (hg s)
    · intro s
      rfl
  have hr : f.comp g = MonoidHom.id A := by
    apply (h A i).unique
    · intro s
      exact (congrArg f (hg s)).trans (free_extension_on_generator i s)
    · intro s
      rfl
  apply MulEquiv.ofBijective f
  constructor
  · intro x y hxy
    have hx : g (f x) = x := DFunLike.congr_fun hl x
    have hy : g (f y) = y := DFunLike.congr_fun hl y
    exact hx.symm.trans ((congrArg g hxy).trans hy)
  · intro y
    exact ⟨g y, DFunLike.congr_fun hr y⟩

theorem freeGroupUniqueness_apply {S A : Type u} [Group A] (i : S → A)
    (h : ∀ (K : Type u) [Group K] (f : S → K),
      ∃! F : A →* K, ∀ s, F (i s) = f s) (s : S) :
    freeGroupUniqueness i h (FreeGroup.of s) = i s :=
  free_extension_on_generator i s

theorem free_iso_eq_of_generators {A : Type*} [Group A]
    {e e' : FreeGroup S ≃* A} (h : ∀ s, e (FreeGroup.of s) = e' (FreeGroup.of s)) :
    e = e' := by
  ext w
  have he : e w = FreeGroup.lift (fun s => e' (FreeGroup.of s)) w :=
    FreeGroup.lift_unique e.toMonoidHom h
  have he' : e' w = FreeGroup.lift (fun s => e' (FreeGroup.of s)) w :=
    FreeGroup.lift_unique e'.toMonoidHom (fun _ => rfl)
  exact he.trans he'.symm

/-- Theorem 19, Nielsen–Schreier. -/
theorem free_subgroup [IsFreeGroup G] (K : Subgroup G) : IsFreeGroup K :=
  inferInstance

/-- A presentation identifies a group with the free group modulo the normal closure of its relators. -/
noncomputable def presentationQuotient (P : Group.Presentation G S) :
    PresentedGroup P.rel ≃* G :=
  P.presentedGroupEquiv

end Free

end DummitFoote.Chapter06
