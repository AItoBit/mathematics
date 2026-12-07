import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Nth
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Order.TeichmullerTukey
import Mathlib.Order.Extension.Well
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Munkres, Topology, Chapter 1: Set Theory and Logic

Finite and infinite sections of the positive integers are indexed by `Fin n`
and `ℕ`, respectively. In the recursion principles, index zero represents
the first positive integer.
-/

open Function Set
open scoped Ordinal

namespace MunkresTopology.Chapter01

section SetsFunctionsRelations
variable {α β : Type*}

theorem union_inter_distrib (A B C : Set α) :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  simp only [mem_union, mem_inter_iff]
  tauto

theorem de_morgan_indexed {ι : Type*} (A : ι → Set α) :
    (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  ext x
  simp

theorem image_preimage_inter_range (f : α → β) (B : Set β) :
    f '' (f ⁻¹' B) = B ∩ range f := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, mem_range_self x⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, hy, rfl⟩

theorem preimage_image_of_injective {f : α → β} (hf : Injective f) (A : Set α) :
    f ⁻¹' (f '' A) = A := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact hf he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Lemma 2.1. A left and a right inverse coincide. -/
theorem bijective_of_two_inverses {f : α → β} {g h : β → α}
    (hg : LeftInverse g f) (hh : RightInverse h f) :
    Bijective f ∧ g = h := by
  refine ⟨⟨hg.injective, hh.surjective⟩, funext fun y ↦ ?_⟩
  rw [← hh y, hg, hh]

/-- Lemma 3.1. Two equivalence classes are equal or disjoint. -/
theorem equivalence_classes_equal_or_disjoint {r : α → α → Prop}
    (hr : Equivalence r) (a b : α) :
    {x | r a x} = {x | r b x} ∨ Disjoint {x | r a x} {x | r b x} := by
  by_cases hab : r a b
  · left
    ext x
    exact ⟨fun hx ↦ hr.trans (hr.symm hab) hx, fun hx ↦ hr.trans hab hx⟩
  · right
    exact Set.disjoint_left.mpr fun _ ha hb ↦ hab (hr.trans ha (hr.symm hb))

theorem cartesian_product_inter (A C : Set α) (B D : Set β) :
    (A ×ˢ B) ∩ (C ×ˢ D) = (A ∩ C) ×ˢ (B ∩ D) := by
  ext x
  simp only [mem_inter_iff, mem_prod]
  tauto

end SetsFunctionsRelations

section IntegersAndReals

theorem natural_well_order {A : Set ℕ} (hA : A.Nonempty) :
    ∃ a ∈ A, ∀ n ∈ A, a ≤ n := by
  classical
  let m := Nat.find hA
  exact ⟨m, Nat.find_spec hA, fun n hn ↦ Nat.find_min' hA hn⟩

theorem natural_strong_induction {P : ℕ → Prop}
    (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n :=
  fun n ↦ Nat.strongRecOn n h

theorem real_least_upper_bound {A : Set ℝ} (hA : A.Nonempty) (hb : BddAbove A) :
    ∃ a : ℝ, IsLUB A a :=
  ⟨sSup A, isLUB_csSup hA hb⟩

theorem least_upper_bound_implies_greatest_lower_bound {α : Type*} [PartialOrder α]
    (h : ∀ A : Set α, A.Nonempty → BddAbove A → ∃ a, IsLUB A a)
    {A : Set α} (hA : A.Nonempty) (hb : BddBelow A) : ∃ a, IsGLB A a := by
  obtain ⟨b, hb'⟩ := h (lowerBounds A) hb
    (by obtain ⟨a, ha⟩ := hA; exact ⟨a, fun _ hc ↦ hc ha⟩)
  exact ⟨b, fun _ ha ↦ hb'.2 (fun _ hc ↦ hc ha), hb'.1⟩

end IntegersAndReals

section FiniteCountable

theorem finite_proper_subset_card_lt {α : Type*} {A B : Set α}
    (hA : A.Finite) (hBA : B ⊂ A) : Nat.card B < Nat.card A := by
  classical
  have hB := hA.subset hBA.le
  have := hA.fintype
  have := hB.fintype
  simpa [Nat.card_eq_fintype_card] using
    Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr hBA)

theorem finite_iff_injects_into_section (α : Type*) :
    Finite α ↔ ∃ n : ℕ, ∃ f : α → Fin n, Injective f := by
  constructor
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    exact ⟨n, e, e.injective⟩
  · rintro ⟨n, f, hf⟩
    exact Finite.of_injective f hf

theorem finite_iff_covered_by_section (α : Type*) :
    Finite α ↔ ∃ n : ℕ, ∃ f : Fin n → α, Surjective f := by
  constructor
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    exact ⟨n, e.symm, e.symm.surjective⟩
  · rintro ⟨n, f, hf⟩
    exact Finite.of_surjective f hf

theorem finite_cardinality_unique {α : Type*} {m n : ℕ}
    (e : α ≃ Fin m) (f : α ≃ Fin n) : m = n := by
  simpa using Nat.card_congr (e.symm.trans f)

theorem finite_union {α : Type*} {A B : Set α} (hA : A.Finite) (hB : B.Finite) :
    (A ∪ B).Finite :=
  hA.union hB

theorem finite_cartesian_product {α β : Type*} {A : Set α} {B : Set β}
    (hA : A.Finite) (hB : B.Finite) : (A ×ˢ B).Finite :=
  hA.prod hB

theorem countable_iff_injects_into_nat (α : Type*) :
    Countable α ↔ ∃ f : α → ℕ, Injective f :=
  ⟨fun h ↦ h.exists_injective_nat, fun ⟨f, hf⟩ ↦ ⟨f, hf⟩⟩

theorem countable_iff_nat_surjects (α : Type*) [Nonempty α] :
    Countable α ↔ ∃ f : ℕ → α, Surjective f := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h.exists_injective_nat
    exact ⟨invFun f, invFun_surjective hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨invFun f, (rightInverse_invFun hf).injective⟩

theorem infinite_nat_subset_order_type {A : Set ℕ} (hA : A.Infinite) :
    Nonempty (ℕ ≃o A) := by
  have := hA.to_subtype
  exact ⟨Nat.Subtype.orderIsoOfNat A⟩

theorem countable_subset {α : Type*} {A B : Set α} (hB : B.Countable) (hAB : A ⊆ B) :
    A.Countable :=
  hB.mono hAB

theorem countable_union_of_countable {ι α : Type*} [Countable ι] (A : ι → Set α)
    (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable :=
  Set.countable_iUnion hA

theorem countable_finite_product {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, Countable (A i)] : Countable (∀ i, A i) :=
  inferInstance

theorem nat_product_countably_infinite : Nonempty ((ℕ × ℕ) ≃ ℕ) := by
  obtain ⟨f, hf⟩ := (countable_iff_injects_into_nat (ℕ × ℕ)).mp inferInstance
  exact Function.Embedding.antisymm ⟨f, hf⟩ ⟨fun n ↦ (n, 0), fun _ _ h ↦ congrArg Prod.fst h⟩

theorem binary_sequences_uncountable : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := (countable_iff_nat_surjects (ℕ → Bool)).mp h
  obtain ⟨n, hn⟩ := hf (fun i ↦ !(f i i))
  have hd := congrFun hn n
  cases hval : f n n <;> simp [hval] at hd

theorem cantor_no_surjection (α : Type*) (f : α → Set α) : ¬ Surjective f := by
  intro hf
  obtain ⟨x, hx⟩ := hf {x | x ∉ f x}
  have he : x ∈ f x ↔ x ∉ f x := by nth_rewrite 1 [hx]; rfl
  tauto

theorem cantor_no_injection (α : Type*) (f : Set α → α) : ¬ Injective f :=
  fun hf ↦ cantor_no_surjection α (invFun f) (invFun_surjective hf)

theorem schroeder_bernstein {α β : Type*} (f : α ↪ β) (g : β ↪ α) :
    Nonempty (α ≃ β) :=
  Function.Embedding.antisymm f g

end FiniteCountable

section RecursionChoice
variable {α : Type*}

theorem recursive_definition (a : α) (step : (n : ℕ) → (Fin (n + 1) → α) → α) :
    ∃! f : ℕ → α, f 0 = a ∧ ∀ n, f (n + 1) = step n (fun i ↦ f i) := by
  let f : ℕ → α := fun n ↦ Nat.strongRecOn n fun m prev ↦
    match m, prev with
    | 0, _ => a
    | k + 1, prev => step k (fun i ↦ prev i i.isLt)
  have h0 : f 0 = a := by rw [show f 0 = _ from Nat.strongRecOn_eq _ _]
  have hs (n : ℕ) : f (n + 1) = step n (fun i ↦ f i) := by
    exact Nat.strongRecOn_eq _ _
  refine ⟨f, ⟨h0, hs⟩, fun g hg ↦ funext fun n ↦ ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact hg.1.trans h0.symm
    | succ n =>
      rw [hg.2, hs]
      congr 1
      exact funext fun i ↦ ih i i.isLt

/-- Theorem 8.3, specifying the enumeration by its least-unused rule. -/
theorem least_unused_enumeration {A : Set ℕ} (hA : A.Infinite) :
    ∃! f : ℕ → ℕ, ∀ n, IsLeast {a ∈ A | ∀ i < n, f i ≠ a} (f n) := by
  have := hA.to_subtype
  let e := Nat.Subtype.orderIsoOfNat A
  let f : ℕ → ℕ := fun i ↦ e i
  have hf (n : ℕ) : IsLeast {a ∈ A | ∀ i < n, f i ≠ a} (f n) := by
    constructor
    · exact ⟨(e n).property, fun i hi ↦ (show f i < f n from e.strictMono hi).ne⟩
    · intro a ha
      let j := e.symm ⟨a, ha.1⟩
      have hj : f j = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha.1⟩)
      have hnj : n ≤ j := le_of_not_gt fun hlt ↦ ha.2 j hlt hj
      exact hj ▸ (show f n ≤ f j from e.monotone hnj)
  refine ⟨f, hf, fun g hg ↦ funext fun n ↦ ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hset : {a ∈ A | ∀ i < n, g i ≠ a} = {a ∈ A | ∀ i < n, f i ≠ a} := by
      ext a
      constructor
      · intro ha
        exact ⟨ha.1, fun i hi ↦ ih i hi ▸ ha.2 i hi⟩
      · intro ha
        exact ⟨ha.1, fun i hi ↦ (ih i hi).symm ▸ ha.2 i hi⟩
    exact (hset ▸ hg n).unique (hf n)

theorem choice_function {ι : Type*} (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) :
    ∃ f : ι → α, ∀ i, f i ∈ A i := by
  classical
  exact ⟨fun i ↦ (hA i).choose, fun i ↦ (hA i).choose_spec⟩

theorem infinite_iff_nat_embedding (α : Type*) :
    Infinite α ↔ Nonempty (ℕ ↪ α) :=
  ⟨fun _ ↦ ⟨Infinite.natEmbedding α⟩, fun ⟨f⟩ ↦ Infinite.of_injective f f.injective⟩

end RecursionChoice

section WellOrders

theorem finite_linear_order_initial_segment (α : Type*) [LinearOrder α] [Fintype α] :
    Nonempty (α ≃o Fin (Fintype.card α)) :=
  ⟨(Fintype.orderIsoFinOfCardEq α rfl).symm⟩

theorem well_ordering (α : Type*) : ∃ r : α → α → Prop, IsWellOrder α r := by
  obtain ⟨r, hr, _⟩ := Cardinal.exists_ord_eq α
  exact ⟨r, hr⟩

theorem transfinite_induction {α : Type*} {r : α → α → Prop} (hr : WellFounded r)
    {P : α → Prop} (h : ∀ a, (∀ b, r b a → P b) → P a) : ∀ a, P a :=
  fun a ↦ hr.induction a h

theorem omega_one_proper_sections_countable {o : Ordinal} (ho : o < ω₁) : (Iio o).Countable :=
  Cardinal.countable_Iio_of_lt_omega_one ho

theorem countable_subset_of_omega_one_bounded {A : Set Ordinal}
    (hA : A.Countable) (h : A ⊆ Iio ω₁) :
    ∃ b < ω₁, ∀ a ∈ A, a ≤ b := by
  have := hA.to_subtype
  exact ⟨⨆ a : A, (a : Ordinal), Ordinal.iSup_lt_omega_one (fun a : A ↦ h a.2),
    fun a ha ↦ Ordinal.le_iSup (fun x : A ↦ (x : Ordinal)) ⟨a, ha⟩⟩

theorem hausdorff_maximum_principle {α : Type*} {r : α → α → Prop} :
    ∃ A : Set α, IsMaxChain r A := by
  obtain ⟨A, hA, _⟩ := (show IsChain r (∅ : Set α) from IsChain.empty).exists_maxChain
  exact ⟨A, hA⟩

theorem zorn_maximal_element {α : Type*} [Preorder α]
    (h : ∀ A : Set α, IsChain (· ≤ ·) A → BddAbove A) : ∃ a : α, IsMax a :=
  zorn_le h

end WellOrders


theorem infinite_iff_equiv_proper_subset (α : Type*) :
    Infinite α ↔ ∃ S : Set α, S ⊂ univ ∧ Nonempty (α ≃ S) := by
  classical
  constructor
  · intro h
    let e := Infinite.natEmbedding α
    let f (x : α) : α := if hx : x ∈ range e then e (hx.choose + 1) else x
    have hr {x : α} (hx : x ∈ range e) : f x = e (hx.choose + 1) := dite_eq_left hx
    have hn {x : α} (hx : x ∉ range e) : f x = x := dite_eq_right hx
    have hf : Injective f := by
      intro x y hxy
      by_cases hx : x ∈ range e <;> by_cases hy : y ∈ range e
      · rw [hr hx, hr hy] at hxy
        have he : hx.choose = hy.choose := Nat.succ.inj (e.injective hxy)
        rw [← hx.choose_spec, ← hy.choose_spec, he]
      · rw [hr hx, hn hy] at hxy
        exact (hy ⟨_, hxy⟩).elim
      · rw [hn hx, hr hy] at hxy
        exact (hx ⟨_, hxy.symm⟩).elim
      · simpa [hn hx, hn hy] using hxy
    have hmiss : e 0 ∉ range f := by
      rintro ⟨x, hx⟩
      by_cases h : x ∈ range e
      · rw [hr h] at hx
        exact Nat.succ_ne_zero _ (e.injective hx)
      · rw [hn h] at hx
        exact h ⟨0, hx.symm⟩
    exact ⟨range f, ssubset_univ_iff.mpr (fun he ↦ hmiss (he ▸ mem_univ _)),
      ⟨Equiv.ofInjective f hf⟩⟩
  · rintro ⟨S, hS, ⟨e⟩⟩
    by_contra! h
    have : Finite α := h
    have hf := Finite.surjective_of_injective (Subtype.val_injective.comp e.injective)
    apply (ssubset_univ_iff.mp hS)
    apply eq_univ_of_forall
    intro a
    obtain ⟨x, hx⟩ := hf a
    exact hx ▸ (e x).property

theorem well_founded_recursion {α β : Type*} {r : α → α → Prop} (hr : WellFounded r)
    (step : ∀ a, (∀ b, r b a → β) → β) :
    ∃! f : α → β, ∀ a, f a = step a (fun b _ ↦ f b) := by
  refine ⟨hr.fix step, fun a ↦ hr.fix_eq step a, fun g hg ↦ funext fun a ↦ ?_⟩
  induction a using hr.induction with
  | h a ih =>
    rw [hg a, hr.fix_eq step a]
    congr 1
    exact funext fun b ↦ funext fun h ↦ ih b h

theorem omega_one_uncountable : ¬ Countable (Iio (ω₁ : Ordinal)) := by
  intro hc
  have ht := (Ordinal.ToType.mk (o := ω₁)).toEquiv.countable_iff.mp hc
  have h := Cardinal.mk_le_aleph0_iff.mpr ht
  rw [Cardinal.mk_toType, Ordinal.card_omega] at h
  exact Cardinal.aleph0_lt_aleph_one.not_ge h

theorem minimal_uncountable_well_order :
    ∃ Ω : Ordinal, (¬ Countable (Iio Ω)) ∧ ∀ o < Ω, (Iio o).Countable :=
  ⟨ω₁, omega_one_uncountable, fun _ ho ↦ omega_one_proper_sections_countable ho⟩

theorem kuratowski_maximal_set {α : Type*} (A : Set (Set α))
    (h : ∀ B ⊆ A, IsChain (· ⊆ ·) B → ⋃₀ B ∈ A) :
    ∃ b, Maximal (· ∈ A) b :=
  zorn_subset A fun B hBA hB ↦ ⟨⋃₀ B, h B hBA hB, fun _ hc ↦ subset_sUnion_of_mem hc⟩

theorem tukey_finite_character {α : Type*} (A : Set (Set α))
    (h : Order.IsOfFiniteCharacter A) (hne : A.Nonempty) :
    ∃ b, Maximal (· ∈ A) b := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, _, hb⟩ := h.exists_maximal ha
  exact ⟨b, hb⟩

end MunkresTopology.Chapter01
