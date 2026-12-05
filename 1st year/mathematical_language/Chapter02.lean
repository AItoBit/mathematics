import Std.Tactic

/-!
# Chapter 2. Conjuntos

Based on Miguel Delgado Pineda and María José Muñoz Bouzo,
*Lenguaje matemático, conjuntos y números* (2010), pp. 33–73.
The five sections and the proposed exercises use predicate sets. The interval
and radical-domain proofs state their ordered scalar hypotheses explicitly.
Graphical exercises are given by exact coordinate descriptions.

Run with Lean 4.19.0 using `lean mathematical_language/Chapter02.lean`.
-/

namespace MathematicalLanguage.Chapter02

universe u v w t

/-- Sets of elements of a fixed ambient type, represented by their predicates. -/
abbrev Set (α : Type u) := α → Prop

namespace Set

variable {α : Type u} {β : Type v} {ι : Type w}

instance : Membership α (Set α) := ⟨fun A x => A x⟩
instance : HasSubset (Set α) := ⟨fun A B => ∀ ⦃x⦄, x ∈ A → x ∈ B⟩
instance : EmptyCollection (Set α) := ⟨fun _ => False⟩
instance : Singleton α (Set α) := ⟨fun a x => x = a⟩
instance : Insert α (Set α) := ⟨fun a A x => x = a ∨ x ∈ A⟩
instance : Union (Set α) := ⟨fun A B x => x ∈ A ∨ x ∈ B⟩
instance : Inter (Set α) := ⟨fun A B x => x ∈ A ∧ x ∈ B⟩
instance : SDiff (Set α) := ⟨fun A B x => x ∈ A ∧ x ∉ B⟩

def univ : Set α := fun _ => True
def compl (A : Set α) : Set α := fun x => x ∉ A
def symmDiff (A B : Set α) : Set α := (A \ B) ∪ (B \ A)
def powerset (A : Set α) : Set (Set α) := fun B => B ⊆ A
def restrict (U : Set α) (P : α → Prop) : Set α := fun x => x ∈ U ∧ P x
def iUnion (F : ι → Set α) : Set α := fun x => ∃ i, x ∈ F i
def iInter (F : ι → Set α) : Set α := fun x => ∀ i, x ∈ F i
def sUnion (F : Set (Set α)) : Set α := fun x => ∃ A ∈ F, x ∈ A
def sInter (F : Set (Set α)) : Set α := fun x => ∀ A ∈ F, x ∈ A
def prod (A : Set α) (B : Set β) : Set (α × β) := fun p => p.1 ∈ A ∧ p.2 ∈ B
def pi {β : ι → Type v} (A : ∀ i, Set (β i)) : Set (∀ i, β i) :=
  fun x => ∀ i, x i ∈ A i

local postfix:max "ᶜ" => compl
local infixr:80 " ×ˢ " => prod
local prefix:max "𝒫 " => powerset

theorem ext {A B : Set α} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  funext fun x => propext (h x)

theorem ext_iff {A B : Set α} : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B :=
  ⟨fun h _ => by rw [h], ext⟩

@[simp] theorem mem_univ (x : α) : x ∈ (univ : Set α) := trivial
@[simp] theorem not_mem_empty (x : α) : x ∉ (∅ : Set α) := id
@[simp] theorem mem_singleton {x a : α} : x ∈ ({a} : Set α) ↔ x = a := Iff.rfl
@[simp] theorem mem_insert {x a : α} {A : Set α} :
    x ∈ insert a A ↔ x = a ∨ x ∈ A := Iff.rfl
@[simp] theorem mem_union {x : α} {A B : Set α} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := Iff.rfl
@[simp] theorem mem_inter {x : α} {A B : Set α} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl
@[simp] theorem mem_sdiff {x : α} {A B : Set α} : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := Iff.rfl
@[simp] theorem mem_compl {x : α} {A : Set α} : x ∈ Aᶜ ↔ x ∉ A := Iff.rfl
@[simp] theorem mem_symmDiff {x : α} {A B : Set α} :
    x ∈ symmDiff A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := Iff.rfl
@[simp] theorem mem_powerset {A B : Set α} : B ∈ 𝒫 A ↔ B ⊆ A := Iff.rfl
@[simp] theorem mem_restrict {U : Set α} {P : α → Prop} {x : α} :
    x ∈ restrict U P ↔ x ∈ U ∧ P x := Iff.rfl
@[simp] theorem mem_iUnion {F : ι → Set α} {x : α} :
    x ∈ iUnion F ↔ ∃ i, x ∈ F i := Iff.rfl
@[simp] theorem mem_iInter {F : ι → Set α} {x : α} :
    x ∈ iInter F ↔ ∀ i, x ∈ F i := Iff.rfl
@[simp] theorem mem_prod {A : Set α} {B : Set β} {p : α × β} :
    p ∈ A ×ˢ B ↔ p.1 ∈ A ∧ p.2 ∈ B := Iff.rfl

theorem subset_refl (A : Set α) : A ⊆ A := fun _ h => h

theorem subset_trans {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C :=
  fun _ h => hBC (hAB h)

theorem eq_iff_mutual_subset {A B : Set α} : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  · rintro rfl
    exact ⟨subset_refl _, subset_refl _⟩
  · intro ⟨hAB, hBA⟩
    exact ext fun _ => ⟨fun hx => hAB hx, fun hx => hBA hx⟩

theorem empty_subset (A : Set α) : ∅ ⊆ A := fun _ h => False.elim h

theorem eq_empty_iff (A : Set α) : A = ∅ ↔ ∀ x, x ∉ A :=
  ⟨fun h x => h ▸ not_mem_empty x, fun h => ext fun x => ⟨h x, False.elim⟩⟩

theorem ne_empty_iff (A : Set α) : A ≠ ∅ ↔ ∃ x, x ∈ A := by
  classical
  rw [ne_eq, eq_empty_iff]
  simp

-- §2.1. Predicates and bounded quantifiers.
theorem restrict_subset (U : Set α) (P : α → Prop) : restrict U P ⊆ U := fun _ h => h.1

theorem restrict_eq_iff {U : Set α} {P Q : α → Prop} :
    restrict U P = restrict U Q ↔ ∀ x ∈ U, P x ↔ Q x := by
  constructor
  · intro h x hx
    exact ⟨fun hp => ((ext_iff.mp h x).mp ⟨hx, hp⟩).2,
      fun hq => ((ext_iff.mp h x).mpr ⟨hx, hq⟩).2⟩
  · intro h
    exact ext fun x => ⟨fun ⟨hx, hp⟩ => ⟨hx, (h x hx).mp hp⟩,
      fun ⟨hx, hq⟩ => ⟨hx, (h x hx).mpr hq⟩⟩

theorem restrict_mem_eq {A U : Set α} (h : A ⊆ U) :
    restrict U (fun x => x ∈ A) = A :=
  ext fun _ => ⟨And.right, fun hx => ⟨h hx, hx⟩⟩

theorem forall_iff_restrict_eq (U : Set α) (P : α → Prop) :
    (∀ x ∈ U, P x) ↔ restrict U P = U :=
  ⟨fun h => ext fun x => ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩,
    fun h x hx => ((ext_iff.mp h x).mpr hx).2⟩

theorem exists_iff_restrict_ne_empty (U : Set α) (P : α → Prop) :
    (∃ x ∈ U, P x) ↔ restrict U P ≠ ∅ := (ne_empty_iff _).symm

theorem not_forall_mem_iff (U : Set α) (P : α → Prop) :
    (¬ ∀ x ∈ U, P x) ↔ ∃ x ∈ U, ¬ P x := by
  classical
  constructor
  · intro h
    by_cases he : ∃ x ∈ U, ¬ P x
    · exact he
    · exact False.elim (h fun x hx => Classical.byContradiction fun hp => he ⟨x, hx, hp⟩)
  · rintro ⟨x, hx, hp⟩ h
    exact hp (h x hx)

theorem not_exists_mem_iff (U : Set α) (P : α → Prop) :
    (¬ ∃ x ∈ U, P x) ↔ ∀ x ∈ U, ¬ P x :=
  ⟨fun h x hx hp => h ⟨x, hx, hp⟩, fun h ⟨x, hx, hp⟩ => h x hx hp⟩

theorem false_predicate_empty (U : Set α) (P : α → Prop) :
    restrict U (fun x => P x ∧ ¬ P x) = ∅ :=
  (eq_empty_iff _).mpr fun _ h => h.2.2 h.2.1

theorem relative_compl_restrict (U : Set α) (P : α → Prop) :
    U \ restrict U P = restrict U (fun x => ¬ P x) :=
  ext fun _ => ⟨fun ⟨hu, hp⟩ => ⟨hu, fun hp' => hp ⟨hu, hp'⟩⟩,
    fun ⟨hu, hp⟩ => ⟨hu, fun h => hp h.2⟩⟩

theorem empty_mem_powerset (A : Set α) : ∅ ∈ 𝒫 A := empty_subset A
theorem self_mem_powerset (A : Set α) : A ∈ 𝒫 A := subset_refl A

theorem powerset_empty : 𝒫 (∅ : Set α) = ({∅} : Set (Set α)) := by
  apply ext
  intro B
  exact ⟨fun h => (eq_empty_iff B).mpr fun _ hb => h hb,
    fun h => by
      change B = ∅ at h
      subst B
      exact empty_subset _⟩

-- §2.2–2.3. Set operations and their Boolean laws.
theorem subset_union_left (A B : Set α) : A ⊆ A ∪ B := fun _ h => Or.inl h
theorem subset_union_right (A B : Set α) : B ⊆ A ∪ B := fun _ h => Or.inr h
theorem inter_subset_left (A B : Set α) : A ∩ B ⊆ A := fun _ h => h.1
theorem inter_subset_right (A B : Set α) : A ∩ B ⊆ B := fun _ h => h.2

theorem union_eq_right_iff {A B : Set α} : A ∪ B = B ↔ A ⊆ B := by
  constructor
  · intro h x hx
    have hmem : x ∈ A ∪ B := Or.inl hx
    rwa [h] at hmem
  · intro h
    exact ext fun _ => ⟨fun hx => Or.elim hx (fun ha => h ha) id, Or.inr⟩

theorem inter_eq_left_iff {A B : Set α} : A ∩ B = A ↔ A ⊆ B := by
  constructor
  · intro h x hx
    have hmem : x ∈ A ∩ B := h.symm ▸ hx
    exact hmem.2
  · intro h
    exact ext fun _ => ⟨And.left, fun hx => ⟨hx, h hx⟩⟩

theorem union_idem (A : Set α) : A ∪ A = A := ext fun _ => by simp
theorem inter_idem (A : Set α) : A ∩ A = A := ext fun _ => by simp
theorem union_comm (A B : Set α) : A ∪ B = B ∪ A := ext fun _ => or_comm
theorem inter_comm (A B : Set α) : A ∩ B = B ∩ A := ext fun _ => and_comm
theorem union_assoc (A B C : Set α) : (A ∪ B) ∪ C = A ∪ (B ∪ C) :=
  ext fun _ => or_assoc
theorem inter_assoc (A B C : Set α) : (A ∩ B) ∩ C = A ∩ (B ∩ C) :=
  ext fun _ => and_assoc
theorem inter_union_distrib (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) :=
  ext fun _ => and_or_left
theorem union_inter_distrib (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) :=
  ext fun _ => or_and_left

theorem union_empty (A : Set α) : A ∪ ∅ = A := ext fun _ => by simp [not_mem_empty]
theorem inter_empty (A : Set α) : A ∩ ∅ = ∅ := ext fun _ => by simp [not_mem_empty]
theorem union_univ (A : Set α) : A ∪ univ = univ := ext fun _ => by simp
theorem inter_univ (A : Set α) : A ∩ univ = A := ext fun _ => by simp
theorem inter_compl (A : Set α) : A ∩ Aᶜ = ∅ :=
  ext fun _ => ⟨fun ⟨ha, hn⟩ => hn ha, False.elim⟩
theorem union_compl (A : Set α) : A ∪ Aᶜ = univ :=
  ext fun x => ⟨fun _ => trivial, fun _ => Classical.em (x ∈ A)⟩
theorem compl_compl (A : Set α) : (Aᶜ)ᶜ = A :=
  ext fun _ => ⟨Classical.byContradiction, fun h hn => hn h⟩
theorem compl_empty : (∅ : Set α)ᶜ = univ := ext fun _ => ⟨fun _ => trivial, fun _ => id⟩
theorem compl_univ : (univ : Set α)ᶜ = ∅ :=
  ext fun _ => ⟨fun h => h trivial, False.elim⟩
theorem compl_union (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ :=
  ext fun _ => not_or
theorem compl_inter (A B : Set α) : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  classical
  apply ext
  intro x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

def Disjoint (A B : Set α) : Prop := A ∩ B = ∅

theorem relative_compl_inter {A U B : Set α} (h : A ⊆ U) : A \ B = A ∩ (U \ B) :=
  ext fun _ => ⟨fun ⟨ha, hb⟩ => ⟨ha, h ha, hb⟩, fun ⟨ha, _, hb⟩ => ⟨ha, hb⟩⟩

theorem sdiff_inter_left (A B : Set α) : A \ B = A \ (A ∩ B) :=
  ext fun _ => ⟨fun ⟨ha, hb⟩ => ⟨ha, hb ∘ And.right⟩, fun ⟨ha, hn⟩ => ⟨ha, fun hb => hn ⟨ha, hb⟩⟩⟩

theorem symmDiff_eq_sdiff (A B : Set α) : symmDiff A B = (A ∪ B) \ (A ∩ B) := by
  apply ext
  intro x
  constructor
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨Or.inl ha, hb ∘ And.right⟩
    · exact ⟨Or.inr hb, ha ∘ And.left⟩
  · rintro ⟨ha | hb, hn⟩
    · exact Or.inl ⟨ha, fun hb => hn ⟨ha, hb⟩⟩
    · exact Or.inr ⟨hb, fun ha => hn ⟨ha, hb⟩⟩

theorem sdiff_eq_symmDiff_inter (A B : Set α) : A \ B = symmDiff A (A ∩ B) := by
  apply ext
  intro x
  constructor
  · rintro ⟨ha, hb⟩
    exact Or.inl ⟨ha, hb ∘ And.right⟩
  · rintro (⟨ha, hn⟩ | ⟨h, hn⟩)
    · exact ⟨ha, fun hb => hn ⟨ha, hb⟩⟩
    · exact False.elim (hn h.1)

theorem split_relative {A B U : Set α} (h : A ⊆ U) :
    (A ∩ B) ∪ (A ∩ (U \ B)) = A := by
  apply ext
  intro x
  exact ⟨fun hx => Or.elim hx And.left And.left,
    fun ha => (Classical.em (x ∈ B)).elim
      (fun hb => Or.inl ⟨ha, hb⟩) (fun hb => Or.inr ⟨ha, h ha, hb⟩)⟩

theorem iUnion_eq_sUnion (F : ι → Set α) :
    iUnion F = sUnion (fun A => ∃ i, F i = A) := by
  apply ext
  intro x
  exact ⟨fun ⟨i, hx⟩ => ⟨F i, ⟨i, rfl⟩, hx⟩,
    fun ⟨_, ⟨i, hi⟩, hx⟩ => ⟨i, hi.symm ▸ hx⟩⟩

theorem iInter_eq_sInter (F : ι → Set α) :
    iInter F = sInter (fun A => ∃ i, F i = A) := by
  apply ext
  intro x
  exact ⟨fun h _ ⟨i, hi⟩ => hi ▸ h i, fun h i => h _ ⟨i, rfl⟩⟩

theorem inter_iUnion (A : Set α) (F : ι → Set α) :
    A ∩ iUnion F = iUnion (fun i => A ∩ F i) :=
  ext fun _ => ⟨fun ⟨ha, i, hf⟩ => ⟨i, ha, hf⟩, fun ⟨i, ha, hf⟩ => ⟨ha, i, hf⟩⟩

-- §2.4. Ordered pairs, products, and indexed tuples.
theorem pair_eq_iff {a a' : α} {b b' : β} : (a, b) = (a', b') ↔ a = a' ∧ b = b' := by
  simp

theorem prod_mono {A A' : Set α} {B B' : Set β} (ha : A ⊆ A') (hb : B ⊆ B') :
    A ×ˢ B ⊆ A' ×ˢ B' := fun _ h => ⟨ha h.1, hb h.2⟩

theorem union_prod (A A' : Set α) (B : Set β) :
    (A ∪ A') ×ˢ B = (A ×ˢ B) ∪ (A' ×ˢ B) :=
  ext fun _ => or_and_right

theorem prod_union (A : Set α) (B B' : Set β) :
    A ×ˢ (B ∪ B') = (A ×ˢ B) ∪ (A ×ˢ B') :=
  ext fun _ => and_or_left

theorem inter_prod (A A' : Set α) (B : Set β) :
    (A ∩ A') ×ˢ B = (A ×ˢ B) ∩ (A' ×ˢ B) :=
  ext fun _ => ⟨fun ⟨⟨ha, ha'⟩, hb⟩ => ⟨⟨ha, hb⟩, ha', hb⟩,
    fun ⟨⟨ha, hb⟩, ha', _⟩ => ⟨⟨ha, ha'⟩, hb⟩⟩

theorem prod_inter (A : Set α) (B B' : Set β) :
    A ×ˢ (B ∩ B') = (A ×ˢ B) ∩ (A ×ˢ B') :=
  ext fun _ => ⟨fun ⟨ha, hb, hb'⟩ => ⟨⟨ha, hb⟩, ha, hb'⟩,
    fun ⟨⟨ha, hb⟩, _, hb'⟩ => ⟨ha, hb, hb'⟩⟩

theorem prod_empty_iff (A : Set α) (B : Set β) :
    A ×ˢ B = ∅ ↔ A = ∅ ∨ B = ∅ := by
  classical
  constructor
  · intro h
    by_cases ha : A = ∅
    · exact Or.inl ha
    · obtain ⟨a, hA⟩ := (ne_empty_iff A).mp ha
      exact Or.inr ((eq_empty_iff B).mpr fun b hB => (eq_empty_iff _).mp h (a, b) ⟨hA, hB⟩)
  · rintro (ha | hb)
    · exact (eq_empty_iff _).mpr fun _ hp => (eq_empty_iff A).mp ha _ hp.1
    · exact (eq_empty_iff _).mpr fun _ hp => (eq_empty_iff B).mp hb _ hp.2

theorem prod_not_commutative :
    ({0} : Set Nat) ×ˢ ({1} : Set Nat) ≠ ({1} : Set Nat) ×ˢ ({0} : Set Nat) := by
  intro h
  have hmem : (0, 1) ∈ ({0} : Set Nat) ×ˢ ({1} : Set Nat) := ⟨rfl, rfl⟩
  rw [h] at hmem
  exact (by decide : (0 : Nat) ≠ 1) hmem.1

def prod3 {γ : Type w} (A : Set α) (B : Set β) (C : Set γ) : Set (α × β × γ) :=
  A ×ˢ (B ×ˢ C)

theorem mem_prod3 {γ : Type w} {A : Set α} {B : Set β} {C : Set γ} {x : α} {y : β} {z : γ} :
    (x, y, z) ∈ prod3 A B C ↔ x ∈ A ∧ y ∈ B ∧ z ∈ C := Iff.rfl

end Set

local postfix:max "ᶜ" => Set.compl
local infixr:80 " ×ˢ " => Set.prod
local prefix:max "𝒫 " => Set.powerset

-- §2.5. Predicates on pairs and their graphs.
abbrev Relation (α : Type u) (β : Type v) := α → β → Prop

namespace Relation

variable {α : Type u} {β : Type v} {γ : Type w}

def graph (R : Relation α β) : Set (α × β) := fun p => R p.1 p.2
def ofGraph (G : Set (α × β)) : Relation α β := fun x y => (x, y) ∈ G

def restrict (A : Set α) (B : Set β) (R : Relation α β) : Relation α β :=
  fun x y => x ∈ A ∧ y ∈ B ∧ R x y

theorem graph_restrict (A : Set α) (B : Set β) (R : Relation α β) :
    graph (restrict A B R) = (A ×ˢ B) ∩ graph R :=
  Set.ext fun _ => ⟨fun ⟨ha, hb, hr⟩ => ⟨⟨ha, hb⟩, hr⟩,
    fun ⟨⟨ha, hb⟩, hr⟩ => ⟨ha, hb, hr⟩⟩

theorem graph_ofGraph (G : Set (α × β)) : graph (ofGraph G) = G :=
  Set.ext fun ⟨_, _⟩ => Iff.rfl

theorem ofGraph_graph (R : Relation α β) : ofGraph (graph R) = R := rfl

def inv (R : Relation α β) : Relation β α := fun y x => R x y
def imageAt (R : Relation α β) (x : α) : Set β := R x
def preimageAt (R : Relation α β) (y : β) : Set α := fun x => R x y
def domain (R : Relation α β) : Set α := fun x => ∃ y, R x y
def range (R : Relation α β) : Set β := fun y => ∃ x, R x y

def comp (S : Relation β γ) (R : Relation α β) : Relation α γ :=
  fun x z => ∃ y, R x y ∧ S y z

theorem inv_inv (R : Relation α β) : inv (inv R) = R := rfl
theorem preimageAt_eq_inv_imageAt (R : Relation α β) (y : β) :
    preimageAt R y = imageAt (inv R) y := rfl
theorem domain_inv (R : Relation α β) : domain (inv R) = range R := rfl
theorem range_inv (R : Relation α β) : range (inv R) = domain R := rfl

theorem comp_restrict (A : Set α) (B : Set β) (C : Set γ)
    (R : Relation α β) (S : Relation β γ) (x : α) (z : γ) :
    comp (restrict B C S) (restrict A B R) x z ↔
      x ∈ A ∧ z ∈ C ∧ ∃ y ∈ B, R x y ∧ S y z :=
  ⟨fun ⟨y, ⟨ha, hb, hr⟩, _, hc, hs⟩ => ⟨ha, hc, y, hb, hr, hs⟩,
    fun ⟨ha, hc, y, hb, hr, hs⟩ => ⟨y, ⟨ha, hb, hr⟩, hb, hc, hs⟩⟩

theorem comp_assoc {δ : Type t} (T : Relation γ δ) (S : Relation β γ) (R : Relation α β) :
    comp T (comp S R) = comp (comp T S) R := by
  funext x z
  apply propext
  exact ⟨fun ⟨c, ⟨b, hr, hs⟩, ht⟩ => ⟨b, hr, c, hs, ht⟩,
    fun ⟨b, hr, c, hs, ht⟩ => ⟨c, ⟨b, hr, hs⟩, ht⟩⟩

theorem inv_comp (S : Relation β γ) (R : Relation α β) :
    inv (comp S R) = comp (inv R) (inv S) := by
  funext z x
  apply propext
  exact ⟨fun ⟨y, hr, hs⟩ => ⟨y, hs, hr⟩, fun ⟨y, hs, hr⟩ => ⟨y, hr, hs⟩⟩

end Relation

namespace FinitePowersets

variable {α : Type u}

/-- A set given by listing its elements. -/
def ofList (xs : List α) : Set α := fun x => x ∈ xs

@[simp] theorem mem_ofList {xs : List α} {x : α} :
    x ∈ ofList xs ↔ x ∈ xs := Iff.rfl

theorem forall_list_cons (a : α) (as : List α) (P : α → Prop) :
    (∀ x ∈ ofList (a :: as), P x) ↔ P a ∧ ∀ x ∈ ofList as, P x := by
  simp only [mem_ofList, List.mem_cons]
  constructor
  · intro h
    exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨ha, hs⟩ x (rfl | hx)
    · exact ha
    · exact hs x hx

theorem exists_list_cons (a : α) (as : List α) (P : α → Prop) :
    (∃ x ∈ ofList (a :: as), P x) ↔ P a ∨ ∃ x ∈ ofList as, P x := by
  simp only [mem_ofList, List.mem_cons]
  constructor
  · rintro ⟨x, rfl | hx, hp⟩
    · exact Or.inl hp
    · exact Or.inr ⟨x, hx, hp⟩
  · rintro (ha | ⟨x, hx, hp⟩)
    · exact ⟨a, Or.inl rfl, ha⟩
    · exact ⟨x, Or.inr hx, hp⟩

theorem pair_order_irrelevant (a b : α) : ofList [a, b] = ofList [b, a] :=
  Set.ext fun _ => by simp [or_comm]

theorem pair_repeat_irrelevant (a b : α) : ofList [a, a, b] = ofList [a, b] :=
  Set.ext fun _ => by simp [or_assoc, ← or_assoc]

/-- Enumerate all subsets by either omitting or taking the head of the list. -/
def subsets : List α → List (Set α)
  | [] => [∅]
  | a :: as => subsets as ++ (subsets as).map (insert a)

theorem subsets_length (xs : List α) : (subsets xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [subsets, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_subsets_iff (xs : List α) (A : Set α) : A ∈ subsets xs ↔ A ⊆ ofList xs := by
  classical
  induction xs generalizing A with
  | nil =>
    simp only [subsets, List.mem_singleton]
    constructor
    · rintro rfl x hx
      exact False.elim hx
    · intro h
      exact (Set.eq_empty_iff A).mpr fun x hx => List.not_mem_nil (h hx)
  | cons a as ih =>
    simp only [subsets, List.mem_append, List.mem_map]
    constructor
    · intro h x hx
      rcases h with h | ⟨B, hB, rfl⟩
      · exact List.mem_cons.mpr (Or.inr ((ih A).mp h hx))
      · rcases Set.mem_insert.mp hx with rfl | hx
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr ((ih B).mp hB hx))
    · intro h
      by_cases ha : a ∈ A
      · let B : Set α := A \ ({a} : Set α)
        have hB : B ⊆ ofList as := by
          intro x hx
          exact (List.mem_cons.mp (h hx.1)).resolve_left hx.2
        refine Or.inr ⟨B, (ih B).mpr hB, Set.ext ?_⟩
        intro x
        constructor
        · rintro (rfl | hx)
          · exact ha
          · exact hx.1
        · intro hx
          by_cases he : x = a
          · exact Or.inl he
          · exact Or.inr ⟨hx, he⟩
      · exact Or.inl ((ih A).mpr fun _ hx =>
          (List.mem_cons.mp (h hx)).resolve_left fun he => ha (he ▸ hx))

/-- For a duplicate-free list of n elements, the enumeration has no repeated subsets. -/
theorem subsets_nodup (xs : List α) (hxs : xs.Nodup) : (subsets xs).Nodup := by
  induction xs with
  | nil => simp [subsets]
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hxs
    have absent {A : Set α} (h : A ∈ subsets as) : a ∉ A :=
      fun hx => ha ((mem_subsets_iff as A).mp h hx)
    change (subsets as ++ (subsets as).map (insert a)).Pairwise (· ≠ ·)
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨ih has, ?_, ?_⟩
    · apply List.Pairwise.imp_of_mem (l := subsets as) (R := (· ≠ ·)) ?_ (ih has)
      intro A B hA hB hne heq
      apply hne
      apply Set.ext
      intro x
      have hAB := Set.ext_iff.mp heq x
      simp only [Set.mem_insert] at hAB
      constructor
      · intro hx
        apply (hAB.mp (Or.inr hx)).resolve_left
        exact fun eq => absent hA (eq ▸ hx)
      · intro hx
        apply (hAB.mpr (Or.inr hx)).resolve_left
        exact fun eq => absent hB (eq ▸ hx)
    · intro A hA _ hB he
      obtain ⟨B, _, rfl⟩ := List.mem_map.mp hB
      exact absent hA (he.symm ▸ (Set.mem_insert.mpr (Or.inl rfl) : a ∈ insert a B))

theorem powerset_cardinality (xs : List α) (hxs : xs.Nodup) :
    (subsets xs).Nodup ∧ (subsets xs).length = 2 ^ xs.length ∧
      (∀ A, A ∈ subsets xs ↔ A ∈ 𝒫 (ofList xs)) :=
  ⟨subsets_nodup xs hxs, subsets_length xs, mem_subsets_iff xs⟩

theorem powerset_pair (a b : α) :
    𝒫 (ofList [a, b]) = ofList [∅, {b}, {a}, ofList [a, b]] := by
  have h₁ : (insert b (∅ : Set α)) = {b} := Set.ext fun _ => by simp [Set.not_mem_empty]
  have h₂ : (insert a (∅ : Set α)) = {a} := Set.ext fun _ => by simp [Set.not_mem_empty]
  have h₃ : (insert a ({b} : Set α)) = ofList [a, b] := Set.ext fun _ => by simp
  apply Set.ext
  intro A
  rw [Set.mem_powerset, ← mem_subsets_iff]
  change A ∈ [∅, insert b ∅, insert a ∅, insert a (insert b ∅)] ↔
    A ∈ ofList [∅, {b}, {a}, ofList [a, b]]
  rw [h₁, h₂, h₃]
  rfl

end FinitePowersets

namespace InductionExamples

theorem successor_ne_zero (n : Nat) : n.succ ≠ 0 := Nat.succ_ne_zero n
theorem successor_injective {m n : Nat} (h : m.succ = n.succ) : m = n := Nat.succ.inj h

theorem induction_from {P : Nat → Prop} (a : Nat) (base : P a)
    (step : ∀ n, a ≤ n → P n → P (n + 1)) : ∀ n, a ≤ n → P n := by
  have h : ∀ k, P (a + k) := by
    intro k
    induction k with
    | zero => exact base
    | succ k ih => exact step (a + k) (by omega) ih
  intro n hn
  have he : a + (n - a) = n := by omega
  simpa only [he] using h (n - a)

theorem strong_induction {P : Nat → Prop}
    (step : ∀ n, (∀ k, k < n → P k) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n step

/-- The sum of k / 2^k from k = 0 to n, scaled by 2^n to keep it integral. -/
def weightedSumNumerator : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * weightedSumNumerator n + (n + 1)

theorem exercise_2_6 (n : Nat) : weightedSumNumerator n + (n + 2) = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weightedSumNumerator, Nat.pow_succ]
    omega

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_eq_product (n : Nat) :
    factorial n = ((List.range n).map Nat.succ).foldl (· * ·) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorial, List.range_succ, List.map_append, List.foldl_append, ← ih]
    simp [Nat.mul_comm]

theorem no_list_contains_every_nat (xs : List Nat) : ¬ ∀ n, n ∈ xs := by
  have sum_bound : ∀ (xs : List Nat) n, n ∈ xs → n ≤ xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
      intro n h
      rcases List.mem_cons.mp h with rfl | hm
      · simp [List.sum_cons]
      · have hle := ih n hm
        simp only [List.sum_cons]
        omega
  exact fun h => Nat.not_succ_le_self _ (sum_bound xs _ (h (xs.sum + 1)))

theorem positive_powers_of_two_even (n : Nat) : 2 ∣ (2 : Nat) ^ (n + 1) := by
  rw [Nat.pow_succ]
  exact Nat.dvd_mul_left _ _

def fibonacci : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibonacci (n + 1) + fibonacci n

-- The recurrence gives 13 and 21 after 8, correcting the printed example.
theorem fibonacci_example :
    (List.range 9).map fibonacci = [0, 1, 1, 2, 3, 5, 8, 13, 21] := rfl

def arithmetic (x d : Int) : Nat → Int
  | 0 => x
  | n + 1 => arithmetic x d n + d

theorem arithmetic_closed (x d : Int) (n : Nat) : arithmetic x d n = x + d * (n : Int) := by
  induction n with
  | zero => simp [arithmetic]
  | succ n ih => simp [arithmetic, ih, Int.natCast_succ, Int.mul_add, Int.add_assoc]

def geometric (x r : Int) : Nat → Int
  | 0 => x
  | n + 1 => geometric x r n * r

theorem geometric_closed (x r : Int) (n : Nat) : geometric x r n = x * r ^ n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih => simp [geometric, ih, Int.pow_succ, Int.mul_assoc]

end InductionExamples

namespace SetTheoryComments

/-- The diagonal subset differs from every subset selected by the alleged enumeration. -/
theorem cantor {α : Type u} (enumerate : α → Set α) :
    ¬ ∀ A : Set α, ∃ a, enumerate a = A := by
  intro surj
  let diagonal : Set α := fun x => x ∉ enumerate x
  obtain ⟨a, ha⟩ := surj diagonal
  have h : a ∈ enumerate a ↔ a ∉ enumerate a := Set.ext_iff.mp ha a
  have hn : a ∉ enumerate a := fun hp => h.mp hp hp
  exact hn (h.mpr hn)

/-- Russell's contradiction for an arbitrary untyped membership relation. -/
theorem russell {α : Type u} (member : Relation α α) :
    ¬ ∃ r, ∀ x, member x r ↔ ¬ member x x := by
  rintro ⟨r, hr⟩
  have h := hr r
  have hn : ¬ member r r := fun hp => h.mp hp hp
  exact hn (h.mpr hn)

theorem barber {α : Type u} (shaves : Relation α α) :
    ¬ ∃ b, ∀ x, shaves b x ↔ ¬ shaves x x :=
  russell (Relation.inv shaves)

-- The order of mixed quantifiers matters, as in the example on p. 64.
def example_2_46 (x : Fin 3) (y : Fin 2) : Prop :=
  (x.val = 1 ∧ y.val = 1) ∨ (x.val ≠ 1 ∧ y.val = 0)

theorem example_2_46_every_row :
    ∀ x, ∃ y, example_2_46 x y := by
  intro x
  by_cases h : x.val = 1
  · exact ⟨1, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨0, Or.inr ⟨h, rfl⟩⟩

theorem example_2_46_no_universal_column :
    ¬ ∃ y, ∀ x, example_2_46 x y := by
  rintro ⟨y, hy⟩
  have h₀ : y.val = 0 := by simpa [example_2_46] using hy 0
  have h₁ : y.val = 1 := by simpa [example_2_46] using hy 1
  omega

theorem example_2_48 {α : Type u} {β : Type v} (R : Relation α β) :
    (¬ ∃ x, ∀ y, R x y) ↔ ∀ x, ∃ y, ¬ R x y := by
  classical
  simp

end SetTheoryComments

namespace FurtherExamples

/-- Exercise 2.13. When the two elements are distinct the second powerset has 16 elements. -/
theorem second_powerset_pair {α : Type u} {a b : α} (hab : a ≠ b) :
    let representatives := FinitePowersets.subsets (FinitePowersets.subsets [a, b])
    representatives.Nodup ∧ representatives.length = 16 ∧
      ∀ A, A ∈ representatives ↔ A ∈ 𝒫 (𝒫 (FinitePowersets.ofList [a, b])) := by
  have hlist : ([a, b] : List α).Nodup := by
    simp [List.nodup_cons, hab]
  obtain ⟨hmain, hlen, hmem⟩ := FinitePowersets.powerset_cardinality [a, b] hlist
  obtain ⟨hsub, hcount, hall⟩ :=
    FinitePowersets.powerset_cardinality (FinitePowersets.subsets [a, b]) hmain
  have heq : FinitePowersets.ofList (FinitePowersets.subsets [a, b]) =
      𝒫 (FinitePowersets.ofList [a, b]) := Set.ext hmem
  exact ⟨hsub, by simpa only [hlen] using hcount, by simpa only [heq] using hall⟩

theorem power_zero_not_even : ¬ 2 ∣ (2 : Nat) ^ 0 := by decide

/-- Example 2.17. Factoring the difference of squares gives the union of two lines. -/
theorem difference_of_squares_graph {R : Type u} [Mul R] [Add R] [Sub R] [OfNat R 0]
    (factor : ∀ x y : R, x * x - y * y = (x - y) * (x + y))
    (zero_product : ∀ x y : R, x * y = 0 ↔ x = 0 ∨ y = 0) :
    (fun p : R × R => p.1 * p.1 - p.2 * p.2 = 0) =
      ((fun p : R × R => p.1 - p.2 = 0) ∪ (fun p : R × R => p.1 + p.2 = 0)) := by
  apply Set.ext
  intro p
  change p.1 * p.1 - p.2 * p.2 = 0 ↔ p.1 - p.2 = 0 ∨ p.1 + p.2 = 0
  rw [factor, zero_product]

/-- Example 2.21. The same linear form cannot take two distinct values at one point. -/
theorem parallel_planes_disjoint {R : Type u} (linearForm : R × R × R → R)
    {a b : R} (hab : a ≠ b) :
    Set.Disjoint (fun p => linearForm p = a) (fun p => linearForm p = b) :=
  (Set.eq_empty_iff _).mpr fun _ ⟨ha, hb⟩ => hab (ha.symm.trans hb)

def parabola {R : Type u} [Mul R] : Relation R R :=
  fun x y => x = y * y

/-- Example 2.42. The inverse fibre of the parabola is a singleton. -/
theorem parabola_preimage {R : Type u} [Mul R] (y : R) :
    Relation.preimageAt parabola y = ({y * y} : Set R) :=
  Set.ext fun _ => Iff.rfl

def unitCircle {R : Type u} [Mul R] [Add R] [OfNat R 1] : Relation R R :=
  fun x y => x * x + y * y = 1

/-- Example 2.43. Both coordinates of the circle have the same fibre description. -/
theorem unitCircle_inv {R : Type u} [Mul R] [Add R] [OfNat R 1]
    (comm : ∀ a b : R, a + b = b + a) :
    Relation.inv (unitCircle : Relation R R) = unitCircle := by
  funext x y
  apply propext
  change y * y + x * x = 1 ↔ x * x + y * y = 1
  exact iff_of_eq (congrArg (· = 1) (comm _ _))

/-- Example 2.47. A strict cofinal sequence illustrates the non-interchangeable quantifiers. -/
theorem strict_cofinal_quantifiers {R : Type u} [LT R] (natural : Nat → R)
    (cofinal : ∀ x, ∃ n, x < natural n) (irrefl : ∀ x : R, ¬ x < x) :
    (∀ x, ∃ n, x < natural n) ∧ ¬ ∃ n, ∀ x, x < natural n :=
  ⟨cofinal, fun ⟨n, hn⟩ => irrefl _ (hn (natural n))⟩

end FurtherExamples

namespace OrderedDomainExamples

/-- Ordered-field facts sufficient for the radical-domain examples. -/
structure SignLaws (R : Type u) [LE R] [LT R] [Mul R] [Sub R] [Div R] [Neg R] [OfNat R 0] where
  le_trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  le_of_lt : ∀ {x y : R}, x < y → x ≤ y
  lt_of_lt_of_le : ∀ {x y z : R}, x < y → y ≤ z → x < z
  not_le_of_lt : ∀ {x y : R}, x < y → ¬ y ≤ x
  factor : ∀ x a : R, x * x - a * a = (x - a) * (x - (-a))
  sub_nonneg : ∀ x a : R, 0 ≤ x - a ↔ a ≤ x
  sub_nonpos : ∀ x a : R, x - a ≤ 0 ↔ x ≤ a
  sub_pos : ∀ x a : R, 0 < x - a ↔ a < x
  sub_neg : ∀ x a : R, x - a < 0 ↔ x < a
  sub_ne_zero : ∀ x a : R, x - a ≠ 0 ↔ x ≠ a
  mul_nonneg : ∀ x y : R, 0 ≤ x * y ↔ (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)
  mul_nonpos : ∀ x y : R, x * y ≤ 0 ↔ (x ≤ 0 ∧ 0 ≤ y) ∨ (0 ≤ x ∧ y ≤ 0)
  div_nonneg : ∀ x y : R, y ≠ 0 →
    (0 ≤ x / y ↔ (0 ≤ x ∧ 0 < y) ∨ (x ≤ 0 ∧ y < 0))

variable {R : Type u} [LE R] [LT R] [Mul R] [Sub R] [Div R] [Neg R] [OfNat R 0]

theorem squareCut_nonneg (L : SignLaws R) {a x : R} (ha : -a ≤ a) :
    0 ≤ x * x - a * a ↔ x ≤ -a ∨ a ≤ x := by
  rw [L.factor, L.mul_nonneg, L.sub_nonneg, L.sub_nonneg, L.sub_nonpos, L.sub_nonpos]
  exact ⟨fun h => h.elim (fun h => Or.inr h.1) (fun h => Or.inl h.2),
    fun h => h.elim (fun hx => Or.inr ⟨L.le_trans hx ha, hx⟩)
      (fun hx => Or.inl ⟨hx, L.le_trans ha hx⟩)⟩

theorem squareCut_nonpos (L : SignLaws R) {a x : R} (ha : -a ≤ a) :
    x * x - a * a ≤ 0 ↔ -a ≤ x ∧ x ≤ a := by
  rw [L.factor, L.mul_nonpos, L.sub_nonpos, L.sub_nonneg, L.sub_nonneg, L.sub_nonpos]
  exact ⟨fun h => h.elim (fun h => ⟨h.2, h.1⟩)
    (fun h => ⟨L.le_trans ha h.1, L.le_trans h.2 ha⟩), fun h => Or.inl ⟨h.2, h.1⟩⟩

/-- Example 2.16 specializes the square cutoff to 1. -/
theorem square_radical_domain (L : SignLaws R) {a : R} (ha : -a ≤ a) :
    (fun x : R => 0 ≤ x * x - a * a) =
      ((fun x : R => x ≤ -a) ∪ (fun x : R => a ≤ x)) :=
  Set.ext fun _ => squareCut_nonneg L ha

/--
Exercise 2.23 specializes the square cutoff to 2 and the denominator shift to 1.
The domain of the radical requires a nonzero denominator and a nonnegative radicand.
-/
theorem quotient_radical_domain (L : SignLaws R) {a b : R} (hleft : -a ≤ b) (hright : b < a) :
    (fun x : R => x - b ≠ 0 ∧ 0 ≤ (x * x - a * a) / (x - b)) =
      ((fun x : R => -a ≤ x ∧ x < b) ∪ (fun x : R => a ≤ x)) := by
  have ha : -a ≤ a := L.le_trans hleft (L.le_of_lt hright)
  apply Set.ext
  intro x
  change (x - b ≠ 0 ∧ 0 ≤ (x * x - a * a) / (x - b)) ↔ (-a ≤ x ∧ x < b) ∨ a ≤ x
  constructor
  · rintro ⟨hnz, hp⟩
    rcases (L.div_nonneg _ _ hnz).mp hp with ⟨hnum, hden⟩ | ⟨hnum, hden⟩
    · have hbx := (L.sub_pos _ _).mp hden
      have hx := (squareCut_nonneg L ha).mp hnum
      exact Or.inr (hx.resolve_left fun h => L.not_le_of_lt hbx (L.le_trans h hleft))
    · exact Or.inl ⟨((squareCut_nonpos L ha).mp hnum).1, (L.sub_neg _ _).mp hden⟩
  · intro h
    rcases h with ⟨hax, hxb⟩ | hax
    · have hnz : x - b ≠ 0 := (L.sub_ne_zero x b).mpr (by
        intro heq
        subst x
        exact L.not_le_of_lt hxb (L.le_of_lt hxb))
      exact ⟨hnz, (L.div_nonneg _ _ hnz).mpr (Or.inr
        ⟨(squareCut_nonpos L ha).mpr ⟨hax, L.le_trans (L.le_of_lt hxb) (L.le_of_lt hright)⟩,
          (L.sub_neg _ _).mpr hxb⟩)⟩
    · have hnz : x - b ≠ 0 := (L.sub_ne_zero x b).mpr (by
        intro heq
        subst x
        exact L.not_le_of_lt hright hax)
      have hx : b < x := L.lt_of_lt_of_le hright hax
      exact ⟨hnz, (L.div_nonneg _ _ hnz).mpr (Or.inl
        ⟨(squareCut_nonneg L ha).mpr (Or.inr hax), (L.sub_pos _ _).mpr hx⟩)⟩

end OrderedDomainExamples

namespace Exercises

variable {α : Type u}

section Quantifiers

/-! ### 1. Symbolic translations -/

theorem exercise1a : ∃ n : Nat, (∃ k : Nat, n = 5 * k) ∧ n % 10 ≠ 5 :=
  ⟨10, ⟨2, rfl⟩, by decide⟩

/-- The analytic properties are predicates on the universe of functions in the exercise. -/
def exercise1b (Polynomial Continuous Differentiable Integrable : α → Prop) : Prop :=
  ∀ f, Polynomial f → Continuous f ∧ Differentiable f ∧ Integrable f

/-- A rational animal also satisfies the predicate expressing that it is an animal. -/
theorem exercise1c (Animal Rational : α → Prop) :
    ∀ a, (Animal a ∧ Rational a) → Animal a :=
  fun _ h => h.1

/-! ### 2. Quantifiers and connectives -/

theorem exercise2a (P Q : α → Prop) :
    ((∀ x, P x) ∧ (∀ x, Q x)) ↔ ∀ x, P x ∧ Q x :=
  ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

theorem exercise2b (P Q : α → Prop) :
    ((∃ x, P x) ∨ (∃ x, Q x)) ↔ ∃ x, P x ∨ Q x := by
  constructor
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · exact ⟨x, Or.inl hx⟩
    · exact ⟨x, Or.inr hx⟩
  · rintro ⟨x, hx | hx⟩
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨x, hx⟩

/-- Part (c) fails as printed: a universally true predicate can be paired with False. -/
theorem exercise2c_counterexample :
    ¬ (((∀ _ : Unit, True) ∨ (∀ _ : Unit, False)) → (∀ _ : Unit, True ∧ False)) :=
  fun h => (h (Or.inl (fun _ => trivial)) ()).2

/-- With disjunction on the right, the implication holds. -/
theorem exercise2c_with_disjunction (P Q : α → Prop) :
    ((∀ x, P x) ∨ (∀ x, Q x)) → (∀ x, P x ∨ Q x) :=
  fun h x => h.elim (fun hP => Or.inl (hP x)) (fun hQ => Or.inr (hQ x))

/-- This also gives a false converse in the disjunctive reading of part (e). -/
theorem exercise2e_disjunction_counterexample :
    ¬ ((∀ x : Bool, x = true ∨ x = false) →
      ((∀ x : Bool, x = true) ∨ (∀ x : Bool, x = false))) := by decide

theorem exercise2d (P Q : α → Prop) :
    (∃ x, P x ∧ Q x) → (∃ x, P x) ∧ (∃ x, Q x) :=
  fun ⟨x, hp, hq⟩ => ⟨⟨x, hp⟩, ⟨x, hq⟩⟩

/-- The converse of (c) is true, despite the claim in (e). -/
theorem exercise2e_converse_c (P Q : α → Prop) :
    (∀ x, P x ∧ Q x) → (∀ x, P x) ∨ (∀ x, Q x) :=
  fun h => Or.inl (fun x => (h x).1)

theorem exercise2e_converse_d_counterexample :
    ¬ (((∃ x : Bool, x = true) ∧ (∃ x : Bool, x = false)) →
      (∃ x : Bool, x = true ∧ x = false)) := by
  intro h
  obtain ⟨x, ht, hf⟩ := h ⟨⟨true, rfl⟩, ⟨false, rfl⟩⟩
  exact Bool.noConfusion (hf.symm.trans ht)

/-! ### 3. Truth values on a three-element universe

Indices 0, 1 and 2 represent the printed elements 1, 2 and 3.
-/

theorem exercise3a : ¬ (∀ x : Fin 3, x < 2 → ¬ x < 2) := by decide

theorem exercise3b : ¬ (∀ x : Fin 3, ¬ x < 2 ∨ ¬ 0 < x) := by decide

theorem exercise3c : ∀ x : Fin 3, ¬ 0 < x → x < 2 := by decide

/-! ### 4. Clausal form -/

theorem exercise4 (P Q R : α → Prop) (x : α) :
    (¬ (¬ R x → ¬ (P x ∧ Q x))) ↔ ¬ R x ∧ P x ∧ Q x := by
  classical
  constructor
  · intro h
    have hr : ¬ R x := fun hr => h (fun hnr => False.elim (hnr hr))
    have hpq : P x ∧ Q x := Classical.byContradiction (fun hnpq => h (fun _ => hnpq))
    exact ⟨hr, hpq⟩
  · rintro ⟨hr, hpq⟩ h
    exact h hr hpq

/-! ### 5. Consequences of the given hypotheses -/

theorem exercise5a (P Q R : α → Prop) (_ : ∀ x, P x → ¬ Q x)
    (h : ¬ (∀ x, ¬ P x ∨ ¬ R x)) : (∃ x, R x) ∨ (∃ x, Q x) := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro x
  exact Or.inr (fun hr => hn (Or.inl ⟨x, hr⟩))

theorem exercise5b (P Q R : α → Prop) (_ : ∀ x, P x → ¬ Q x)
    (h : ¬ (∀ x, ¬ P x ∨ ¬ R x)) : ∃ x, P x ∧ R x := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro x
  by_cases hp : P x
  · exact Or.inr (fun hr => hn ⟨x, hp, hr⟩)
  · exact Or.inl hp

/-- P is always true, Q always false, and R true at just one point. -/
theorem exercise5cd_counterexample :
    (∀ _ : Bool, True → ¬ False) ∧
    (¬ (∀ x : Bool, ¬ True ∨ ¬ x = true)) ∧
    (¬ ((∀ x : Bool, x = true) ∧ (∀ _ : Bool, ¬ True))) ∧
    (¬ (∀ x : Bool, x = true ∨ ¬ True)) := by decide

end Quantifiers

section SetExercises

private abbrev everything : Set Unit := Set.univ

/-! ### 6. Correct answers and counterexamples -/

theorem exercise6a_ii (A B : Set α)
    (h : ∃ x, ¬ (x ∈ A ∧ x ∉ B)) : Aᶜ ∪ B ≠ ∅ := by
  classical
  obtain ⟨x, hx⟩ := h
  intro heq
  have hx' : x ∈ Aᶜ ∪ B := by
    change ¬ A x ∨ B x
    by_cases ha : A x
    · exact Or.inr (Classical.byContradiction (fun hb => hx ⟨ha, hb⟩))
    · exact Or.inl ha
  rw [heq] at hx'
  exact hx'

theorem exercise6a_i_counterexample :
    (∃ x : Unit, ¬ (x ∈ (∅ : Set Unit) ∧ x ∉ (∅ : Set Unit))) ∧
    (∅ : Set Unit) ∩ ∅ = ∅ := by
  refine ⟨⟨(), fun h => h.1⟩, Set.ext (fun _ => ?_)⟩
  exact ⟨And.left, fun h => ⟨h, h⟩⟩

theorem exercise6a_iii_counterexample :
    (∃ x : Unit, ¬ (x ∈ (∅ : Set Unit) ∧ x ∉ everything)) ∧
    ¬ (∃ x : Unit, x ∈ ((∅ : Set Unit) ∪ everything)ᶜ) := by
  exact ⟨⟨(), fun h => h.1⟩, fun ⟨_, h⟩ => h (Or.inr trivial)⟩

theorem exercise6b_iii (A B : Set α) (h : A ≠ B) :
    ∃ x, x ∈ A ∪ B ∧ x ∉ A ∩ B := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  apply Set.ext
  intro x
  constructor
  · intro ha
    exact Classical.byContradiction (fun hb => hn ⟨x, Or.inl ha, fun hab => hb hab.2⟩)
  · intro hb
    exact Classical.byContradiction (fun ha => hn ⟨x, Or.inr hb, fun hab => ha hab.1⟩)

theorem exercise6b_i_ii_counterexample :
    everything ≠ (∅ : Set Unit) ∧ ¬ (everything ⊆ ∅) ∧ everything ∩ ∅ = ∅ := by
  have hn : ¬ (everything ⊆ ∅) := fun h => h (x := ()) trivial
  refine ⟨fun h => hn (by rw [h]; exact fun _ hx => hx), hn, Set.ext (fun _ => ?_)⟩
  exact ⟨And.right, fun h => ⟨trivial, h⟩⟩

/-! ### 7. Cancellation of inclusions -/

theorem exercise7a_counterexample :
    everything ∪ everything ⊆ everything ∪ (∅ : Set Unit) ∧
    ¬ (everything ⊆ ∅) :=
  ⟨fun _ _ => Or.inl trivial, fun h => h (x := ()) trivial⟩

theorem exercise7b_counterexample :
    (∅ : Set Unit) ∩ everything ⊆ (∅ : Set Unit) ∩ (∅ : Set Unit) ∧
    ¬ (everything ⊆ ∅) :=
  ⟨fun _ h => False.elim h.1, fun h => h (x := ()) trivial⟩

theorem exercise7c (A B C : Set α) (hu : A ∪ B ⊆ A ∪ C) (hi : A ∩ B ⊆ A ∩ C) :
    B ⊆ C := by
  classical
  intro x hb
  by_cases ha : A x
  · exact (hi ⟨ha, hb⟩).2
  · exact (hu (Or.inr hb)).resolve_left ha

theorem exercise7d (A B C : Set α) (h : A ∪ B = B ∩ C) :
    A ⊆ B ∧ A ⊆ C ∧ B ⊆ C := by
  have h' (x : α) (hx : x ∈ A ∪ B) : x ∈ B ∩ C := h ▸ hx
  exact ⟨fun _ ha => (h' _ (Or.inl ha)).1, fun _ ha => (h' _ (Or.inl ha)).2,
    fun _ hb => (h' _ (Or.inr hb)).2⟩

/-! ### 8. Simplifying sets -/

theorem exercise8a (A B C : Set α) : A ∪ (B ∩ C)ᶜ = A ∪ (Bᶜ ∪ Cᶜ) := by rw [Set.compl_inter]

theorem exercise8b (A B C : Set α) : A ∪ (B ∪ C)ᶜ = A ∪ (Bᶜ ∩ Cᶜ) := by rw [Set.compl_union]

theorem exercise8c (A B : Set α) : (A \ B)ᶜ = Aᶜ ∪ B := by
  classical
  apply Set.ext
  intro x
  change ¬ (A x ∧ ¬ B x) ↔ ¬ A x ∨ B x
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb]

theorem exercise8d (A B : Set α) : A ∩ (B ∪ Aᶜ) = A ∩ B := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨ha, hb | hn⟩
    · exact ⟨ha, hb⟩
    · exact False.elim (hn ha)
  · exact fun ⟨ha, hb⟩ => ⟨ha, Or.inl hb⟩

theorem exercise8e (A B : Set α) : (Set.symmDiff A B)ᶜ = (A ∩ B) ∪ (Aᶜ ∩ Bᶜ) := by
  classical
  apply Set.ext
  intro x
  change ¬ ((A x ∧ ¬ B x) ∨ (B x ∧ ¬ A x)) ↔ (A x ∧ B x) ∨ (¬ A x ∧ ¬ B x)
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb]

/-! ### 9. Inclusion laws -/

theorem exercise9a (A B : Set α) (h : A ⊆ B) : Bᶜ ⊆ Aᶜ :=
  fun _ hb ha => hb (h ha)

theorem exercise9b (A B C : Set α) (h₁ : A ⊆ B) (h₂ : B ⊆ C) : A ⊆ C :=
  Set.subset_trans h₁ h₂

theorem exercise9c (A B C D : Set α) (h₁ : A ⊆ B) (h₂ : C ⊆ D) : A ∪ C ⊆ B ∪ D :=
  fun _ h => h.elim (fun ha => Or.inl (h₁ ha)) (fun hc => Or.inr (h₂ hc))

theorem exercise9d (A B C D : Set α) (h₁ : A ⊆ B) (h₂ : C ⊆ D) : A ∩ C ⊆ B ∩ D :=
  fun _ h => ⟨h₁ h.1, h₂ h.2⟩

/-! ### 10. Set difference and symmetric difference -/

theorem exercise10a (A B : Set α) : Set.symmDiff A B = (A ∪ B) \ (A ∩ B) :=
  Set.symmDiff_eq_sdiff A B

theorem exercise10b (A B C : Set α) : (A ∪ B) \ C = (A \ C) ∪ (B \ C) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨ha | hb, hc⟩
    · exact Or.inl ⟨ha, hc⟩
    · exact Or.inr ⟨hb, hc⟩
  · rintro (⟨ha, hc⟩ | ⟨hb, hc⟩)
    · exact ⟨Or.inl ha, hc⟩
    · exact ⟨Or.inr hb, hc⟩

theorem exercise10c (A B C : Set α) : A \ (B \ C) = (A \ B) ∪ (A ∩ C) := by
  classical
  apply Set.ext
  intro x
  change A x ∧ ¬ (B x ∧ ¬ C x) ↔ (A x ∧ ¬ B x) ∨ (A x ∧ C x)
  by_cases ha : A x <;> by_cases hb : B x <;> by_cases hc : C x <;> simp [ha, hb, hc]

theorem exercise10d (A B C : Set α) : (A \ B) \ C = A \ (B ∪ C) := by
  apply Set.ext
  intro x
  constructor
  · exact fun ⟨⟨ha, hb⟩, hc⟩ => ⟨ha, fun h => h.elim hb hc⟩
  · exact fun ⟨ha, hn⟩ => ⟨⟨ha, fun hb => hn (Or.inl hb)⟩, fun hc => hn (Or.inr hc)⟩

theorem exercise10e (A B : Set α) : A \ B = Set.symmDiff A (A ∩ B) :=
  Set.sdiff_eq_symmDiff_inter A B

theorem exercise10f (A B C : Set α) :
    Set.symmDiff A (Set.symmDiff B C) = Set.symmDiff (Set.symmDiff A B) C := by
  classical
  apply Set.ext
  intro x
  change
    (A x ∧ ¬ ((B x ∧ ¬ C x) ∨ (C x ∧ ¬ B x))) ∨
      (((B x ∧ ¬ C x) ∨ (C x ∧ ¬ B x)) ∧ ¬ A x) ↔
    (((A x ∧ ¬ B x) ∨ (B x ∧ ¬ A x)) ∧ ¬ C x) ∨
      (C x ∧ ¬ ((A x ∧ ¬ B x) ∨ (B x ∧ ¬ A x)))
  by_cases ha : A x <;> by_cases hb : B x <;> by_cases hc : C x <;> simp [ha, hb, hc]

theorem exercise10g (A B C : Set α) :
    A ∩ Set.symmDiff B C = Set.symmDiff (A ∩ B) (A ∩ C) := by
  classical
  apply Set.ext
  intro x
  change A x ∧ ((B x ∧ ¬ C x) ∨ (C x ∧ ¬ B x)) ↔
    ((A x ∧ B x) ∧ ¬ (A x ∧ C x)) ∨ ((A x ∧ C x) ∧ ¬ (A x ∧ B x))
  by_cases ha : A x <;> by_cases hb : B x <;> by_cases hc : C x <;> simp [ha, hb, hc]

/-! ### 11. Replacing union by symmetric difference

Intersection retains its laws. Symmetric difference is commutative and
associative, and intersection distributes over it by exercise 10(g).
-/

theorem exercise11_comm (A B : Set α) : Set.symmDiff A B = Set.symmDiff B A :=
  Set.ext fun _ => Or.comm

theorem exercise11_assoc (A B C : Set α) :
    Set.symmDiff (Set.symmDiff A B) C = Set.symmDiff A (Set.symmDiff B C) :=
  (exercise10f A B C).symm

theorem exercise11_self (A : Set α) : Set.symmDiff A A = ∅ :=
  Set.ext fun _ =>
    ⟨fun h => h.elim (fun h => h.2 h.1) (fun h => h.2 h.1), False.elim⟩

theorem exercise11_empty (A : Set α) : Set.symmDiff A ∅ = A :=
  Set.ext fun _ =>
    ⟨fun h => h.elim And.left (fun h => False.elim h.1),
      fun h => Or.inl ⟨h, id⟩⟩

theorem exercise11_universe (A : Set α) : Set.symmDiff A (fun _ => True) = Aᶜ :=
  Set.ext fun _ =>
    ⟨fun h => h.elim (fun h => False.elim (h.2 trivial)) And.right,
      fun h => Or.inr ⟨trivial, h⟩⟩

theorem exercise11_complement (A : Set α) : Set.symmDiff A Aᶜ = (fun _ => True) := by
  classical
  apply Set.ext
  intro x
  change ((A x ∧ ¬ ¬ A x) ∨ (¬ A x ∧ ¬ A x)) ↔ True
  by_cases h : A x <;> simp [h]

/-- The former union laws of idempotence and absorption of the universe fail. -/
theorem exercise11_idempotence_universe_counterexample :
    Set.symmDiff everything everything ≠ everything := by
  intro heq
  have ht : () ∈ everything := trivial
  have h : () ∈ Set.symmDiff everything everything := heq.symm ▸ ht
  exact h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)

/-- Symmetric difference does not distribute over intersection. -/
theorem exercise11_distrib_counterexample :
    Set.symmDiff everything (everything ∩ (∅ : Set Unit)) ≠
      Set.symmDiff everything everything ∩ Set.symmDiff everything ∅ := by
  intro h
  have hl : () ∈ Set.symmDiff everything (everything ∩ (∅ : Set Unit)) :=
    Or.inl ⟨trivial, And.right⟩
  have hr := (h ▸ hl : () ∈
    Set.symmDiff everything everything ∩ Set.symmDiff everything (∅ : Set Unit))
  exact hr.1.elim (fun h => h.2 h.1) (fun h => h.2 h.1)

theorem exercise11_deMorgan_inter_counterexample :
    ((∅ : Set Unit) ∩ ∅)ᶜ ≠ Set.symmDiff (∅ : Set Unit)ᶜ (∅ : Set Unit)ᶜ := by
  intro h
  have hl : () ∈ ((∅ : Set Unit) ∩ ∅)ᶜ := And.left
  have hr : () ∈ Set.symmDiff (∅ : Set Unit)ᶜ (∅ : Set Unit)ᶜ := h ▸ hl
  exact hr.elim (fun hm => hm.2 hm.1) (fun hm => hm.2 hm.1)

theorem exercise11_deMorgan_symmDiff_counterexample :
    (Set.symmDiff everything everything)ᶜ ≠ everythingᶜ ∩ everythingᶜ := by
  intro h
  have hl : () ∈ (Set.symmDiff everything everything)ᶜ :=
    fun hm => hm.elim (fun hm => hm.2 hm.1) (fun hm => hm.2 hm.1)
  have hr : () ∈ everythingᶜ ∩ everythingᶜ := h ▸ hl
  exact hr.1 trivial

/-! ### 12. Complements of finite and indexed families

Parts (c) and (d) both print the complement of an indexed union.
The indexed-intersection version is also stated here, generalizing part (b).
-/

theorem exercise12cd {ι : Type v} (A : ι → Set α) :
    (Set.iUnion A)ᶜ = Set.iInter (fun i => (A i)ᶜ) := by
  apply Set.ext
  intro x
  exact ⟨fun h i ha => h ⟨i, ha⟩, fun h ⟨i, ha⟩ => h i ha⟩

theorem exercise12b_general {ι : Type v} (A : ι → Set α) :
    (Set.iInter A)ᶜ = Set.iUnion (fun i => (A i)ᶜ) := by
  classical
  apply Set.ext
  intro x
  change (¬ ∀ i, A i x) ↔ ∃ i, ¬ A i x
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro i
    exact Classical.byContradiction (fun hi => hn ⟨i, hi⟩)
  · exact fun ⟨i, hi⟩ h => hi (h i)

theorem exercise12a {n : Nat} (A : Fin n → Set α) :
    (Set.iUnion A)ᶜ = Set.iInter (fun i => (A i)ᶜ) :=
  exercise12cd A

theorem exercise12b {n : Nat} (A : Fin n → Set α) :
    (Set.iInter A)ᶜ = Set.iUnion (fun i => (A i)ᶜ) :=
  exercise12b_general A

end SetExercises

end Exercises

namespace IntervalExercises

universe uR uI

/--
The ordered-coordinate facts used in Exercises 13–17. Over the reals,
`natural n` is the natural-number cast and `reciprocal n` is `1 / (n + 1)`.
Cofinality of the natural numbers and shrinkage of the positive reciprocals are
the two Archimedean facts used in the proofs.
-/
structure ArchimedeanLine (R : Type uR) [LE R] [LT R] [Neg R] where
  natural : Nat → R
  reciprocal : Nat → R
  le_refl : ∀ x : R, x ≤ x
  le_trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  le_antisymm : ∀ {x y : R}, x ≤ y → y ≤ x → x = y
  le_total : ∀ x y : R, x ≤ y ∨ y ≤ x
  lt_iff : ∀ {x y : R}, x < y ↔ x ≤ y ∧ ¬ y ≤ x
  natural_mono : ∀ {m n}, m ≤ n → natural m ≤ natural n
  natural_cofinal : ∀ x, ∃ n, x ≤ natural n
  reciprocal_one : reciprocal 0 = natural 1
  reciprocal_le_one : ∀ n, reciprocal n ≤ natural 1
  reciprocal_pos : ∀ n, natural 0 < reciprocal n
  reciprocal_small : ∀ {x}, natural 0 < x → ∃ n, reciprocal n < x
  neg_le_neg : ∀ {x y : R}, x ≤ y → -y ≤ -x
  neg_zero : -(natural 0) = natural 0
  neg_neg : ∀ x : R, -(-x) = x

section

variable {R : Type uR} [LE R] [LT R] [Neg R] (L : ArchimedeanLine R)

include L in
private theorem lt_of_not_ge {x y : R} (h : ¬ y ≤ x) : x < y :=
  (L.lt_iff).mpr ⟨(L.le_total x y).resolve_right h, h⟩

include L in
private theorem lt_of_lt_of_le {x y z : R} (hxy : x < y) (hyz : y ≤ z) : x < z :=
  (L.lt_iff).mpr ⟨L.le_trans ((L.lt_iff).mp hxy).1 hyz,
    fun hzx => ((L.lt_iff).mp hxy).2 (L.le_trans hyz hzx)⟩

include L in
private theorem lt_of_le_of_lt {x y z : R} (hxy : x ≤ y) (hyz : y < z) : x < z :=
  (L.lt_iff).mpr ⟨L.le_trans hxy ((L.lt_iff).mp hyz).1,
    fun hzx => ((L.lt_iff).mp hyz).2 (L.le_trans hzx hxy)⟩

include L in
private theorem neg_lt_neg {x y : R} (h : x < y) : -y < -x :=
  (L.lt_iff).mpr ⟨L.neg_le_neg ((L.lt_iff).mp h).1, fun hle => by
    apply ((L.lt_iff).mp h).2
    simpa only [L.neg_neg] using L.neg_le_neg hle⟩

def closedInterval (a b : R) : Set R := fun x => a ≤ x ∧ x ≤ b
def rightOpenInterval (a b : R) : Set R := fun x => a ≤ x ∧ x < b
def openInterval (a b : R) : Set R := fun x => a < x ∧ x < b

/-- Exercise 13 uses the closed unit intervals `[n,n+1]`. -/
def unitInterval (n : Nat) : Set R :=
  closedInterval (L.natural n) (L.natural (n + 1))

private theorem unit_cover_range (a n : Nat) {x : R}
    (ha : L.natural a ≤ x) (hb : x ≤ L.natural (a + n + 1)) :
    ∃ k, a ≤ k ∧ k ≤ a + n ∧ x ∈ unitInterval L k := by
  induction n with
  | zero => exact ⟨a, Nat.le_refl _, Nat.le_refl _, ha, hb⟩
  | succ n ih =>
    rcases L.le_total x (L.natural (a + n + 1)) with h | h
    · obtain ⟨k, hk₁, hk₂, hx⟩ := ih h
      exact ⟨k, hk₁, Nat.le_trans hk₂ (Nat.le_succ _), hx⟩
    · exact ⟨a + n + 1, by omega, by omega, h, hb⟩

theorem exercise13_union :
    unitInterval L 5 ∪ unitInterval L 6 = closedInterval (L.natural 5) (L.natural 7) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    change (L.natural 5 ≤ x ∧ x ≤ L.natural 6) ∨ (L.natural 6 ≤ x ∧ x ≤ L.natural 7) at hx
    rcases hx with h | h
    · exact ⟨h.1, L.le_trans h.2 (L.natural_mono (by decide))⟩
    · exact ⟨L.le_trans (L.natural_mono (by decide)) h.1, h.2⟩
  · intro hx
    obtain ⟨k, hlo, hhi, hk⟩ := unit_cover_range L 5 1 hx.1 hx.2
    have h : k = 5 ∨ k = 6 := by omega
    rcases h with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk

theorem exercise13_inter :
    unitInterval L 5 ∩ unitInterval L 6 = (fun x => x = L.natural 6) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    change (L.natural 5 ≤ x ∧ x ≤ L.natural 6) ∧ (L.natural 6 ≤ x ∧ x ≤ L.natural 7) at hx
    exact L.le_antisymm hx.1.2 hx.2.1
  · intro hx
    change x = L.natural 6 at hx
    subst x
    exact ⟨⟨L.natural_mono (by decide), L.le_refl _⟩,
      ⟨L.le_refl _, L.natural_mono (by decide)⟩⟩

theorem exercise13_all :
    Set.iUnion (unitInterval L) = (fun x => L.natural 0 ≤ x) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx
    exact L.le_trans (L.natural_mono (Nat.zero_le n)) hn.1
  · intro hx
    obtain ⟨n, h⟩ := L.natural_cofinal x
    obtain ⟨k, _, _, hk⟩ := unit_cover_range L 0 n hx
      (L.le_trans h (L.natural_mono (by omega)))
    exact ⟨k, hk⟩

/--
Exercise 14 indexes by positive naturals. Using `n : Nat` below replaces each
book index by `n + 1`; thus `A₀` internally refers to the book's `A₁`.
-/
def intervalA (n : Nat) : Set R := closedInterval (L.natural 0) (L.reciprocal n)
def intervalB (n : Nat) : Set R := rightOpenInterval (L.natural 0) (L.reciprocal n)
def intervalC (n : Nat) : Set R := openInterval (L.natural 0) (L.reciprocal n)
def intervalD (n : Nat) : Set R := openInterval (-(L.reciprocal n)) (L.reciprocal n)

theorem exercise14_unions :
    Set.iUnion (intervalA L) = closedInterval (L.natural 0) (L.natural 1) ∧
    Set.iUnion (intervalB L) = rightOpenInterval (L.natural 0) (L.natural 1) ∧
    Set.iUnion (intervalC L) = openInterval (L.natural 0) (L.natural 1) ∧
    Set.iUnion (intervalD L) = openInterval (-(L.natural 1)) (L.natural 1) := by
  refine ⟨Set.ext ?_, Set.ext ?_, Set.ext ?_, Set.ext ?_⟩
  · intro x
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨hn.1, L.le_trans hn.2 (L.reciprocal_le_one n)⟩
    · intro hx
      refine ⟨0, ?_⟩
      change L.natural 0 ≤ x ∧ x ≤ L.reciprocal 0
      rwa [L.reciprocal_one]
  · intro x
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨hn.1, lt_of_lt_of_le L hn.2 (L.reciprocal_le_one n)⟩
    · intro hx
      refine ⟨0, ?_⟩
      change L.natural 0 ≤ x ∧ x < L.reciprocal 0
      rwa [L.reciprocal_one]
  · intro x
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨hn.1, lt_of_lt_of_le L hn.2 (L.reciprocal_le_one n)⟩
    · intro hx
      refine ⟨0, ?_⟩
      change L.natural 0 < x ∧ x < L.reciprocal 0
      rwa [L.reciprocal_one]
  · intro x
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨lt_of_le_of_lt L (L.neg_le_neg (L.reciprocal_le_one n)) hn.1,
        lt_of_lt_of_le L hn.2 (L.reciprocal_le_one n)⟩
    · intro hx
      refine ⟨0, ?_⟩
      change -(L.reciprocal 0) < x ∧ x < L.reciprocal 0
      rwa [L.reciprocal_one]

private theorem le_zero_of_le_reciprocal {x : R} (h : ∀ n, x ≤ L.reciprocal n) :
    x ≤ L.natural 0 := by
  classical
  by_cases hl : x ≤ L.natural 0
  · exact hl
  · obtain ⟨n, hn⟩ := L.reciprocal_small (lt_of_not_ge L hl)
    exact False.elim (((L.lt_iff).mp hn).2 (h n))

theorem exercise14_intersections :
    Set.iInter (intervalA L) = (fun x => x = L.natural 0) ∧
    Set.iInter (intervalB L) = (fun x => x = L.natural 0) ∧
    Set.iInter (intervalC L) = ∅ ∧
    Set.iInter (intervalD L) = (fun x => x = L.natural 0) := by
  refine ⟨Set.ext ?_, Set.ext ?_, Set.ext ?_, Set.ext ?_⟩
  · intro x
    constructor
    · intro hx
      exact L.le_antisymm (le_zero_of_le_reciprocal L fun n => (hx n).2) (hx 0).1
    · intro hx
      change x = L.natural 0 at hx
      subst x
      exact fun n => ⟨L.le_refl _, ((L.lt_iff).mp (L.reciprocal_pos n)).1⟩
  · intro x
    constructor
    · intro hx
      exact L.le_antisymm (le_zero_of_le_reciprocal L fun n => ((L.lt_iff).mp (hx n).2).1)
        (hx 0).1
    · intro hx
      change x = L.natural 0 at hx
      subst x
      exact fun n => ⟨L.le_refl _, L.reciprocal_pos n⟩
  · intro x
    constructor
    · intro hx
      exact ((L.lt_iff).mp (hx 0).1).2 (le_zero_of_le_reciprocal L fun n =>
        ((L.lt_iff).mp (hx n).2).1)
    · exact False.elim
  · intro x
    constructor
    · intro hx
      have hpos : x ≤ L.natural 0 :=
        le_zero_of_le_reciprocal L fun n => ((L.lt_iff).mp (hx n).2).1
      have hneg : -x ≤ L.natural 0 := le_zero_of_le_reciprocal L fun n => by
        have hn := L.neg_le_neg ((L.lt_iff).mp (hx n).1).1
        simpa only [L.neg_neg] using hn
      apply L.le_antisymm hpos
      simpa only [L.neg_zero, L.neg_neg] using L.neg_le_neg hneg
    · intro hx
      change x = L.natural 0 at hx
      subst x
      intro n
      have h := neg_lt_neg L (L.reciprocal_pos n)
      rw [L.neg_zero] at h
      exact ⟨h, L.reciprocal_pos n⟩

/-- Exercise 15 also holds for an empty index type. -/
theorem exercise15 {X : Type uR} {I : Type uI} (A : Set X) (B : I → Set X) :
    A ∩ Set.iUnion B = Set.iUnion fun i => A ∩ B i :=
  Set.inter_iUnion A B

/-- The unit rectangle with lower left corner `(n,m)`. -/
def unitRectangle (n m : Nat) : Set (R × R) :=
  fun z => z.1 ∈ unitInterval L n ∧ z.2 ∈ unitInterval L m

theorem exercise16_rectangle :
    unitRectangle L 1 2 =
      (fun z => (L.natural 1 ≤ z.1 ∧ z.1 ≤ L.natural 2) ∧
        (L.natural 2 ≤ z.2 ∧ z.2 ≤ L.natural 3)) := rfl

/-- A compact graphical description is the closed rectangle `[0,3] × [1,3]`. -/
theorem exercise16_finite_union :
    (Set.iUnion fun n : Fin 3 => Set.iUnion fun m : Fin 2 =>
      unitRectangle L n.val (m.val + 1)) =
      (fun z => (L.natural 0 ≤ z.1 ∧ z.1 ≤ L.natural 3) ∧
        (L.natural 1 ≤ z.2 ∧ z.2 ≤ L.natural 3)) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨n, m, hn, hm⟩
    have hnbound := n.isLt
    have hmbound := m.isLt
    exact ⟨⟨L.le_trans (L.natural_mono (Nat.zero_le n.val)) hn.1,
      L.le_trans hn.2 (L.natural_mono (by omega))⟩,
      ⟨L.le_trans (L.natural_mono (by omega)) hm.1,
      L.le_trans hm.2 (L.natural_mono (by omega))⟩⟩
  · intro hz
    obtain ⟨n, _, hn₀, hn⟩ := unit_cover_range L 0 2 hz.1.1 hz.1.2
    obtain ⟨m, hm₀, hm₁, hm⟩ := unit_cover_range L 1 1 hz.2.1 hz.2.2
    refine ⟨⟨n, by omega⟩, ⟨m - 1, by omega⟩, hn, ?_⟩
    have heq : (m - 1) + 1 = m := by omega
    simpa only [heq] using hm

/-- The unrestricted rectangles tile the closed first quadrant. -/
theorem exercise16_all :
    (Set.iUnion fun p : Nat × Nat => unitRectangle L p.1 p.2) =
      (fun z => L.natural 0 ≤ z.1 ∧ L.natural 0 ≤ z.2) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨⟨n, m⟩, hn, hm⟩
    exact ⟨L.le_trans (L.natural_mono (Nat.zero_le n)) hn.1,
      L.le_trans (L.natural_mono (Nat.zero_le m)) hm.1⟩
  · intro hz
    obtain ⟨n, hn⟩ := show z.1 ∈ Set.iUnion (unitInterval L) from
      exercise13_all L ▸ hz.1
    obtain ⟨m, hm⟩ := show z.2 ∈ Set.iUnion (unitInterval L) from
      exercise13_all L ▸ hz.2
    exact ⟨(n, m), hn, hm⟩

/-- Exercise 17's parameter is the fixed first coordinate of the segment. -/
def verticalSegment (t : R) : Set (R × R) :=
  fun z => z.1 = t ∧ -t ≤ z.2 ∧ z.2 ≤ t

theorem exercise17_segment :
    verticalSegment (L.natural 1) =
      (fun z => z.1 = L.natural 1 ∧ -(L.natural 1) ≤ z.2 ∧ z.2 ≤ L.natural 1) := rfl

/-- The bounded union is the closed triangle with vertices `(0,0),(2,2),(2,-2)`. -/
theorem exercise17_bounded :
    (Set.iUnion fun t : {t : R // L.natural 0 ≤ t ∧ t ≤ L.natural 2} =>
      verticalSegment t.val) =
      (fun z => L.natural 0 ≤ z.1 ∧ z.1 ≤ L.natural 2 ∧ -z.1 ≤ z.2 ∧ z.2 ≤ z.1) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨⟨t, ht₀, ht₂⟩, hz, hy₀, hy₁⟩
    exact ⟨hz ▸ ht₀, hz ▸ ht₂, hz ▸ hy₀, hz ▸ hy₁⟩
  · rintro ⟨hz₀, hz₂, hy₀, hy₁⟩
    exact ⟨⟨z.1, hz₀, hz₂⟩, rfl, hy₀, hy₁⟩

/-- The unrestricted union is the closed wedge between the two diagonals for `x ≥ 0`. -/
theorem exercise17_all :
    (Set.iUnion fun t : R => verticalSegment t) =
      (fun z => L.natural 0 ≤ z.1 ∧ -z.1 ≤ z.2 ∧ z.2 ≤ z.1) := by
  classical
  apply Set.ext
  intro z
  constructor
  · rintro ⟨t, hz, hy₀, hy₁⟩
    have hleft : -z.1 ≤ z.2 := hz ▸ hy₀
    have hright : z.2 ≤ z.1 := hz ▸ hy₁
    refine ⟨?_, hleft, hright⟩
    by_cases h : L.natural 0 ≤ z.1
    · exact h
    · have hneg := neg_lt_neg L (lt_of_not_ge L h)
      rw [L.neg_zero] at hneg
      exact ((L.lt_iff).mp (lt_of_lt_of_le L hneg (L.le_trans hleft hright))).1
  · rintro ⟨_, hy₀, hy₁⟩
    exact ⟨z.1, rfl, hy₀, hy₁⟩

end

end IntervalExercises

namespace IntervalExercises

section CenteredIntervals

variable {R : Type uR} [LE R] [LT R] [Neg R] [Add R] [Sub R]
  (L : ArchimedeanLine R)

/-- The closed intervals of Example 2.24, indexed by `n + 1`. -/
def centeredInterval (a : R) (n : Nat) : Set R :=
  closedInterval (a - L.reciprocal n) (a + L.reciprocal n)

/--
Translation by `-a` identifies these intervals with the corresponding
zero-centered intervals in an ordered additive group.
-/
theorem example224_centered (a : R)
    (lower : ∀ x t : R, a - t ≤ x ↔ -t ≤ x - a)
    (upper : ∀ x t : R, x ≤ a + t ↔ x - a ≤ t)
    (center : ∀ x : R, x - a = L.natural 0 ↔ x = a) :
    Set.iUnion (centeredInterval L a) = closedInterval (a - L.natural 1) (a + L.natural 1) ∧
    Set.iInter (centeredInterval L a) = ({a} : Set R) := by
  refine ⟨Set.ext ?_, Set.ext ?_⟩
  · intro x
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨(lower x _).mpr (L.le_trans (L.neg_le_neg (L.reciprocal_le_one n))
        ((lower x _).mp hn.1)), (upper x _).mpr (L.le_trans ((upper x _).mp hn.2)
        (L.reciprocal_le_one n))⟩
    · intro hx
      refine ⟨0, ?_⟩
      change a - L.reciprocal 0 ≤ x ∧ x ≤ a + L.reciprocal 0
      rwa [L.reciprocal_one]
  · intro x
    constructor
    · intro hx
      have hpos : x - a ≤ L.natural 0 :=
        le_zero_of_le_reciprocal L fun n => (upper x _).mp (hx n).2
      have hneg : -(x - a) ≤ L.natural 0 := le_zero_of_le_reciprocal L fun n => by
        have hn := L.neg_le_neg ((lower x _).mp (hx n).1)
        simpa only [L.neg_neg] using hn
      apply (center x).mp
      apply L.le_antisymm hpos
      simpa only [L.neg_zero, L.neg_neg] using L.neg_le_neg hneg
    · intro hx n
      have heq := (center x).mpr hx
      have hpos := ((L.lt_iff).mp (L.reciprocal_pos n)).1
      have hneg := L.neg_le_neg hpos
      rw [L.neg_zero] at hneg
      exact ⟨(lower x _).mpr (heq.symm ▸ hneg), (upper x _).mpr (heq.symm ▸ hpos)⟩

end CenteredIntervals

end IntervalExercises

namespace Exercises18To24

-- The book numbers these finite carriers beginning at 1, while Fin begins at 0.
private def decidableFinExists : (n : Nat) → (p : Fin n → Prop) →
    [DecidablePred p] → Decidable (∃ i, p i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Fin.elim0 i)
  | n + 1, p, d =>
    let _ : Decidable (∃ i : Fin n, p i.succ) :=
      @decidableFinExists n (fun i => p i.succ) (fun i => d i.succ)
    decidable_of_iff _ Fin.exists_fin_succ.symm

attribute [local instance] decidableFinExists

private abbrev R18 (x _ : Fin 2) : Prop := x = 0
private abbrev S18 (x _ : Fin 2) : Prop := x = 1

theorem exercise18a : ∀ x, (∃ y, S18 x y) → ∀ z, ¬ R18 x z := by decide
theorem exercise18b : ¬ ∃ y, ∀ x, S18 y y ∧ R18 x y := by decide
theorem exercise18c : ∀ z, R18 z z ∨ S18 z z := by decide
theorem exercise18d : ∃ z, ∃ y, S18 z y ∧ R18 y z := by decide
theorem exercise18e : ∀ x y, S18 x y → ∀ z, ¬ R18 x z := by decide

-- The two ways to scope the quantifiers around the unparenthesized arrow.
theorem exercise18f : (∀ x y, S18 y x) → (∀ y, ¬ ∃ z, R18 y z) := by decide
theorem exercise18f_nested :
    ¬ (∀ x y, S18 y x → ∀ w, ¬ ∃ z, R18 w z) := by decide

private abbrev P19 (x y : Fin 3) : Prop := x = y
private abbrev Q19 (x y : Fin 3) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
private abbrev R19 (_ y : Fin 3) : Prop := y = 2

theorem exercise19a : ∀ x y, ∃ z, P19 x y → ¬ R19 x z := by decide
theorem exercise19b : ∃ x, ∀ y, ∃ z, Q19 x y ∨ ¬ R19 x z := by decide
theorem exercise19c : ¬ (∀ x y, P19 x y ∧ Q19 y x ∧ ¬ R19 x y) := by decide

private abbrev label5 (x : Fin 5) : Nat := x.val + 1
private abbrev P20 (x y : Fin 5) : Prop := label5 x + 2 * label5 y < 7

theorem exercise20a : ∀ y, (∃ x, P20 x y) ↔ label5 y = 1 ∨ label5 y = 2 := by decide
theorem exercise20b :
    ∀ x, (∃ y, P20 x y) ↔
      label5 x = 1 ∨ label5 x = 2 ∨ label5 x = 3 ∨ label5 x = 4 := by decide
theorem exercise20c : ∀ y, ¬ (∀ x, P20 x y) := by decide
theorem exercise20d : ∀ x, ¬ (∀ y, P20 x y) := by decide

theorem exercise21a (P : α → Prop) (R : Relation α β) :
    (¬ ∀ x, P x → ∃ y, R x y) ↔ (∃ x, P x ∧ ∀ y, ¬ R x y) := by
  simp only [Classical.not_forall, Classical.not_imp, not_exists, exists_prop]

theorem exercise21b (R : Relation α α) :
    (¬ ∀ x, ∃ y, R y x ∨ R x y) ↔ (∃ x, ∀ y, ¬ R y x ∧ ¬ R x y) := by
  simp only [Classical.not_forall, not_exists, not_or]

theorem exercise21c (S : Relation α β) (R : Relation β γ) :
    (¬ ∃ x, ∀ z, S x z → ¬ ∃ y, R z y) ↔ (∀ x, ∃ z, S x z ∧ ∃ y, R z y) := by
  simp only [not_exists, Classical.not_forall, Classical.not_imp, Classical.not_not, exists_prop]

theorem exercise21d (P : α → Prop) (R : Relation α β) :
    (¬ ∃ x, (¬ P x → ¬ ∀ y, R x y)) ↔ (∀ x, ¬ P x ∧ ∀ y, R x y) := by
  simp only [not_exists, Classical.not_imp, Classical.not_not, exists_prop]

theorem exercise22a_negation (P Q : Relation α α) :
    (¬ ∃ x y, Q y x ∧ ¬ P y x) ↔ (∀ x y, Q x y → P x y) := by
  classical
  constructor
  · intro h x y hQ
    by_cases hP : P x y
    · exact hP
    · exact False.elim (h ⟨y, x, hQ, hP⟩)
  · intro h ⟨x, y, hQ, hnP⟩
    exact hnP (h y x hQ)

theorem exercise22b_negation (P Q : Relation α β) :
    (¬ ∀ x y, P x y → ¬ Q x y) ↔ (∃ x y, P x y ∧ Q x y) := by
  simp only [Classical.not_forall, Classical.not_imp, Classical.not_not, exists_prop]

-- On a singleton carrier with both predicates false, (a)'s left side holds
-- and its right side fails, while (b)'s left side fails and its right side holds.
theorem exercise22a_counterexample :
    ¬ ((¬ ∃ (_ _ : Unit), False ∧ ¬ False) ↔ (∀ (_ _ : Unit), False ∨ False)) := by
  intro h
  exact (h.mp (fun ⟨_, _, hp, _⟩ => hp) () ()).elim id id

theorem exercise22b_counterexample :
    ¬ ((¬ ∀ (_ _ : Unit), False → ¬ False) ↔ (∃ (_ _ : Unit), ¬ False ∧ ¬ False)) := by
  intro h
  exact h.mpr ⟨(), (), id, id⟩ (fun _ _ hf => hf.elim)

private def zeroOne : Set Nat := fun n => n = 0 ∨ n = 1

theorem exercise23a (p : Nat × Nat) :
    p ∈ Set.prod zeroOne zeroOne ↔
      p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) := by
  rcases p with ⟨x, y⟩
  change ((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)) ↔ _
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> simp
  · rintro (h | h | h | h) <;> cases h <;> simp

theorem exercise23b (p : Nat × Nat × Nat) :
    p ∈ Set.prod zeroOne (Set.prod zeroOne zeroOne) ↔
      p = (0, 0, 0) ∨ p = (0, 0, 1) ∨ p = (0, 1, 0) ∨ p = (0, 1, 1) ∨
        p = (1, 0, 0) ∨ p = (1, 0, 1) ∨ p = (1, 1, 0) ∨ p = (1, 1, 1) := by
  rcases p with ⟨x, y, z⟩
  change ((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧ (z = 0 ∨ z = 1)) ↔ _
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> simp
  · rintro (h | h | h | h | h | h | h | h) <;> cases h <;> simp

-- The natural and integer lattices can be read as point sets in integer coordinates.
private def nonnegative : Set Int := fun x => 0 ≤ x
private def allIntegers : Set Int := fun _ => True

theorem exercise23c (x y : Int) :
    (x, y) ∈ Set.prod nonnegative nonnegative ↔ 0 ≤ x ∧ 0 ≤ y := Iff.rfl

theorem exercise23d (x y z : Int) :
    (x, y, z) ∈ Set.prod nonnegative (Set.prod nonnegative nonnegative) ↔
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := Iff.rfl

theorem exercise23e (x y : Int) : (x, y) ∈ Set.prod allIntegers allIntegers :=
  ⟨True.intro, True.intro⟩

theorem exercise23f (x y z : Int) :
    (x, y, z) ∈ Set.prod allIntegers (Set.prod allIntegers allIntegers) :=
  ⟨True.intro, True.intro, True.intro⟩

/-! Exercise 24. Fin 5 labels 1 through 5, the first Fin 4 labels a through d,
and the second Fin 4 labels α, β, γ, δ, each in increasing order. -/

private abbrev onPairs [BEq α] [BEq β]
    (pairs : List (α × β)) (x : α) (y : β) : Prop :=
  pairs.contains (x, y) = true

private abbrev a : Fin 4 := 0
private abbrev b : Fin 4 := 1
private abbrev c : Fin 4 := 2
private abbrev d : Fin 4 := 3

private abbrev alpha : Fin 4 := 0
private abbrev beta : Fin 4 := 1
private abbrev gamma : Fin 4 := 2
private abbrev delta : Fin 4 := 3

abbrev R24 : Relation (Fin 5) (Fin 4) := onPairs [(0, a), (0, b), (1, b), (1, d)]
abbrev S24 : Relation (Fin 4) (Fin 4) :=
  onPairs [(a, alpha), (a, beta), (b, alpha), (b, delta), (c, gamma)]
abbrev T24 : Relation (Fin 4) (Fin 5) :=
  onPairs [(alpha, 0), (alpha, 4), (alpha, 2), (beta, 0), (beta, 2), (delta, 3), (gamma, 3)]

/-- The literal printed pair (2,d) prevents R from being a relation into B = {a,b,c}. -/
theorem exercise24_printed_R_outside_B :
    R24 1 d ∧ ¬ (d = a ∨ d = b ∨ d = c) := by decide

theorem exercise24a_R :
    ∀ x y, Relation.inv R24 x y ↔ onPairs [(a, 0), (b, 0), (b, 1), (d, 1)] x y := by
  unfold Relation.inv
  decide

theorem exercise24a_S :
    ∀ x y, Relation.inv S24 x y ↔
      onPairs [(alpha, a), (beta, a), (alpha, b), (delta, b), (gamma, c)] x y := by
  unfold Relation.inv
  decide

theorem exercise24a_T :
    ∀ x y, Relation.inv T24 x y ↔
      onPairs [(0, alpha), (4, alpha), (2, alpha), (0, beta), (2, beta), (3, delta), (3, gamma)]
        x y := by
  unfold Relation.inv
  decide

theorem exercise24b_SR :
    ∀ x y, Relation.comp S24 R24 x y ↔
      onPairs [(0, alpha), (0, beta), (0, delta), (1, alpha), (1, delta)] x y := by
  unfold Relation.comp
  decide

theorem exercise24b_TS :
    ∀ x y, Relation.comp T24 S24 x y ↔
      onPairs [(a, 0), (a, 2), (a, 4), (b, 0), (b, 2), (b, 3), (b, 4), (c, 3)] x y := by
  unfold Relation.comp
  decide

private abbrev tsrPairs : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4)]

theorem exercise24b_TSR :
    ∀ x y, Relation.comp T24 (Relation.comp S24 R24) x y ↔ onPairs tsrPairs x y := by
  simp only [Relation.comp]
  decide

private theorem roundTrip_iff {A B C : Type} (R : Relation A B) (S : Relation B C)
    (T : Relation C A) (x y : A) :
    Relation.comp (Relation.inv R) (Relation.comp (Relation.inv S)
      (Relation.comp (Relation.inv T) (Relation.comp T (Relation.comp S R)))) x y ↔
      ∃ z, Relation.comp T (Relation.comp S R) x z ∧
        Relation.comp T (Relation.comp S R) y z := by
  simp only [Relation.comp, Relation.inv]
  constructor
  · rintro ⟨b', ⟨c', ⟨z, hx, hT⟩, hS⟩, hR⟩
    exact ⟨z, hx, c', ⟨b', hR, hS⟩, hT⟩
  · rintro ⟨z, hx, c', ⟨b', hR, hS⟩, hT⟩
    exact ⟨b', ⟨c', ⟨z, hx, hT⟩, hS⟩, hR⟩

theorem exercise24b_roundTrip :
    ∀ x y, Relation.comp (Relation.inv R24) (Relation.comp (Relation.inv S24)
      (Relation.comp (Relation.inv T24) (Relation.comp T24 (Relation.comp S24 R24)))) x y ↔
      onPairs [(0, 0), (0, 1), (1, 0), (1, 1)] x y := by
  simp only [roundTrip_iff, exercise24b_TSR]
  decide

-- List-valued answers describe each image, including empty rows.
abbrev R24row (x : Fin 5) : List (Fin 4) :=
  match x.val with
  | 0 => [a, b]
  | 1 => [b, d]
  | _ => []

abbrev S24row (x : Fin 4) : List (Fin 4) :=
  match x.val with
  | 0 => [alpha, beta]
  | 1 => [alpha, delta]
  | 2 => [gamma]
  | _ => []

abbrev T24row (x : Fin 4) : List (Fin 5) :=
  match x.val with
  | 0 => [0, 2, 4]
  | 1 => [0, 2]
  | _ => [3]

theorem exercise24c_R : ∀ x y, y ∈ Relation.imageAt R24 x ↔ (R24row x).contains y = true := by
  change ∀ x y, R24 x y ↔ _
  decide

theorem exercise24c_S : ∀ x y, y ∈ Relation.imageAt S24 x ↔ (S24row x).contains y = true := by
  change ∀ x y, S24 x y ↔ _
  decide

theorem exercise24c_T : ∀ x y, y ∈ Relation.imageAt T24 x ↔ (T24row x).contains y = true := by
  change ∀ x y, T24 x y ↔ _
  decide

end Exercises18To24

end MathematicalLanguage.Chapter02
