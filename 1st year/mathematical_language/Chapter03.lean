import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.PiLex
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Tactic

/-!
# Chapter 3. Relaciones y aplicaciones entre conjuntos

Based on Miguel Delgado Pineda and María José Muñoz Bouzo,
*Lenguaje matemático, conjuntos y números* (2010), pp. 75–119.
Sections 3.1–3.4 and the proposed exercises use Mathlib's sets, quotient types,
orders, and real numbers. Coordinate predicates describe the requested diagrams.

With Lean and Mathlib v4.28.0, run
`lake env lean /path/to/mathematical_language/Chapter03.lean` from a Mathlib checkout.
-/

namespace MathematicalLanguage.Chapter03

open Function Set
open scoped BigOperators

universe u v w

abbrev Rel (α : Type u) := α → α → Prop

def Anti {α : Type u} (r : Rel α) : Prop := ∀ ⦃a b⦄, r a b → r b a → a = b

def Partial {α : Type u} (r : Rel α) : Prop := Reflexive r ∧ Anti r ∧ Transitive r

def Total {α : Type u} (r : Rel α) : Prop := Partial r ∧ ∀ a b, r a b ∨ r b a

section Relations

variable {α : Type u}

def relationGraph (r : Rel α) : Set (α × α) := {p | r p.1 p.2}

def converse (r : Rel α) : Rel α := fun a b => r b a

def diagonal : Set (α × α) := {p | p.1 = p.2}

def relationComp (s r : Rel α) : Rel α := fun a c => ∃ b, r a b ∧ s b c

theorem reflexive_iff_graph (r : Rel α) : Reflexive r ↔ diagonal ⊆ relationGraph r := by
  constructor
  · rintro h ⟨a,b⟩ (he : a = b)
    exact he ▸ h a
  · intro h a
    exact h (show (a,a) ∈ diagonal from rfl)

theorem symmetric_iff_graph (r : Rel α) :
    Symmetric r ↔ relationGraph (converse r) ⊆ relationGraph r := by
  constructor
  · rintro h ⟨a,b⟩ hab
    exact h hab
  · intro h a b hab
    exact h (a := (b,a)) hab

theorem anti_iff_graph (r : Rel α) :
    Anti r ↔ relationGraph (converse r) ∩ relationGraph r ⊆ diagonal := by
  constructor
  · rintro h ⟨a,b⟩ ⟨hba,hab⟩
    exact h hab hba
  · intro h a b hab hba
    exact h (a := (a,b)) ⟨hba,hab⟩

theorem transitive_iff_graph (r : Rel α) :
    Transitive r ↔ relationGraph (relationComp r r) ⊆ relationGraph r := by
  constructor
  · rintro h ⟨a,c⟩ ⟨b,hab,hbc⟩
    exact h hab hbc
  · intro h a b c hab hbc
    exact h (a := (a,c)) ⟨b,hab,hbc⟩

/-! ### Equivalence relations and partitions (§3.2) -/

def eqClass (s : Setoid α) (x : α) : Set α := {y | s.r x y}

theorem eqClass_eq_iff (s : Setoid α) (x y : α) : eqClass s x = eqClass s y ↔ s.r x y := by
  constructor
  · intro h
    have hm : y ∈ eqClass s y := s.iseqv.refl y
    rwa [← h] at hm
  · intro h
    ext z
    exact ⟨fun hz => s.iseqv.trans (s.iseqv.symm h) hz, fun hz => s.iseqv.trans h hz⟩

theorem disjoint_classes (s : Setoid α) {x y : α} (h : ¬s.r x y) :
    Disjoint (eqClass s x) (eqClass s y) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  exact h (s.iseqv.trans hx (s.iseqv.symm hy))

def quotientClasses (s : Setoid α) : Set (Set α) := Set.range (eqClass s)

def IsPartition (P : Set (Set α)) : Prop :=
  (∀ x : α, ∃ A ∈ P, x ∈ A) ∧
    (∀ A ∈ P, A.Nonempty) ∧
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

theorem equivalence_partition (s : Setoid α) : IsPartition (quotientClasses s) := by
  refine ⟨fun x => ⟨eqClass s x, ⟨x,rfl⟩, s.iseqv.refl x⟩, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨x,s.iseqv.refl x⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    exact disjoint_classes s (fun hxy => h ((eqClass_eq_iff s x y).2 hxy))

def partitionSetoid (P : Set (Set α)) (h : IsPartition P) : Setoid α where
  r x y := ∃ A ∈ P, x ∈ A ∧ y ∈ A
  iseqv := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · obtain ⟨A,hA,hx⟩ := h.1 x
      exact ⟨A,hA,hx,hx⟩
    · rintro x y ⟨A,hA,hx,hy⟩
      exact ⟨A,hA,hy,hx⟩
    · rintro x y z ⟨A,hA,hx,hy⟩ ⟨B,hB,hy',hz⟩
      have he : A = B := by
        by_contra hn
        exact Set.disjoint_left.mp (h.2.2 A hA B hB hn) hy hy'
      exact ⟨A,hA,hx,he ▸ hz⟩

theorem partition_classes (P : Set (Set α)) (h : IsPartition P) :
    quotientClasses (partitionSetoid P h) = P := by
  ext A
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨B,hB,hx⟩ := h.1 x
    have he : eqClass (partitionSetoid P h) x = B := by
      ext y
      constructor
      · rintro ⟨C,hC,hxc,hy⟩
        have hc : C = B := by
          by_contra hn
          exact Set.disjoint_left.mp (h.2.2 C hC B hB hn) hxc hx
        exact hc ▸ hy
      · intro hy
        exact ⟨B,hB,hx,hy⟩
    rwa [he]
  · intro hA
    obtain ⟨x,hx⟩ := h.2.1 A hA
    refine ⟨x, ?_⟩
    ext y
    constructor
    · rintro ⟨B,hB,hxb,hy⟩
      have he : B = A := by
        by_contra hn
        exact Set.disjoint_left.mp (h.2.2 B hB A hA hn) hxb hx
      exact he ▸ hy
    · intro hy
      exact ⟨A,hA,hx,hy⟩

theorem quotient_projection_surjective (s : Setoid α) : Surjective (Quotient.mk s) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨x,rfl⟩

end Relations

section QuotientExamples

variable {α : Type u} [AddGroup α]

/-- Fixed directed segments have the same displacement exactly when equipollent. -/
def displacement (p : α × α) : α := p.2-p.1

def equipollence : Setoid (α × α) := Setoid.ker displacement

theorem equipollence_quotient : Nonempty (Quotient (equipollence (α := α)) ≃ α) := by
  let f : Quotient (equipollence (α := α)) → α :=
    Quotient.lift displacement (fun _ _ h => h)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro q r
    induction q using Quotient.inductionOn with
    | _ a =>
      induction r using Quotient.inductionOn with
      | _ b => exact fun h => Quotient.sound h
  · intro a
    exact ⟨Quotient.mk _ (0,a), by change a-0 = a; simp⟩

def integerPairs : Setoid (ℕ × ℕ) :=
  Setoid.ker (fun p => (p.1 : ℤ)-p.2)

theorem integerPairs_rel (p q : ℕ × ℕ) :
    integerPairs.r p q ↔ p.1+q.2 = p.2+q.1 := by
  change ((p.1 : ℤ)-p.2 = (q.1 : ℤ)-q.2) ↔ _
  omega

abbrev FractionPair := ℤ × {b : ℤ // b ≠ 0}

def fractionPairs : Setoid FractionPair :=
  Setoid.ker (fun p => (p.1 : ℚ)/(p.2.val : ℚ))

theorem fractionPairs_rel (p q : FractionPair) :
    fractionPairs.r p q ↔ p.1*q.2.val = p.2.val*q.1 := by
  change (p.1 : ℚ)/(p.2.val : ℚ) = (q.1 : ℚ)/(q.2.val : ℚ) ↔ _
  rw [div_eq_div_iff (by exact_mod_cast p.2.property) (by exact_mod_cast q.2.property), mul_comm (q.1 : ℚ)]
  exact_mod_cast (Iff.rfl : p.1*q.2.val = p.2.val*q.1 ↔ _)

def congruence (n : ℕ) : Setoid ℤ := Setoid.ker (fun a => (a : ZMod n))

theorem congruence_rel (n : ℕ) (a b : ℤ) :
    (congruence n).r a b ↔ (n : ℤ) ∣ b-a := ZMod.intCast_eq_intCast_iff_dvd_sub a b n

def periodRelation (p : ℝ) (a b : ℝ) := ∃ k : ℤ, a-b = (k : ℝ)*p

theorem period_equivalence (p : ℝ) : Equivalence (periodRelation p) := by
  refine ⟨fun a => ⟨0, by simp⟩, ?_, ?_⟩
  · rintro a b ⟨k,hk⟩
    refine ⟨-k, ?_⟩
    push_cast
    linarith only [hk]
  · rintro a b c ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l, ?_⟩
    push_cast
    linarith only [hk,hl]

theorem same_floor_iff_interval (x y : ℝ) :
    ⌊x⌋ = ⌊y⌋ ↔ ∃ k : ℤ, x ∈ Ico (k : ℝ) (k+1) ∧ y ∈ Ico (k : ℝ) (k+1) := by
  constructor
  · intro he
    exact ⟨⌊x⌋, ⟨Int.floor_le x, Int.lt_floor_add_one x⟩,
      he.symm ▸ ⟨Int.floor_le y, Int.lt_floor_add_one y⟩⟩
  · rintro ⟨k,hx,hy⟩
    exact (Int.floor_eq_iff.mpr hx).trans (Int.floor_eq_iff.mpr hy).symm

end QuotientExamples

section Orders

variable {α : Type u} {β : Type v}

def lexLe [LT α] [LE β] (a b : α × β) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

theorem le_partial [PartialOrder α] : Partial ((· ≤ ·) : Rel α) :=
  ⟨le_refl, fun _ _ h k => le_antisymm h k, fun _ _ _ h k => le_trans h k⟩

private def lexWith [LT α] (r : Rel β) (a b : α × β) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ r a.2 b.2)

private theorem lexWith_total [LinearOrder α] {r : Rel β} (hr : Total r) :
    Total (lexWith (α := α) r) := by
  refine ⟨⟨fun a => Or.inr ⟨rfl,hr.1.1 _⟩, ?_, ?_⟩, ?_⟩
  · rintro a b (h | ⟨h,h'⟩) (k | ⟨k,k'⟩)
    · exact (lt_asymm h k).elim
    · exact (lt_irrefl _ (k ▸ h)).elim
    · exact (lt_irrefl _ (h ▸ k)).elim
    · exact Prod.ext h (hr.1.2.1 h' k')
  · rintro a b c (h | ⟨h,h'⟩) (k | ⟨k,k'⟩)
    · exact Or.inl (h.trans k)
    · exact Or.inl (k ▸ h)
    · exact Or.inl (h.symm ▸ k)
    · exact Or.inr ⟨h.trans k,hr.1.2.2 h' k'⟩
  · intro a b
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases hr.2 a.2 b.2 with k | k
      · exact Or.inl (Or.inr ⟨h,k⟩)
      · exact Or.inr (Or.inr ⟨h.symm,k⟩)
    · exact Or.inr (Or.inl h)

theorem lex_total [LinearOrder α] [LinearOrder β] : Total (@lexLe α β _ _) :=
  lexWith_total ⟨le_partial,le_total⟩

theorem pullback_partial {r : Rel β} (hr : Partial r) (f : α → β) (hf : Injective f) :
    Partial (fun a b => r (f a) (f b)) :=
  ⟨fun a => hr.1 (f a), fun _ _ h k => hf (hr.2.1 h k), fun _ _ _ h k => hr.2.2 h k⟩

theorem pullback_total {r : Rel β} (hr : Total r) (f : α → β) (hf : Injective f) :
    Total (fun a b => r (f a) (f b)) := ⟨pullback_partial hr.1 f hf, fun a b => hr.2 (f a) (f b)⟩

def upper (r : Rel α) (A : Set α) : Set α := {x | ∀ y ∈ A, r y x}
def lower (r : Rel α) (A : Set α) : Set α := {x | ∀ y ∈ A, r x y}
def greatest (r : Rel α) (A : Set α) (a : α) : Prop := a ∈ A ∧ a ∈ upper r A
def least (r : Rel α) (A : Set α) (a : α) : Prop := a ∈ A ∧ a ∈ lower r A
abbrev IsSup (r : Rel α) (A : Set α) := least r (upper r A)
abbrev IsInf (r : Rel α) (A : Set α) := greatest r (lower r A)
def maximal (r : Rel α) (A : Set α) (a : α) : Prop := a ∈ A ∧ ∀ b ∈ A, r a b → b = a
def minimal (r : Rel α) (A : Set α) (a : α) : Prop := a ∈ A ∧ ∀ b ∈ A, r b a → b = a

theorem greatest_unique {r : Rel α} (hr : Anti r) {A : Set α} {a b : α}
    (ha : greatest r A a) (hb : greatest r A b) : a = b :=
  hr (hb.2 a ha.1) (ha.2 b hb.1)

theorem least_unique {r : Rel α} (hr : Anti r) {A : Set α} {a b : α}
    (ha : least r A a) (hb : least r A b) : a = b :=
  hr (ha.2 b hb.1) (hb.2 a ha.1)

theorem greatest_isSup {r : Rel α} {A : Set α} {a : α} (h : greatest r A a) : IsSup r A a :=
  ⟨h.2, fun _ hb => hb a h.1⟩

theorem least_isInf {r : Rel α} {A : Set α} {a : α} (h : least r A a) : IsInf r A a :=
  ⟨h.2, fun _ hb => hb a h.1⟩

theorem isSup_mem_iff_greatest {r : Rel α} {A : Set α} {a : α} :
    IsSup r A a ∧ a ∈ A ↔ greatest r A a :=
  ⟨fun h => ⟨h.2,h.1.1⟩, fun h => ⟨greatest_isSup h,h.1⟩⟩

theorem isInf_mem_iff_least {r : Rel α} {A : Set α} {a : α} :
    IsInf r A a ∧ a ∈ A ↔ least r A a :=
  ⟨fun h => ⟨h.2,h.1.1⟩, fun h => ⟨least_isInf h,h.1⟩⟩

theorem maximal_iff_greatest {r : Rel α} (hr : Total r) {A : Set α} {a : α} :
    maximal r A a ↔ greatest r A a := by
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb => ?_⟩
    rcases hr.2 b a with hba | hab
    · exact hba
    · rw [h b hb hab]
      exact hr.1.1 _
  · intro h
    exact ⟨h.1,fun b hb hab => hr.1.2.1 (h.2 b hb) hab⟩

theorem minimal_iff_least {r : Rel α} (hr : Total r) {A : Set α} {a : α} :
    minimal r A a ↔ least r A a := by
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb => ?_⟩
    rcases hr.2 a b with hab | hba
    · exact hab
    · rw [h b hb hba]
      exact hr.1.1 _
  · intro h
    exact ⟨h.1,fun b hb hba => hr.1.2.1 hba (h.2 b hb)⟩

theorem nat_well_ordered (A : Set ℕ) (hA : A.Nonempty) : ∃ a, least (· ≤ ·) A a := by
  classical
  have h : ∃ n : ℕ, n ∈ A := hA
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hx => Nat.find_min' h hx⟩

theorem real_least_upper_bound (A : Set ℝ) (hne : A.Nonempty) (hb : BddAbove A) :
    IsSup (· ≤ ·) A (sSup A) := isLUB_csSup hne hb

theorem subset_is_partial : Partial ((· ⊆ ·) : Rel (Set α)) :=
  ⟨fun _ => Subset.rfl, fun _ _ h k => Subset.antisymm h k, fun _ _ _ h k => Subset.trans h k⟩

end Orders

section Applications

variable {α : Type u} {β : Type v} {γ : Type w}

def IsApplication (r : α → β → Prop) : Prop := ∀ x, ∃! y, r x y

theorem application_iff_function (r : α → β → Prop) :
    IsApplication r ↔ ∃ f : α → β, ∀ x y, r x y ↔ f x = y := by
  constructor
  · intro h
    let f x := Classical.choose (h x)
    refine ⟨f, fun x y => ?_⟩
    have hs := Classical.choose_spec (h x)
    exact ⟨fun hy => (hs.2 y hy).symm, fun hy => hy ▸ hs.1⟩
  · rintro ⟨f,h⟩ x
    exact ⟨f x,(h x _).mpr rfl,fun y hy => ((h x y).mp hy).symm⟩

theorem application_empty_domain [IsEmpty α] (r : α → β → Prop) : IsApplication r :=
  fun a => isEmptyElim a

theorem no_application_to_empty [Nonempty α] [IsEmpty β] (r : α → β → Prop) :
    ¬IsApplication r := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨y,_⟩ := h x
  exact isEmptyElim y

theorem inverse_graph_iff (f : α → β) :
    IsApplication (fun y x => f x = y) ↔ Bijective f := by
  constructor
  · intro h
    refine ⟨fun a b he => ?_, fun y => ?_⟩
    · obtain ⟨x,_,hx⟩ := h (f b)
      exact (hx _ he).trans (hx _ rfl).symm
    · obtain ⟨x,hx,_⟩ := h y
      exact ⟨x,hx⟩
  · intro h y
    obtain ⟨x,hx⟩ := h.2 y
    exact ⟨x,hx,fun a ha => h.1 (ha.trans hx.symm)⟩

theorem composition_associative {δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) :
    (h ∘ g) ∘ f = h ∘ (g ∘ f) := rfl

theorem composition_identities (f : α → β) : f ∘ id = f ∧ id ∘ f = f := ⟨rfl,rfl⟩

theorem composition_properties (f : α → β) (g : β → γ) :
    (Injective f → Injective g → Injective (g ∘ f)) ∧
    (Surjective f → Surjective g → Surjective (g ∘ f)) :=
  ⟨fun hf hg => hg.comp hf, fun hf hg => hg.comp hf⟩

theorem bijective_iff_inverse (f : α → β) :
    Bijective f ↔ ∃ g : β → α, LeftInverse g f ∧ RightInverse g f := by
  constructor
  · intro hf
    let e := Equiv.ofBijective f hf
    exact ⟨e.symm,e.left_inv,e.right_inv⟩
  · rintro ⟨g,hl,hr⟩
    exact ⟨hl.injective,hr.surjective⟩

theorem inverse_unique {f : α → β} {g h : β → α}
    (hg : LeftInverse g f) (hh : RightInverse h f) : g = h := by
  funext y
  calc
    g y = g (f (h y)) := congrArg g (hh y).symm
    _ = h y := hg (h y)

theorem inverse_composition {f : α → β} {g : β → γ} {f' : β → α} {g' : γ → β}
    (hf : LeftInverse f' f) (hf' : RightInverse f' f)
    (hg : LeftInverse g' g) (hg' : RightInverse g' g) :
    LeftInverse (f' ∘ g') (g ∘ f) ∧ RightInverse (f' ∘ g') (g ∘ f) := by
  refine ⟨fun x => ?_,fun z => ?_⟩
  · change f' (g' (g (f x))) = x
    rw [hg,hf]
  · change g (f (f' (g' z))) = z
    rw [hf',hg']

theorem surjective_iff_rightInverse (f : α → β) : Surjective f ↔ ∃ g, RightInverse g f :=
  ⟨fun h => h.hasRightInverse, fun ⟨_,h⟩ => h.surjective⟩

/-- The construction in Theorem 3.61(2) requires a default element of the domain. -/
theorem injective_iff_leftInverse [Nonempty α] (f : α → β) :
    Injective f ↔ ∃ g, LeftInverse g f :=
  ⟨fun h => h.hasLeftInverse, fun ⟨_,h⟩ => h.injective⟩

theorem empty_domain_inverse_exception : Injective (fun x : Empty => nomatch x : Empty → Unit) ∧
    ¬∃ g : Unit → Empty, LeftInverse g (fun x => nomatch x) := by
  constructor
  · intro x
    exact isEmptyElim x
  · rintro ⟨g,_⟩
    exact isEmptyElim (g ())

def quotientToRange (f : α → β) : Quotient (Setoid.ker f) → Set.range f :=
  Quotient.lift (fun x => ⟨f x,⟨x,rfl⟩⟩) (fun _ _ h => Subtype.ext h)

theorem quotientToRange_bijective (f : α → β) : Bijective (quotientToRange f) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact fun h => Quotient.sound (congrArg Subtype.val h)
  · rintro ⟨_,x,rfl⟩
    exact ⟨Quotient.mk _ x,rfl⟩

noncomputable def canonicalBijection (f : α → β) : Quotient (Setoid.ker f) ≃ Set.range f :=
  Equiv.ofBijective _ (quotientToRange_bijective f)

theorem canonical_factorization (f : α → β) :
    f = Subtype.val ∘ canonicalBijection f ∘ Quotient.mk (Setoid.ker f) := rfl

theorem sine_range : Set.range Real.sin = Icc (-1) 1 := Real.range_sin

theorem choice_family {ι : Type u} {A : ι → Type v} (h : ∀ i, Nonempty (A i)) :
    Nonempty (∀ i, A i) := ⟨fun i => Classical.choice (h i)⟩

def Equinumerous (A : Type u) (B : Type v) : Prop := Nonempty (A ≃ B)

theorem equinumerous_refl (A : Type u) : Equinumerous A A := ⟨Equiv.refl _⟩

theorem equinumerous_symm {A : Type u} {B : Type v} :
    Equinumerous A B → Equinumerous B A := fun ⟨e⟩ => ⟨e.symm⟩

theorem equinumerous_trans {A : Type u} {B : Type v} {C : Type w} :
    Equinumerous A B → Equinumerous B C → Equinumerous A C := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩

theorem cantor_bernstein {f : α → β} {g : β → α} (hf : Injective f) (hg : Injective g) :
    Equinumerous α β := by
  obtain ⟨h,hh⟩ := Function.Embedding.schroeder_bernstein hf hg
  exact ⟨Equiv.ofBijective h hh⟩

end Applications

section DiscreteExercises

abbrev PositiveNat := {n : ℕ // 0 < n}
private def pnat (n : ℕ) (hn : 0 < n := by decide) : PositiveNat := ⟨n,hn⟩

def sumTwenty : Rel PositiveNat := fun x y => x.val+y.val = 20
def differsByOne : Rel PositiveNat := fun x y => x.val = y.val+1
def divides : Rel PositiveNat := fun x y => x.val ∣ y.val
def squareProduct : Rel PositiveNat := fun x y => IsSquare (x.val*y.val)

theorem problem01_a : ¬Reflexive ((· ≠ ·) : Rel PositiveNat) ∧
    Symmetric ((· ≠ ·) : Rel PositiveNat) ∧ ¬Anti ((· ≠ ·) : Rel PositiveNat) ∧
    ¬Transitive ((· ≠ ·) : Rel PositiveNat) := by
  have hne : pnat 1 ≠ pnat 2 := by decide
  exact ⟨fun h => h (pnat 1) rfl, fun _ _ h => Ne.symm h,
    fun h => hne (h hne hne.symm), fun h => h hne hne.symm rfl⟩

theorem problem01_b : Partial ((· ≤ ·) : Rel PositiveNat) ∧
    ¬Symmetric ((· ≤ ·) : Rel PositiveNat) := by
  exact ⟨le_partial, fun h => (by decide : ¬ (pnat 2 ≤ pnat 1)) (h (by decide : pnat 1 ≤ pnat 2))⟩

theorem problem01_c : ¬Reflexive sumTwenty ∧ Symmetric sumTwenty ∧
    ¬Anti sumTwenty ∧ ¬Transitive sumTwenty := by
  have h : sumTwenty (pnat 1) (pnat 19) := rfl
  have h' : sumTwenty (pnat 19) (pnat 1) := rfl
  refine ⟨fun hr => ?_, fun a b h => ?_, fun ha => ?_, fun ht => ?_⟩
  · have hh := hr (pnat 1)
    norm_num [sumTwenty, pnat] at hh
  · exact (Nat.add_comm ..).trans h
  · exact (by decide : pnat 1 ≠ pnat 19) (ha h h')
  · have hh := ht h h'
    norm_num [sumTwenty, pnat] at hh

theorem problem01_d : ¬Reflexive differsByOne ∧ ¬Symmetric differsByOne ∧
    Anti differsByOne ∧ ¬Transitive differsByOne := by
  have h : differsByOne (pnat 2) (pnat 1) := rfl
  refine ⟨fun hr => ?_, fun hs => ?_, ?_, fun ht => ?_⟩
  · have hh := hr (pnat 1)
    norm_num [differsByOne, pnat] at hh
  · have hh := hs h
    exact (by decide : ¬ (1 : ℕ) = 2+1) hh
  · intro a b (hab : a.val = b.val+1) (hba : b.val = a.val+1)
    omega
  · have hh := ht (show differsByOne (pnat 3) (pnat 2) from rfl) h
    exact (by decide : ¬ (3 : ℕ) = 1+1) hh

theorem problem01_e : Partial divides ∧ ¬Symmetric divides := by
  refine ⟨⟨fun _ => dvd_rfl, ?_, ?_⟩, ?_⟩
  · intro a b (h : a.val ∣ b.val) (k : b.val ∣ a.val)
    exact Subtype.ext (Nat.dvd_antisymm h k)
  · intro a b c h k
    exact dvd_trans h k
  · intro h
    exact (by decide : ¬ (2 : ℕ) ∣ 1) (h (show divides (pnat 1) (pnat 2) from by change (1 : ℕ) ∣ 2; decide))

theorem problem01_f : Equivalence squareProduct ∧ ¬Anti squareProduct := by
  refine ⟨⟨fun a => ⟨a.val,rfl⟩, ?_, ?_⟩, ?_⟩
  · intro a b (h : IsSquare (a.val*b.val))
    change IsSquare (b.val*a.val)
    simpa only [mul_comm] using h
  · intro a b c (hab : IsSquare (a.val*b.val)) (hbc : IsSquare (b.val*c.val))
    have h₁ : IsSquare ((a.val : ℚ)*b.val) := by
      exact_mod_cast Rat.isSquare_natCast_iff.mpr hab
    have h₂ : IsSquare ((b.val : ℚ)*c.val) := by
      exact_mod_cast Rat.isSquare_natCast_iff.mpr hbc
    have hsq : IsSquare ((b.val : ℚ)*b.val) := ⟨b.val,rfl⟩
    have hb : (b.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b.property)
    have h := (h₁.mul h₂).div hsq
    rw [show ((a.val : ℚ)*b.val*((b.val : ℚ)*c.val))/((b.val : ℚ)*b.val) =
      (a.val : ℚ)*c.val by field_simp] at h
    exact Rat.isSquare_natCast_iff.mp (by simpa only [Nat.cast_mul] using h)
  · intro h
    have h₁ : squareProduct (pnat 1) (pnat 4) := ⟨2,rfl⟩
    have h₂ : squareProduct (pnat 4) (pnat 1) := ⟨2,rfl⟩
    exact (by decide : pnat 1 ≠ pnat 4) (h h₁ h₂)

variable {α : Type u}

def either (r s : Rel α) : Rel α := fun a b => r a b ∨ s a b
def both (r s : Rel α) : Rel α := fun a b => r a b ∧ s a b
private def singleEdge (a b : α) : Rel α := fun x y => x = a ∧ y = b

theorem problem02_a [Nonempty α] {r : Rel α} (hr : Reflexive r) :
    (relationGraph (both r (converse r))).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact ⟨(x,x),hr x,hr x⟩

theorem problem02_a_empty : Reflexive (fun _ _ : Empty => False) ∧
    ¬(relationGraph (fun _ _ : Empty => False)).Nonempty := by
  exact ⟨fun x => isEmptyElim x, fun ⟨_,h⟩ => h⟩

theorem problem02_b :
    ∃ r : Rel Unit, Symmetric r ∧ ¬(relationGraph (both r (converse r))).Nonempty :=
  ⟨fun _ _ => False, fun _ _ h => h, fun ⟨_,h⟩ => h.1⟩

theorem problem02_c {r : Rel α} (hr : Symmetric r) : Symmetric (converse r) :=
  fun _ _ h => hr h

theorem problem02_d {r : Rel α} (hr : Anti r) : Anti (converse r) :=
  fun _ _ h k => hr k h

theorem problem02_e {r s : Rel α} (hr : Reflexive r) (_hs : Reflexive s) :
    Reflexive (either r s) := fun x => Or.inl (hr x)

theorem problem02_f {r s : Rel α} (hr : Reflexive r) (hs : Reflexive s) :
    Reflexive (both r s) := fun x => ⟨hr x,hs x⟩

private theorem singleEdge_transitive {a b : α} (h : a ≠ b) : Transitive (singleEdge a b) := by
  rintro _ _ _ ⟨_,he⟩ ⟨he',_⟩
  exact (h (he'.symm.trans he)).elim

private theorem singleEdge_anti (a b : α) : Anti (singleEdge a b) := by
  rintro x y ⟨hx,_⟩ ⟨hy,_⟩
  exact hx.trans hy.symm

theorem problem02_g :
    ∃ r s : Rel (Fin 3), Transitive r ∧ Transitive s ∧ ¬Transitive (either r s) := by
  refine ⟨singleEdge 0 1, singleEdge 1 2, singleEdge_transitive (by decide),
    singleEdge_transitive (by decide), ?_⟩
  intro h
  rcases h (x := 0) (y := 1) (z := 2) (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) with h | h
  · exact (by decide : (2 : Fin 3) ≠ 1) h.2
  · exact (by decide : (0 : Fin 3) ≠ 1) h.1

theorem problem02_h {r s : Rel α} (hr : Transitive r) (hs : Transitive s) :
    Transitive (both r s) := fun _ _ _ h k => ⟨hr h.1 k.1, hs h.2 k.2⟩

/-- Parts (i) and (j) print the same claim about unions. -/
theorem problem02_i_j :
    ∃ r s : Rel Bool, Anti r ∧ Anti s ∧ ¬Anti (either r s) := by
  refine ⟨singleEdge false true, singleEdge true false,
    singleEdge_anti _ _,singleEdge_anti _ _, ?_⟩
  intro h
  exact Bool.false_ne_true (h (a := false) (b := true) (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩))

theorem anti_intersection {r s : Rel α} (h : Anti r) : Anti (both r s) :=
  fun _ _ hab hba => h hab.1 hba.1

abbrev NonzeroReal := {x : ℝ // x ≠ 0}

def sameSign : Setoid NonzeroReal := Setoid.ker (fun x => 0 < x.val)

theorem problem03_rel (x y : NonzeroReal) : sameSign.r x y ↔ 0 < x.val*y.val := by
  change (0 < x.val) = (0 < y.val) ↔ _
  rw [propext_iff, mul_pos_iff]
  have hx := lt_or_gt_of_ne x.property
  have hy := lt_or_gt_of_ne y.property
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp [hx, hy, hx.not_gt, hy.not_gt]

theorem problem03_quotient : Nonempty (Quotient sameSign ≃ Bool) := by
  classical
  let sign (x : NonzeroReal) : Bool := decide (0 < x.val)
  have he (x y : NonzeroReal) : sign x = sign y ↔ sameSign.r x y := by
    change decide (0 < x.val) = decide (0 < y.val) ↔ (0 < x.val) = (0 < y.val)
    simp [decide_eq_decide]
  let f := Quotient.lift sign (fun x y h => (he x y).mpr h)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro q r
    induction q using Quotient.inductionOn with
    | _ x =>
      induction r using Quotient.inductionOn with
      | _ y => exact fun h => Quotient.sound ((he x y).mp h)
  · intro b
    cases b
    · exact ⟨Quotient.mk _ ⟨-1,by norm_num⟩, by change decide ((0 : ℝ) < -1) = false; simp⟩
    · exact ⟨Quotient.mk _ ⟨1,by norm_num⟩, by change decide ((0 : ℝ) < 1) = true; simp⟩

end DiscreteExercises

section ByteExercises

abbrev Byte := Fin 8 → Bool

def weight {n : ℕ} (a : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, (a i).toNat * 2^(i : ℕ)

theorem weight_succ {n : ℕ} (a : Fin (n+1) → Bool) :
    weight a = (a 0).toNat + 2 * weight (Fin.tail a) := by
  unfold weight
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Nat.mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ, pow_succ, Fin.tail]
  ac_rfl

theorem weight_lt {n : ℕ} (a : Fin n → Bool) : weight a < 2^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight_succ, pow_succ]
    have hi := ih (Fin.tail a)
    have hb : (a 0).toNat ≤ 1 := by cases a 0 <;> decide
    omega

theorem weight_injective (n : ℕ) :
    Function.Injective (@weight n) := by
  induction n with
  | zero =>
    intro a b _
    funext i
    exact i.elim0
  | succ n ih =>
    intro a b h
    rw [weight_succ, weight_succ] at h
    have hz : a 0 = b 0 := by
      cases ha : a 0 <;> cases hb : b 0 <;> simp [ha,hb] at * <;> omega
    rw [hz] at h
    have ht : Fin.tail a = Fin.tail b := ih (by omega : weight (Fin.tail a) = weight (Fin.tail b))
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, hz, ht]

def weightCount (a : Byte) : ℕ := ∑ i, (a i).toNat
def oddBitMax (a : Byte) : ℕ := max (max (a 1).toNat (a 3).toNat) (max (a 5).toNat (a 7).toNat)

def bitwiseLe : Rel Byte := fun a b => ∀ i, (a i).toNat * 2^(i : ℕ) ≤ (b i).toNat * 2^(i : ℕ)

def signedByteLe : Rel Byte := fun a b =>
  (b (Fin.last 7)).toNat < (a (Fin.last 7)).toNat ∨
    (a (Fin.last 7) = b (Fin.last 7) ∧ weight (Fin.init a) ≤ weight (Fin.init b))

private def bitAt (j : Fin 8) : Byte := fun i => decide (i = j)

theorem problem04_a : Equivalence (fun a b : Byte => weightCount a = weightCount b) ∧
    ¬Anti (fun a b : Byte => weightCount a = weightCount b) := by
  refine ⟨(Setoid.ker weightCount).iseqv,fun h => ?_⟩
  have he : weightCount (bitAt 0) = weightCount (bitAt 1) := by decide
  have hbit := congrFun (h he he.symm) (0 : Fin 8)
  exact (by decide : bitAt 0 0 ≠ bitAt 1 0) hbit

theorem problem04_b : Total (fun a b : Byte => weight a ≤ weight b) ∧
    ¬Symmetric (fun a b : Byte => weight a ≤ weight b) := by
  refine ⟨pullback_total ⟨le_partial,le_total⟩ weight (weight_injective 8),fun h => ?_⟩
  exact (by decide : ¬ weight (bitAt 1) ≤ weight (bitAt 0))
    (h (by decide : weight (bitAt 0) ≤ weight (bitAt 1)))

theorem problem04_c : Reflexive (fun a b : Byte => oddBitMax a ≤ oddBitMax b) ∧
    ¬Symmetric (fun a b : Byte => oddBitMax a ≤ oddBitMax b) ∧
    ¬Anti (fun a b : Byte => oddBitMax a ≤ oddBitMax b) ∧
    Transitive (fun a b : Byte => oddBitMax a ≤ oddBitMax b) := by
  let a := bitAt 0
  let b := bitAt 2
  let c := bitAt 1
  refine ⟨fun _ => le_rfl,fun h => ?_,fun h => ?_,fun _ _ _ => le_trans⟩
  · exact (by decide : ¬oddBitMax c ≤ oddBitMax a) (h (by decide : oddBitMax a ≤ oddBitMax c))
  · have he : oddBitMax a = oddBitMax b := by decide
    exact (by decide : a 0 ≠ b 0) (congrFun (h he.le he.ge) (0 : Fin 8))

theorem problem04_d : Partial bitwiseLe ∧ ¬Symmetric bitwiseLe := by
  refine ⟨⟨fun _ _ => le_rfl,?_,fun _ _ _ h k i => (h i).trans (k i)⟩,?_⟩
  · intro a b h k
    funext i
    have hp : 0 < (2 : ℕ)^(i : ℕ) := by positivity
    have he := le_antisymm (Nat.le_of_mul_le_mul_right (h i) hp) (Nat.le_of_mul_le_mul_right (k i) hp)
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h
    let a : Byte := fun _ => false
    let b : Byte := fun _ => true
    have hab : bitwiseLe a b := by intro i; simp [a,b]
    have hn : ¬ (b 0).toNat * 2^(0 : ℕ) ≤ (a 0).toNat * 2^(0 : ℕ) := by decide
    exact hn (h hab 0)

private def signedKey (a : Byte) : ℕ × ℕ :=
  ((!(a (Fin.last 7))).toNat, weight (Fin.init a))

private theorem signedKey_injective : Injective signedKey := by
  intro a b h
  have ht := congrArg Prod.fst h
  have hl : Fin.init a = Fin.init b := weight_injective _ (congrArg Prod.snd h)
  have ht' : a (Fin.last 7) = b (Fin.last 7) := by
    change (!(a (Fin.last 7))).toNat = (!(b (Fin.last 7))).toNat at ht
    cases ha : a (Fin.last 7) <;> cases hb : b (Fin.last 7) <;> simp_all
  funext i
  refine Fin.lastCases ht' (fun j => congrFun hl j) i

private theorem signedKey_rel (a b : Byte) : signedByteLe a b ↔ lexLe (signedKey a) (signedKey b) := by
  unfold signedByteLe lexLe signedKey
  cases ha : a (Fin.last 7) <;> cases hb : b (Fin.last 7) <;> simp

theorem problem04_e : Total signedByteLe ∧ ¬Symmetric signedByteLe := by
  have he : signedByteLe = fun a b => lexLe (signedKey a) (signedKey b) := by
    funext a b
    exact propext (signedKey_rel a b)
  refine ⟨he.symm ▸ pullback_total lex_total signedKey signedKey_injective, fun h => ?_⟩
  let a := bitAt 7
  let b := bitAt 0
  have hab : signedByteLe a b := Or.inl (by decide)
  have hn := h hab
  rcases hn with hn | ⟨hn,_⟩
  · exact (by decide : ¬ (a 7).toNat < (b 7).toNat) hn
  · exact (by decide : b 7 ≠ a 7) hn

end ByteExercises

section TripleOrders

abbrev Plane := ℝ × ℝ
abbrev Triple := ℝ × Plane

def printedOrder05a (a b : Triple) : Prop :=
  a.2.2 ≤ b.2.2 ∨
    (a.2.2 = b.2.2 ∧ a.1 ≤ b.1) ∨
    (a.2.2 = b.2.2 ∧ a.1 = b.1 ∧ a.2.1 ≤ b.2.1)

/-- The first non-strict alternative in the print already includes the tie cases. -/
theorem problem05_a_printed_iff (a b : Triple) : printedOrder05a a b ↔ a.2.2 ≤ b.2.2 := by
  unfold printedOrder05a
  constructor
  · rintro (h | ⟨h,_⟩ | ⟨h,_,_⟩) <;> first | exact h | exact h.le
  · exact Or.inl

theorem problem05_a : Reflexive printedOrder05a ∧ ¬Symmetric printedOrder05a ∧
    ¬Anti printedOrder05a ∧ Transitive printedOrder05a := by
  simp_rw [show printedOrder05a = fun a b => a.2.2 ≤ b.2.2 by
    funext a b; exact propext (problem05_a_printed_iff a b)]
  refine ⟨fun _ => le_rfl,fun h => ?_, fun h => ?_, fun _ _ _ => le_trans⟩
  · have he := h (x := ((0,0,0) : Triple)) (y := ((0,0,1) : Triple)) (by norm_num)
    norm_num at he
  · have he := h (a := ((0,0,0) : Triple)) (b := ((1,0,0) : Triple)) le_rfl le_rfl
    have := congrArg Prod.fst he
    norm_num at this

theorem problem05_b : Partial ((· ≤ ·) : Rel Triple) ∧ ¬Symmetric ((· ≤ ·) : Rel Triple) := by
  refine ⟨le_partial,fun h => ?_⟩
  have he := h (x := ((0,0,0) : Triple)) (y := ((1,0,0) : Triple)) ⟨by norm_num,le_rfl⟩
  have hp : (1 : ℝ) ≤ 0 := he.1
  norm_num at hp

def ratioRelation (a b : Triple) : Prop :=
  (a.1 = 0 ∧ b.1 = 0) ∨ (b.1*a.2.1 = a.1*b.2.1 ∧ b.1*a.2.2 = a.1*b.2.2)

theorem problem05_c : Reflexive ratioRelation ∧ Symmetric ratioRelation ∧
    ¬Anti ratioRelation ∧ ¬Transitive ratioRelation := by
  refine ⟨fun _ => Or.inr ⟨rfl,rfl⟩, ?_, ?_, ?_⟩
  · rintro a b (⟨h,k⟩ | ⟨h,k⟩)
    · exact Or.inl ⟨k,h⟩
    · exact Or.inr ⟨h.symm,k.symm⟩
  · intro h
    have he := h (a := (0,0,0)) (b := (1,0,0))
      (Or.inr ⟨by norm_num,by norm_num⟩) (Or.inr ⟨by norm_num,by norm_num⟩)
    have := congrArg Prod.fst he
    norm_num at this
  · intro h
    have he := h (x := (1,0,0)) (y := (0,0,0)) (z := (1,1,0))
      (Or.inr ⟨by norm_num,by norm_num⟩) (Or.inr ⟨by norm_num,by norm_num⟩)
    norm_num [ratioRelation] at he

def oneCoordinateDiffers (a b : Fin 3 → ℝ) : Prop := ∃! i, a i ≠ b i

private theorem oneChange (a b : Fin 3 → ℝ) (h : a 0 ≠ b 0) (h₁ : a 1 = b 1) (h₂ : a 2 = b 2) :
    oneCoordinateDiffers a b := by
  refine ⟨0,h,?_⟩
  intro i hi
  fin_cases i <;> simp_all

theorem problem05_d : ¬Reflexive oneCoordinateDiffers ∧ Symmetric oneCoordinateDiffers ∧
    ¬Anti oneCoordinateDiffers ∧ ¬Transitive oneCoordinateDiffers := by
  have hself (v : Fin 3 → ℝ) : ¬oneCoordinateDiffers v v := fun ⟨_,h,_⟩ => h rfl
  have hs : Symmetric oneCoordinateDiffers := by
    rintro a b ⟨i,hi,hu⟩
    exact ⟨i,Ne.symm hi,fun j hj => hu j (Ne.symm hj)⟩
  let a : Fin 3 → ℝ := ![0,0,0]
  let b : Fin 3 → ℝ := ![1,0,0]
  have hab := oneChange a b (by norm_num [a,b]) rfl rfl
  refine ⟨fun h => hself a (h a),hs,fun h => ?_,fun h => hself a (h hab (hs hab))⟩
  have := congrFun (h hab (hs hab)) (0 : Fin 3)
  norm_num [a,b] at this

def lexTriple (a b : Triple) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ lexLe a.2 b.2)

theorem lexTriple_total : Total lexTriple := lexWith_total lex_total

def rotateTriple (a : Triple) : Triple := (a.2.2,a.1,a.2.1)

theorem problem05_a_lex_order : Total (fun a b : Triple => lexTriple (rotateTriple a) (rotateTriple b)) :=
  pullback_total lexTriple_total rotateTriple (by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    injection h with hc hab
    injection hab with ha hb
    simp_all)

def lexTripleSecond (a b : Plane × ℝ) : Prop := lexTriple (a.1.1,a.1.2,a.2) (b.1.1,b.1.2,b.2)

theorem problem06_left : Total lexTriple := lexTriple_total

theorem problem06_right : Total lexTripleSecond :=
  pullback_total lexTriple_total (fun a : Plane × ℝ => (a.1.1,a.1.2,a.2)) (by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ h
    injection h with ha hbc
    injection hbc with hb hc
    simp_all)

theorem problem06_right_description (a b : Plane × ℝ) :
    lexTripleSecond a b ↔ a.1.1 < b.1.1 ∨ (a.1.1 = b.1.1 ∧ a.1.2 < b.1.2) ∨
      (a.1 = b.1 ∧ a.2 ≤ b.2) := by
  simp only [lexTripleSecond, lexTriple, lexLe, Prod.ext_iff]
  tauto

def closedInterval {α : Type*} (r : Rel α) (a b : α) : Set α := {x | r a x ∧ r x b}
def finalInterval {α : Type*} (r : Rel α) (a : α) : Set α := {x | r a x}

theorem problem06_left_final :
    finalInterval lexTriple (1,1,1) =
      {a | 1 < a.1 ∨ a.1 = 1 ∧ (1 < a.2.1 ∨ a.2.1 = 1 ∧ 1 ≤ a.2.2)} := by
  ext a
  simp [finalInterval, lexTriple, lexLe, eq_comm]

theorem problem06_left_interval :
    closedInterval lexTriple (0,0,0) (2,1,1) =
      {a | (0 < a.1 ∨ a.1 = 0 ∧ (0 < a.2.1 ∨ a.2.1 = 0 ∧ 0 ≤ a.2.2)) ∧
        (a.1 < 2 ∨ a.1 = 2 ∧ (a.2.1 < 1 ∨ a.2.1 = 1 ∧ a.2.2 ≤ 1))} := by
  ext a
  simp [closedInterval, lexTriple, lexLe, eq_comm]

theorem problem06_right_final :
    finalInterval lexTripleSecond ((0,1),1) =
      {a | 0 < a.1.1 ∨ a.1.1 = 0 ∧ (1 < a.1.2 ∨ a.1.2 = 1 ∧ 1 ≤ a.2)} := by
  ext a
  simp [finalInterval, lexTripleSecond, lexTriple, lexLe, eq_comm]

theorem problem06_right_interval :
    closedInterval lexTripleSecond ((0,0),0) ((1,1),1) =
      {a | (0 < a.1.1 ∨ a.1.1 = 0 ∧ (0 < a.1.2 ∨ a.1.2 = 0 ∧ 0 ≤ a.2)) ∧
        (a.1.1 < 1 ∨ a.1.1 = 1 ∧ (a.1.2 < 1 ∨ a.1.2 = 1 ∧ a.2 ≤ 1))} := by
  ext a
  simp [closedInterval, lexTripleSecond, lexTriple, lexLe, eq_comm]

def vectorLex {n : ℕ} (a b : Fin n → ℝ) : Prop := (toLex a : Lex (Fin n → ℝ)) ≤ toLex b

theorem problem07 (n : ℕ) : Total (@vectorLex n) :=
  pullback_total ⟨le_partial,le_total⟩ toLex (fun _ _ h => h)

theorem problem07_first_difference {n : ℕ} (a b : Fin n → ℝ) :
    vectorLex a b ↔ a = b ∨ ∃ i : Fin n, (∀ j < i, a j = b j) ∧ a i < b i := by
  unfold vectorLex
  rw [le_iff_eq_or_lt]
  rfl

theorem problem08 : Partial ((· ≤ ·) : Rel Triple) ∧ ¬(∀ a b : Triple, a ≤ b ∨ b ≤ a) := by
  refine ⟨le_partial,fun h => ?_⟩
  rcases h (0,1,0) (1,0,0) with h | h
  · have he : (1:ℝ) ≤ 0 := h.2.1
    norm_num at he
  · have he : (1:ℝ) ≤ 0 := h.1
    norm_num at he

theorem problem08_final :
    finalInterval (· ≤ ·) ((1,1,1) : Triple) =
      {a : Triple | 1 ≤ a.1 ∧ 1 ≤ a.2.1 ∧ 1 ≤ a.2.2} := rfl

theorem problem08_interval :
    closedInterval (· ≤ ·) ((0,0,0) : Triple) (2,1,1) =
      {a : Triple | 0 ≤ a.1 ∧ a.1 ≤ 2 ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ 1 ∧ 0 ≤ a.2.2 ∧ a.2.2 ≤ 1} := by
  ext a
  change (0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2) ∧ (a.1 ≤ 2 ∧ a.2.1 ≤ 1 ∧ a.2.2 ≤ 1) ↔ _
  simp only [Set.mem_setOf_eq]
  tauto

theorem problem09 (n : ℕ) : Partial (fun a b : Fin n → ℝ => ∀ i, a i ≤ b i) := le_partial

end TripleOrders

section PlanarBounds

abbrev LexPlane : Rel Plane := lexLe
abbrev ProdPlane : Rel Plane := (· ≤ ·)

def rectangleA : Set Plane := {p | (1 < p.1 ∧ p.1 < 2) ∧ (3 ≤ p.2 ∧ p.2 ≤ 4)}
def verticalB : Set Plane := {p | 2 < p.1 ∧ p.1 < 3}
def horizontalC : Set Plane := {p | 1 ≤ p.2 ∧ p.2 ≤ 2}
def cornerD : Set Plane := {p | max p.1 p.2 = 1}

private theorem upper_of_greatest {r : Rel Plane} (hr : Transitive r) {S : Set Plane} {m : Plane}
    (hm : greatest r S m) (p : Plane) : p ∈ upper r S ↔ r m p :=
  ⟨fun h => h m hm.1,fun h x hx => hr (hm.2 x hx) h⟩

private theorem lower_of_least {r : Rel Plane} (hr : Transitive r) {S : Set Plane} {m : Plane}
    (hm : least r S m) (p : Plane) : p ∈ lower r S ↔ r p m :=
  ⟨fun h => h m hm.1,fun h x hx => hr h (hm.2 x hx)⟩

private theorem lex_strip_bounds (S : Set Plane) (a b : ℝ) (hab : a < b)
    (hS : ∀ p ∈ S, a < p.1 ∧ p.1 < b)
    (hcover : ∀ x, a < x → x < b → ∃ y, (x,y) ∈ S)
    (p : Plane) :
    (p ∈ upper LexPlane S ↔ b ≤ p.1) ∧ (p ∈ lower LexPlane S ↔ p.1 ≤ a) := by
  constructor
  · constructor
    · intro hu
      by_contra! hp
      let x := (max a p.1+b)/2
      have hx : max a p.1 < b := max_lt hab hp
      have hax : a < x := by dsimp [x]; linarith [le_max_left a p.1]
      have hxb : x < b := by dsimp [x]; linarith
      have hpx : p.1 < x := by dsimp [x]; linarith [le_max_right a p.1]
      obtain ⟨y,hy⟩ := hcover x hax hxb
      rcases hu (x,y) hy with h | ⟨h,_⟩
      · exact (lt_asymm hpx h).elim
      · exact hpx.ne h.symm
    · intro hp q hq
      exact Or.inl ((hS q hq).2.trans_le hp)
  · constructor
    · intro hu
      by_contra! hp
      let x := (a+min b p.1)/2
      have hx : a < min b p.1 := lt_min hab hp
      have hax : a < x := by dsimp [x]; linarith
      have hxb : x < b := by dsimp [x]; linarith [min_le_left b p.1]
      have hxp : x < p.1 := by dsimp [x]; linarith [min_le_right b p.1]
      obtain ⟨y,hy⟩ := hcover x hax hxb
      rcases hu (x,y) hy with h | ⟨h,_⟩
      · exact (lt_asymm hxp h).elim
      · exact hxp.ne h.symm
    · intro hp q hq
      exact Or.inl (hp.trans_lt (hS q hq).1)

private theorem lex_strip_no_extrema (S : Set Plane) (a b : ℝ)
    (h : ∀ p : Plane, (p ∈ upper LexPlane S ↔ b ≤ p.1) ∧
      (p ∈ lower LexPlane S ↔ p.1 ≤ a)) :
    (¬∃ p, IsSup LexPlane S p) ∧ (¬∃ p, IsInf LexPlane S p) ∧
      (∀ p, ¬maximal LexPlane S p) ∧ (∀ p, ¬minimal LexPlane S p) := by
  have hs : ¬∃ p, IsSup LexPlane S p := by
    rintro ⟨p,hp,hle⟩
    let q : Plane := (p.1,p.2-1)
    have hq : q ∈ upper LexPlane S := (h q).1.mpr ((h p).1.mp hp)
    rcases hle q hq with hlt | ⟨_,hineq⟩
    · exact lt_irrefl _ hlt
    · change p.2 ≤ p.2-1 at hineq
      linarith
  have hi : ¬∃ p, IsInf LexPlane S p := by
    rintro ⟨p,hp,hle⟩
    let q : Plane := (p.1,p.2+1)
    have hq : q ∈ lower LexPlane S := (h q).2.mpr ((h p).2.mp hp)
    rcases hle q hq with hlt | ⟨_,hineq⟩
    · exact lt_irrefl _ hlt
    · change p.2+1 ≤ p.2 at hineq
      linarith
  exact ⟨hs,hi,fun p hp => hs ⟨p,greatest_isSup ((maximal_iff_greatest lex_total).mp hp)⟩,
    fun p hp => hi ⟨p,least_isInf ((minimal_iff_least lex_total).mp hp)⟩⟩

theorem problem10_a_lex_bounds (p : Plane) :
    (p ∈ upper LexPlane rectangleA ↔ 2 ≤ p.1) ∧ (p ∈ lower LexPlane rectangleA ↔ p.1 ≤ 1) :=
  lex_strip_bounds rectangleA 1 2 (by norm_num) (fun _ h => h.1)
    (fun _ h₁ h₂ => ⟨3,⟨⟨h₁,h₂⟩,le_rfl,by norm_num⟩⟩) p

theorem problem10_a_lex :
    (¬∃ p, IsSup LexPlane rectangleA p) ∧ (¬∃ p, IsInf LexPlane rectangleA p) ∧
      (∀ p, ¬maximal LexPlane rectangleA p) ∧ (∀ p, ¬minimal LexPlane rectangleA p) :=
  lex_strip_no_extrema _ 1 2 problem10_a_lex_bounds

theorem problem10_b_lex_bounds (p : Plane) :
    (p ∈ upper LexPlane verticalB ↔ 3 ≤ p.1) ∧ (p ∈ lower LexPlane verticalB ↔ p.1 ≤ 2) :=
  lex_strip_bounds _ 2 3 (by norm_num) (fun _ h => h) (fun _ h₁ h₂ => ⟨0,h₁,h₂⟩) p

theorem problem10_b_lex :
    (¬∃ p, IsSup LexPlane verticalB p) ∧ (¬∃ p, IsInf LexPlane verticalB p) ∧
      (∀ p, ¬maximal LexPlane verticalB p) ∧ (∀ p, ¬minimal LexPlane verticalB p) :=
  lex_strip_no_extrema _ 2 3 problem10_b_lex_bounds

theorem problem10_a_prod_bounds (p : Plane) :
    (p ∈ upper ProdPlane rectangleA ↔ 2 ≤ p.1 ∧ 4 ≤ p.2) ∧
      (p ∈ lower ProdPlane rectangleA ↔ p.1 ≤ 1 ∧ p.2 ≤ 3) := by
  let m : ℝ := 3/2
  have hm₁ : 1 < m := by norm_num [m]
  have hm₂ : m < 2 := by norm_num [m]
  constructor
  · constructor
    · intro h
      refine ⟨?_,(h (m,4) ⟨⟨hm₁,hm₂⟩,by norm_num,le_rfl⟩).2⟩
      by_contra! hp
      let x := (max (1:ℝ) p.1+2)/2
      have hmax : max (1:ℝ) p.1 < 2 := max_lt (by norm_num) hp
      have hx₁ : 1 < x := by dsimp [x]; linarith [le_max_left (1:ℝ) p.1]
      have hx₂ : x < 2 := by dsimp [x]; linarith
      have hx₃ : p.1 < x := by dsimp [x]; linarith [le_max_right (1:ℝ) p.1]
      exact (not_le_of_gt hx₃) (h (x,4) ⟨⟨hx₁,hx₂⟩,by norm_num,le_rfl⟩).1
    · rintro ⟨h₁,h₂⟩ q hq
      exact ⟨hq.1.2.le.trans h₁,hq.2.2.trans h₂⟩
  · constructor
    · intro h
      refine ⟨?_,(h (m,3) ⟨⟨hm₁,hm₂⟩,le_rfl,by norm_num⟩).2⟩
      by_contra! hp
      let x := (1+min (2:ℝ) p.1)/2
      have hmin : 1 < min (2:ℝ) p.1 := lt_min (by norm_num) hp
      have hx₁ : 1 < x := by dsimp [x]; linarith
      have hx₂ : x < 2 := by dsimp [x]; linarith [min_le_left (2:ℝ) p.1]
      have hx₃ : x < p.1 := by dsimp [x]; linarith [min_le_right (2:ℝ) p.1]
      exact (not_le_of_gt hx₃) (h (x,3) ⟨⟨hx₁,hx₂⟩,le_rfl,by norm_num⟩).1
    · rintro ⟨h₁,h₂⟩ q hq
      exact ⟨h₁.trans hq.1.1.le,h₂.trans hq.2.1⟩

theorem problem10_a_prod :
    IsSup ProdPlane rectangleA (2,4) ∧ IsInf ProdPlane rectangleA (1,3) ∧
      (∀ p, ¬maximal ProdPlane rectangleA p) ∧ (∀ p, ¬minimal ProdPlane rectangleA p) := by
  refine ⟨⟨(problem10_a_prod_bounds _).1.mpr ⟨le_rfl,le_rfl⟩,
      fun p hp => (problem10_a_prod_bounds p).1.mp hp⟩,
    ⟨(problem10_a_prod_bounds _).2.mpr ⟨le_rfl,le_rfl⟩,
      fun p hp => (problem10_a_prod_bounds p).2.mp hp⟩, ?_, ?_⟩
  · rintro p ⟨hp,hmax⟩
    obtain ⟨⟨h₁,h₂⟩,hy⟩ := hp
    have he := hmax ((p.1+2)/2,p.2) ⟨⟨by linarith,by linarith⟩,hy⟩ ⟨by linarith,le_rfl⟩
    have hh : (p.1+2)/2 = p.1 := congrArg Prod.fst he
    linarith
  · rintro p ⟨hp,hmin⟩
    obtain ⟨⟨h₁,h₂⟩,hy⟩ := hp
    have he := hmin ((p.1+1)/2,p.2) ⟨⟨by linarith,by linarith⟩,hy⟩ ⟨by linarith,le_rfl⟩
    have hh : (p.1+1)/2 = p.1 := congrArg Prod.fst he
    linarith

theorem problem10_b_prod :
    (∀ p, p ∉ upper ProdPlane verticalB) ∧ (∀ p, p ∉ lower ProdPlane verticalB) ∧
      (∀ p, ¬maximal ProdPlane verticalB p) ∧ (∀ p, ¬minimal ProdPlane verticalB p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have h : p.2+1 ≤ p.2 := (hp ((5/2:ℝ),p.2+1) ⟨by norm_num,by norm_num⟩).2
    linarith
  · intro p hp
    have h : p.2 ≤ p.2-1 := (hp ((5/2:ℝ),p.2-1) ⟨by norm_num,by norm_num⟩).2
    linarith
  · rintro p ⟨hp,hmax⟩
    have he := hmax (p.1,p.2+1) hp ⟨le_rfl,by linarith⟩
    have hh : p.2+1 = p.2 := congrArg Prod.snd he
    linarith
  · rintro p ⟨hp,hmin⟩
    have he := hmin (p.1,p.2-1) hp ⟨le_rfl,by linarith⟩
    have hh : p.2-1 = p.2 := congrArg Prod.snd he
    linarith

private theorem horizontal_unbounded {r : Rel Plane} (hfirst : ∀ a b, r a b → a.1 ≤ b.1) :
    (∀ p, p ∉ upper r horizontalC) ∧ (∀ p, p ∉ lower r horizontalC) := by
  constructor
  · intro p h
    have := hfirst _ _ (h (p.1+1,1) ⟨le_rfl,by norm_num⟩)
    change p.1+1 ≤ p.1 at this
    linarith
  · intro p h
    have := hfirst _ _ (h (p.1-1,1) ⟨le_rfl,by norm_num⟩)
    change p.1 ≤ p.1-1 at this
    linarith

private theorem lex_fst (a b : Plane) (h : LexPlane a b) : a.1 ≤ b.1 :=
  h.elim LT.lt.le (fun e => e.1.le)

theorem problem10_c_lex :
    (∀ p, p ∉ upper LexPlane horizontalC) ∧ (∀ p, p ∉ lower LexPlane horizontalC) ∧
      (∀ p, ¬maximal LexPlane horizontalC p) ∧ (∀ p, ¬minimal LexPlane horizontalC p) := by
  obtain ⟨hu,hl⟩ := horizontal_unbounded lex_fst
  exact ⟨hu,hl,fun p h => hu p ((maximal_iff_greatest lex_total).mp h).2,
    fun p h => hl p ((minimal_iff_least lex_total).mp h).2⟩

theorem problem10_c_prod :
    (∀ p, p ∉ upper ProdPlane horizontalC) ∧ (∀ p, p ∉ lower ProdPlane horizontalC) ∧
      (∀ p, ¬maximal ProdPlane horizontalC p) ∧ (∀ p, ¬minimal ProdPlane horizontalC p) := by
  obtain ⟨hu,hl⟩ := horizontal_unbounded (r := ProdPlane) (fun _ _ h => h.1)
  refine ⟨hu,hl,?_,?_⟩
  · rintro p ⟨hp,hmax⟩
    have he := hmax (p.1+1,p.2) hp ⟨by linarith,le_rfl⟩
    have hh : p.1+1 = p.1 := congrArg Prod.fst he
    linarith
  · rintro p ⟨hp,hmin⟩
    have he := hmin (p.1-1,p.2) hp ⟨by linarith,le_rfl⟩
    have hh : p.1-1 = p.1 := congrArg Prod.fst he
    linarith

private theorem cornerD_properties (p : Plane) (h : p ∈ cornerD) :
    p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ (p.1 = 1 ∨ p.2 = 1) := by
  change max p.1 p.2 = 1 at h
  refine ⟨h ▸ le_max_left _ _,h ▸ le_max_right _ _,?_⟩
  rcases le_total p.1 p.2 with h₁ | h₂
  · right; rwa [max_eq_right h₁] at h
  · left; rwa [max_eq_left h₂] at h

private theorem cornerD_no_lower {r : Rel Plane} (hfirst : ∀ a b, r a b → a.1 ≤ b.1)
    (p : Plane) : p ∉ lower r cornerD := by
  intro h
  let z := min p.1 (1:ℝ)-1
  have hz : z ≤ 1 := by dsimp [z]; linarith [min_le_right p.1 (1:ℝ)]
  have hm : (z,1) ∈ cornerD := max_eq_right hz
  have hle : p.1 ≤ z := hfirst p (z,1) (h _ hm)
  dsimp [z] at hle
  linarith [min_le_left p.1 (1:ℝ)]

theorem problem10_d_lex :
    greatest LexPlane cornerD (1,1) ∧ (∀ p, p ∉ lower LexPlane cornerD) ∧
      (∀ p, p ∈ upper LexPlane cornerD ↔ LexPlane (1,1) p) := by
  have hmax : greatest LexPlane cornerD (1,1) := by
    refine ⟨max_self _,fun p hp => ?_⟩
    obtain ⟨h₁,h₂,_⟩ := cornerD_properties p hp
    exact (lt_or_eq_of_le h₁).elim Or.inl (fun he => Or.inr ⟨he,h₂⟩)
  exact ⟨hmax,cornerD_no_lower lex_fst,upper_of_greatest lex_total.1.2.2 hmax⟩

theorem problem10_d_prod :
    greatest ProdPlane cornerD (1,1) ∧ (∀ p, p ∉ lower ProdPlane cornerD) ∧
      (∀ p, p ∈ upper ProdPlane cornerD ↔ 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
      (∀ p, ¬minimal ProdPlane cornerD p) := by
  have hmax : greatest ProdPlane cornerD (1,1) :=
    ⟨max_self _,fun p hp => ⟨(cornerD_properties p hp).1,(cornerD_properties p hp).2.1⟩⟩
  refine ⟨hmax,cornerD_no_lower (fun _ _ h => h.1),upper_of_greatest (r := ProdPlane) (fun _ _ _ => le_trans) hmax,?_⟩
  rintro p ⟨hp,hmin⟩
  obtain ⟨hx,hy,hxy⟩ := cornerD_properties p hp
  rcases hxy with he | he
  · have hm : (p.1,p.2-1) ∈ cornerD := by
      change max p.1 (p.2-1) = 1
      rw [he,max_eq_left (by linarith)]
    have hh : p.2-1 = p.2 := congrArg Prod.snd (hmin _ hm ⟨le_rfl,by linarith⟩)
    linarith
  · have hm : (p.1-1,p.2) ∈ cornerD := by
      change max (p.1-1) p.2 = 1
      rw [he,max_eq_right (by linarith)]
    have hh : p.1-1 = p.1 := congrArg Prod.fst (hmin _ hm ⟨by linarith,le_rfl⟩)
    linarith

def powerBoundary (n : ℕ) : Set Plane := {p | |p.1| ^ n + |p.2| ^ n = 1}

theorem diamondBoundary : powerBoundary 1 = {p : Plane | |p.1| + |p.2| = 1} := by
  ext p
  simp [powerBoundary]

theorem circleBoundary : powerBoundary 2 = {p : Plane | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  ext p
  simp [powerBoundary, sq_abs]

private theorem boundary_axes {n : ℕ} (hn : n ≠ 0) :
    ((1,0):Plane) ∈ powerBoundary n ∧ ((0,1):Plane) ∈ powerBoundary n ∧
      ((-1,0):Plane) ∈ powerBoundary n ∧ ((0,-1):Plane) ∈ powerBoundary n := by
  simp [powerBoundary, hn]

private theorem boundary_unit_bounds {n : ℕ} (hn : n ≠ 0) {p : Plane} (hp : p ∈ powerBoundary n) :
    |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
  change |p.1| ^ n + |p.2| ^ n = 1 at hp
  constructor
  · by_contra! h
    have ht := pow_lt_pow_left₀ h zero_le_one hn
    linarith only [hp, one_pow (M := ℝ) n, ht, pow_nonneg (abs_nonneg p.2) n]
  · by_contra! h
    have ht := pow_lt_pow_left₀ h zero_le_one hn
    linarith only [hp, one_pow (M := ℝ) n, ht, pow_nonneg (abs_nonneg p.1) n]

private theorem boundary_unit_forces_zero {n : ℕ} (_hn : n ≠ 0) {p : Plane} (hp : p ∈ powerBoundary n)
    (hx : |p.1| = 1) : p.2 = 0 := by
  change |p.1| ^ n + |p.2| ^ n = 1 at hp
  rw [hx,one_pow] at hp
  have hz : |p.2| ^ n = 0 := by linarith only [hp]
  exact abs_eq_zero.mp (eq_zero_of_pow_eq_zero hz)

theorem boundary_lex_extrema {n : ℕ} (hn : n ≠ 0) :
    greatest LexPlane (powerBoundary n) (1,0) ∧ least LexPlane (powerBoundary n) (-1,0) := by
  obtain ⟨h1,_,h2,_⟩ := boundary_axes hn
  constructor
  · refine ⟨h1,?_⟩
    intro p hp
    have h := le_trans (le_abs_self p.1) (boundary_unit_bounds hn hp).1
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h,le_of_eq (boundary_unit_forces_zero hn hp (by rw [h,abs_one]))⟩
  · refine ⟨h2,?_⟩
    intro p hp
    have h : -1 ≤ p.1 := by
      linarith only [neg_abs_le p.1,(boundary_unit_bounds hn hp).1]
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h,le_of_eq (boundary_unit_forces_zero hn hp (by rw [← h,abs_neg,abs_one])).symm⟩

theorem boundary_prod_bounds {n : ℕ} (hn : n ≠ 0) (p : Plane) :
    (p ∈ upper (· ≤ ·) (powerBoundary n) ↔ 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
      (p ∈ lower (· ≤ ·) (powerBoundary n) ↔ p.1 ≤ -1 ∧ p.2 ≤ -1) := by
  obtain ⟨h1,h2,h3,h4⟩ := boundary_axes hn
  constructor
  · refine ⟨fun h => ⟨(h (1,0) h1).1,(h (0,1) h2).2⟩,?_⟩
    rintro ⟨hx,hy⟩ q hq
    obtain ⟨hqx,hqy⟩ := boundary_unit_bounds hn hq
    exact ⟨(le_abs_self _).trans (hqx.trans hx),(le_abs_self _).trans (hqy.trans hy)⟩
  · refine ⟨fun h => ⟨(h (-1,0) h3).1,(h (0,-1) h4).2⟩,?_⟩
    rintro ⟨hx,hy⟩ q hq
    obtain ⟨hqx,hqy⟩ := boundary_unit_bounds hn hq
    exact ⟨by linarith only [hx,hqx,neg_abs_le q.1],by linarith only [hy,hqy,neg_abs_le q.2]⟩

theorem boundary_prod_sup_inf {n : ℕ} (hn : n ≠ 0) :
    least (· ≤ ·) (upper (· ≤ ·) (powerBoundary n)) (1,1) ∧
      greatest (· ≤ ·) (lower (· ≤ ·) (powerBoundary n)) (-1,-1) := by
  constructor
  · exact ⟨(boundary_prod_bounds hn _).1.mpr ⟨le_rfl,le_rfl⟩,
      fun p hp => (boundary_prod_bounds hn p).1.mp hp⟩
  · exact ⟨(boundary_prod_bounds hn _).2.mpr ⟨le_rfl,le_rfl⟩,
      fun p hp => (boundary_prod_bounds hn p).2.mp hp⟩

theorem boundary_prod_no_extrema {n : ℕ} (hn : n ≠ 0) :
    (¬∃ p, greatest (· ≤ ·) (powerBoundary n) p) ∧
      (¬∃ p, least (· ≤ ·) (powerBoundary n) p) := by
  constructor
  · rintro ⟨p,hp,hupper⟩
    obtain ⟨hx,hy⟩ := (boundary_prod_bounds hn p).1.mp hupper
    obtain ⟨hpx,hpy⟩ := boundary_unit_bounds hn hp
    have hex : p.1 = 1 := le_antisymm ((le_abs_self _).trans hpx) hx
    have hey : p.2 = 1 := le_antisymm ((le_abs_self _).trans hpy) hy
    change |p.1| ^ n + |p.2| ^ n = 1 at hp
    rw [hex,hey] at hp
    norm_num at hp
  · rintro ⟨p,hp,hlower⟩
    obtain ⟨hx,hy⟩ := (boundary_prod_bounds hn p).2.mp hlower
    obtain ⟨hpx,hpy⟩ := boundary_unit_bounds hn hp
    have hex : p.1 = -1 := by linarith only [hx,hpx,neg_abs_le p.1]
    have hey : p.2 = -1 := by linarith only [hy,hpy,neg_abs_le p.2]
    change |p.1| ^ n + |p.2| ^ n = 1 at hp
    rw [hex,hey] at hp
    norm_num at hp

theorem boundary_maximal {n : ℕ} (hn : n ≠ 0) (p : Plane) :
    maximal (· ≤ ·) (powerBoundary n) p ↔ p ∈ powerBoundary n ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  constructor
  · rintro ⟨hp,hmax⟩
    refine ⟨hp,?_,?_⟩
    · by_contra! h
      have hq : (-p.1,p.2) ∈ powerBoundary n := by simpa [powerBoundary] using hp
      have he := congrArg Prod.fst (hmax _ hq ⟨by linarith only [h],le_rfl⟩)
      change -p.1 = p.1 at he
      linarith only [he,h]
    · by_contra! h
      have hq : (p.1,-p.2) ∈ powerBoundary n := by simpa [powerBoundary] using hp
      have he := congrArg Prod.snd (hmax _ hq ⟨le_rfl,by linarith only [h]⟩)
      change -p.2 = p.2 at he
      linarith only [he,h]
  · rintro ⟨hp,hx,hy⟩
    refine ⟨hp,?_⟩
    rintro q hq ⟨hqx,hqy⟩
    change |p.1| ^ n + |p.2| ^ n = 1 at hp
    change |q.1| ^ n + |q.2| ^ n = 1 at hq
    rw [abs_of_nonneg hx,abs_of_nonneg hy] at hp
    rw [abs_of_nonneg (hx.trans hqx),abs_of_nonneg (hy.trans hqy)] at hq
    apply Prod.ext
    · by_contra he
      have ht := pow_lt_pow_left₀ (lt_of_le_of_ne hqx (fun h => he h.symm)) hx hn
      have hl := pow_le_pow_left₀ hy hqy n
      linarith only [hp,hq,ht,hl]
    · by_contra he
      have ht := pow_lt_pow_left₀ (lt_of_le_of_ne hqy (fun h => he h.symm)) hy hn
      have hl := pow_le_pow_left₀ hx hqx n
      linarith only [hp,hq,ht,hl]

theorem boundary_minimal {n : ℕ} (hn : n ≠ 0) (p : Plane) :
    minimal (· ≤ ·) (powerBoundary n) p ↔ p ∈ powerBoundary n ∧ p.1 ≤ 0 ∧ p.2 ≤ 0 := by
  have hsym (a : Plane) : ((-a.1,-a.2):Plane) ∈ powerBoundary n ↔ a ∈ powerBoundary n := by
    simp [powerBoundary]
  have he : minimal (· ≤ ·) (powerBoundary n) p ↔ maximal (· ≤ ·) (powerBoundary n) (-p.1,-p.2) := by
    constructor
    · rintro ⟨hp,hmin⟩
      refine ⟨(hsym p).mpr hp, ?_⟩
      rintro q hq ⟨h1,h2⟩
      have hle : ((-q.1,-q.2):Plane) ≤ p := ⟨by linarith only [h1],by linarith only [h2]⟩
      have he := hmin _ ((hsym q).mpr hq) hle
      exact Prod.ext (by simpa using congrArg (fun a : Plane => -a.1) he)
        (by simpa using congrArg (fun a : Plane => -a.2) he)
    · rintro ⟨hp,hmax⟩
      refine ⟨(hsym p).mp hp, ?_⟩
      rintro q hq ⟨h1,h2⟩
      have hle : ((-p.1,-p.2):Plane) ≤ (-q.1,-q.2) := ⟨neg_le_neg h1,neg_le_neg h2⟩
      have he := hmax _ ((hsym q).mpr hq) hle
      exact Prod.ext (by simpa using congrArg (fun a : Plane => -a.1) he)
        (by simpa using congrArg (fun a : Plane => -a.2) he)
  rw [he, boundary_maximal hn]
  simp [powerBoundary]


/-- Substituting n = 1 gives exercise 10(E), and n = 2 gives exercise 10(F). -/
theorem problem10_e_f_lex {n : ℕ} (hn : n ≠ 0) :
    greatest LexPlane (powerBoundary n) (1,0) ∧ least LexPlane (powerBoundary n) (-1,0) ∧
      (∀ p, p ∈ upper LexPlane (powerBoundary n) ↔ LexPlane (1,0) p) ∧
      (∀ p, p ∈ lower LexPlane (powerBoundary n) ↔ LexPlane p (-1,0)) := by
  obtain ⟨hg,hl⟩ := boundary_lex_extrema hn
  exact ⟨hg,hl,upper_of_greatest lex_total.1.2.2 hg,lower_of_least lex_total.1.2.2 hl⟩

theorem problem10_e_f_prod {n : ℕ} (hn : n ≠ 0) :
    (∀ p : Plane, (p ∈ upper ProdPlane (powerBoundary n) ↔ 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
      (p ∈ lower ProdPlane (powerBoundary n) ↔ p.1 ≤ -1 ∧ p.2 ≤ -1)) ∧
      IsSup ProdPlane (powerBoundary n) (1,1) ∧ IsInf ProdPlane (powerBoundary n) (-1,-1) ∧
      (¬∃ p, greatest ProdPlane (powerBoundary n) p) ∧
      (¬∃ p, least ProdPlane (powerBoundary n) p) ∧
      (∀ p, maximal ProdPlane (powerBoundary n) p ↔ p ∈ powerBoundary n ∧ 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
      (∀ p, minimal ProdPlane (powerBoundary n) p ↔ p ∈ powerBoundary n ∧ p.1 ≤ 0 ∧ p.2 ≤ 0) :=
  ⟨boundary_prod_bounds hn,(boundary_prod_sup_inf hn).1,(boundary_prod_sup_inf hn).2,
    (boundary_prod_no_extrema hn).1,(boundary_prod_no_extrema hn).2,boundary_maximal hn,boundary_minimal hn⟩

end PlanarBounds

section FunctionOrders

variable {ι : Type u} {α : Type v}

def offFinite (r : Rel α) (f g : ι → α) : Prop :=
  ∃ E : Set ι, E.Finite ∧ ∀ i ∉ E, r (f i) (g i)

theorem offFinite_reflexive {r : Rel α} (hr : Reflexive r) :
    Reflexive (offFinite (ι := ι) r) := fun f => ⟨∅,finite_empty,fun i _ => hr (f i)⟩

theorem offFinite_transitive {r : Rel α} (hr : Transitive r) :
    Transitive (offFinite (ι := ι) r) := by
  rintro f g h ⟨E,hE,hfg⟩ ⟨F,hF,hgh⟩
  refine ⟨E ∪ F,hE.union hF,fun i hi => ?_⟩
  exact hr (hfg i (fun h => hi (Or.inl h))) (hgh i (fun h => hi (Or.inr h)))

def finiteChangeSetoid (ι : Type u) (α : Type v) : Setoid (ι → α) where
  r := offFinite Eq
  iseqv := by
    refine ⟨offFinite_reflexive (fun _ => rfl), ?_, ?_⟩
    · rintro f g ⟨E,hE,h⟩
      exact ⟨E,hE,fun i hi => (h i hi).symm⟩
    · intro a b c hab hbc
      exact offFinite_transitive (r := Eq) (fun _ _ _ => Eq.trans) hab hbc

abbrev FiniteChangeQuotient (ι : Type u) (α : Type v) := Quotient (finiteChangeSetoid ι α)

theorem finiteChange_quotient_eq (f g : ι → α) :
    (Quotient.mk (finiteChangeSetoid ι α) f = Quotient.mk (finiteChangeSetoid ι α) g) ↔
      {i | f i ≠ g i}.Finite := by
  constructor
  · intro h
    obtain ⟨E,hE,hfg⟩ : offFinite Eq f g := Quotient.exact h
    exact hE.subset (fun i (hi : f i ≠ g i) => by by_contra hni; exact hi (hfg i hni))
  · intro h
    apply Quotient.sound
    exact ⟨_,h,fun i hi => by simpa using hi⟩

private theorem offFinite_le_not_anti [Nonempty ι] : ¬Anti (offFinite (ι := ι) ((· ≤ ·) : Rel ℝ)) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let f : ι → ℝ := fun j => if j = i then 1 else 0
  let g : ι → ℝ := fun _ => 0
  have hfg : offFinite (· ≤ ·) f g :=
    ⟨{i},finite_singleton _,fun j hj => by simp at hj; simp [f,g,hj]⟩
  have hgf : offFinite (· ≤ ·) g f :=
    ⟨{i},finite_singleton _,fun j hj => by simp at hj; simp [f,g,hj]⟩
  intro h
  have he := congrFun (h hfg hgf) i
  norm_num [f,g] at he

private theorem offFinite_le_not_symm [Infinite ι] :
    ¬Symmetric (offFinite (ι := ι) ((· ≤ ·) : Rel ℝ)) := by
  intro h
  let zero : ι → ℝ := fun _ => 0
  let one : ι → ℝ := fun _ => 1
  have h01 : offFinite (· ≤ ·) zero one := ⟨∅,finite_empty,fun _ _ => by norm_num [zero,one]⟩
  obtain ⟨E,hE,h10⟩ := h h01
  have he : (univ : Set ι) ⊆ E := by
    intro i _
    by_contra hn
    have hp : (1 : ℝ) ≤ 0 := h10 i hn
    norm_num at hp
  exact Set.infinite_univ (hE.subset he)

theorem offFinite_le_classification [Infinite ι] :
    Reflexive (offFinite (ι := ι) ((· ≤ ·) : Rel ℝ)) ∧
      ¬Symmetric (offFinite (ι := ι) ((· ≤ ·) : Rel ℝ)) ∧
      ¬Anti (offFinite (ι := ι) ((· ≤ ·) : Rel ℝ)) ∧
      Transitive (offFinite (ι := ι) ((· ≤ ·) : Rel ℝ)) :=
  ⟨offFinite_reflexive le_refl,offFinite_le_not_symm,offFinite_le_not_anti,
    offFinite_transitive (fun _ _ _ => le_trans)⟩

theorem pointwise_le_classification [Nonempty ι] :
    Partial ((· ≤ ·) : Rel (ι → ℝ)) ∧ ¬Symmetric ((· ≤ ·) : Rel (ι → ℝ)) := by
  refine ⟨le_partial,fun h => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have he := h (x := fun _ => (0 : ℝ)) (y := fun _ => 1) (fun _ => by norm_num)
  have hp : (1 : ℝ) ≤ 0 := he i
  norm_num at hp

theorem pointwise_equality (f g : ι → α) : (∀ i, f i = g i) ↔ f = g :=
  ⟨funext, fun h => congrFun h⟩

def equalityQuotientEquiv (α : Type u) : Quotient (Setoid.ker (id : α → α)) ≃ α where
  toFun := Quotient.lift id (fun _ _ h => h)
  invFun := Quotient.mk _
  left_inv q := by induction q using Quotient.inductionOn; rfl
  right_inv a := rfl

theorem problem11_a :
    ¬Partial (offFinite (ι := ℕ) ((· ≤ ·) : Rel ℝ)) ∧
      ¬Equivalence (offFinite (ι := ℕ) ((· ≤ ·) : Rel ℝ)) :=
  ⟨fun h => offFinite_le_not_anti h.2.1,fun h => offFinite_le_not_symm (fun _ _ he => h.symm he)⟩

theorem problem11_b : Equivalence (offFinite (ι := ℕ) (Eq : Rel ℝ)) :=
  (finiteChangeSetoid ℕ ℝ).iseqv

theorem problem11_c : Partial ((· ≤ ·) : Rel (ℕ → ℝ)) ∧ ¬Symmetric ((· ≤ ·) : Rel (ℕ → ℝ)) :=
  pointwise_le_classification

theorem problem11_d (f g : ℕ → ℝ) : (∀ i, f i = g i) ↔ f = g := pointwise_equality f g

theorem problem12_a : Partial ((· ≤ ·) : Rel (ℝ → ℝ)) ∧ ¬Symmetric ((· ≤ ·) : Rel (ℝ → ℝ)) :=
  pointwise_le_classification

theorem problem12_b (f g : ℝ → ℝ) : (∀ i, f i = g i) ↔ f = g := pointwise_equality f g

theorem problem12_c :
    ¬Partial (offFinite (ι := ℝ) ((· ≤ ·) : Rel ℝ)) ∧
      ¬Equivalence (offFinite (ι := ℝ) ((· ≤ ·) : Rel ℝ)) :=
  ⟨fun h => offFinite_le_not_anti h.2.1,fun h => offFinite_le_not_symm (fun _ _ he => h.symm he)⟩

theorem problem12_d : Equivalence (offFinite (ι := ℝ) (Eq : Rel ℝ)) :=
  (finiteChangeSetoid ℝ ℝ).iseqv

end FunctionOrders

section ApplicationExercises

theorem problem13_a : Injective Nat.succ ∧ ¬Surjective Nat.succ :=
  ⟨fun _ _ h => Nat.succ.inj h, fun h => by obtain ⟨n,hn⟩ := h 0; omega⟩

theorem problem13_b : Surjective Nat.pred ∧ ¬Injective Nat.pred :=
  ⟨fun n => ⟨n+1,rfl⟩,fun h => Nat.zero_ne_one (h (show Nat.pred 0 = Nat.pred 1 from rfl))⟩

theorem problem13_c : ¬Surjective (fun _ : ℕ => (0 : ℕ)) ∧ ¬Injective (fun _ : ℕ => (0 : ℕ)) :=
  ⟨fun h => by obtain ⟨_,hn⟩ := h 1; exact Nat.zero_ne_one hn,
    fun h => Nat.zero_ne_one (h (a₁ := 0) (a₂ := 1) rfl)⟩

theorem problem13_d : Bijective (id : ℕ → ℕ) := ⟨injective_id,surjective_id⟩

def problem14 : Matrix (Fin 2) (Fin 2) ℝ ≃ (Fin 4 → ℝ) where
  toFun m i := m ((finProdFinEquiv (m := 2) (n := 2)).symm i).1 ((finProdFinEquiv (m := 2) (n := 2)).symm i).2
  invFun v i j := v ((finProdFinEquiv (m := 2) (n := 2)) (i,j))
  left_inv m := by funext i j; simp
  right_inv v := by funext k; simp

theorem problem15_a (x : ℝ) :
    (x + 2 ≠ 0 ∧ x^2 - 1 ≠ 0) ↔ x ≠ -2 ∧ x ≠ -1 ∧ x ≠ 1 := by
  have hsq : x^2 - 1 = (x-1)*(x+1) := by ring
  rw [hsq, mul_ne_zero_iff]
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨fun h => ha (by linarith), fun h => hc (by linarith), fun h => hb (by linarith)⟩
  · rintro ⟨ha,hb,hc⟩
    exact ⟨fun h => ha (by linarith), fun h => hc (by linarith), fun h => hb (by linarith)⟩

theorem problem15_b (x : ℝ) : 0 ≤ 1-x^2 ↔ -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · intro h
    constructor
    · by_contra! hh
      nlinarith only [h,mul_pos (show 0 < -1-x by linarith only [hh]) (show 0 < 1-x by linarith only [hh])]
    · by_contra! hh
      nlinarith only [h,mul_pos (show 0 < x-1 by linarith only [hh]) (show 0 < x+1 by linarith only [hh])]
  · rintro ⟨h1,h2⟩
    nlinarith only [mul_nonneg (show 0 ≤ 1-x by linarith only [h2]) (show 0 ≤ 1+x by linarith only [h1])]

theorem problem15_c (x : ℝ) : 0 < x^3-x ↔ (-1 < x ∧ x < 0) ∨ 1 < x := by
  have hf : x^3-x = x*((x-1)*(x+1)) := by ring
  rw [hf,mul_pos_iff,mul_pos_iff,mul_neg_iff]
  constructor
  · rintro (⟨hp,⟨h1,h2⟩ | ⟨h1,h2⟩⟩ | ⟨hn,⟨h1,h2⟩ | ⟨h1,h2⟩⟩)
    · exact Or.inr (by linarith only [h1])
    · exfalso; linarith only [hp,h2]
    · exfalso; linarith only [hn,h1]
    · exact Or.inl ⟨by linarith only [h2],hn⟩
  · rintro (⟨h1,h2⟩ | h)
    · exact Or.inr ⟨h2,Or.inr ⟨by linarith only [h2],by linarith only [h1]⟩⟩
    · exact Or.inl ⟨by linarith only [h],Or.inl ⟨by linarith only [h],by linarith only [h]⟩⟩

theorem problem15_d (x : ℝ) :
    (4-x^2 ≠ 0 ∧ 0 ≤ (x^2-1)/(4-x^2)) ↔
      (-2 < x ∧ x ≤ -1) ∨ (1 ≤ x ∧ x < 2) := by
  constructor
  · rintro ⟨hn,hq⟩
    have hd : 0 < 4-x^2 := by
      rcases lt_or_gt_of_ne hn with hn | hp
      · have hbad := (div_nonneg_iff.1 hq)
        rcases hbad with hpos | hneg
        · linarith only [hpos.2,hn]
        · linarith only [hneg.1,hn]
      · exact hp
    have hnum : 0 ≤ x^2-1 := (div_nonneg_iff.1 hq).resolve_right (fun h => (not_le_of_gt hd) h.2) |>.1
    have hlo : -2 < x := by
      by_contra! h
      nlinarith only [hd,mul_nonneg (show 0 ≤ -2-x by linarith only [h]) (show 0 ≤ 2-x by linarith only [h])]
    have hhi : x < 2 := by
      by_contra! h
      nlinarith only [hd,mul_nonneg (show 0 ≤ x-2 by linarith only [h]) (show 0 ≤ x+2 by linarith only [h])]
    by_cases hs : x ≤ -1
    · exact Or.inl ⟨hlo,hs⟩
    · refine Or.inr ⟨?_,hhi⟩
      by_contra! ht
      nlinarith only [hnum,mul_pos (show 0 < 1-x by linarith only [ht]) (show 0 < 1+x by push_neg at hs; linarith only [hs])]
  · intro h
    have hlo : -2 < x := by rcases h with h | h <;> linarith [h.1]
    have hhi : x < 2 := by rcases h with h | h <;> linarith [h.2]
    have hd : 0 < 4-x^2 := by
      nlinarith only [mul_pos (show 0 < 2-x by linarith only [hhi]) (show 0 < 2+x by linarith only [hlo])]
    refine ⟨hd.ne',div_nonneg ?_ hd.le⟩
    rcases h with ⟨_,h⟩ | ⟨h,_⟩
    · nlinarith only [mul_nonneg (show 0 ≤ -1-x by linarith only [h]) (show 0 ≤ 1-x by linarith only [h])]
    · nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith only [h]) (show 0 ≤ x+1 by linarith only [h])]
private theorem normalized_onto (b : ℝ) : Function.Surjective (fun x : ℝ => x^3 + b*x) := by
  intro y
  let m := 1 + |b| + |y|
  have hm : 1 ≤ m := by unfold m; linarith [abs_nonneg b, abs_nonneg y]
  have hm0 : 0 ≤ m := le_trans (by norm_num) hm
  have hm1 : 0 ≤ m - |b| - 1 := by unfold m; linarith [abs_nonneg y]
  have hmy : |y| ≤ m := by unfold m; linarith [abs_nonneg b]
  have h1 : m * m ≤ m^3 := by
    nlinarith only [mul_nonneg (sq_nonneg m) (show 0 ≤ m - 1 by linarith only [hm])]
  have h2 : -|b| * m ≤ b * m := mul_le_mul_of_nonneg_right (neg_abs_le b) hm0
  have h3 := mul_nonneg hm0 hm1
  have hbound : |y| ≤ m^3 + b * m := by nlinarith only [h1,h2,h3,hmy]
  have hcont : Continuous (fun x : ℝ => x^3 + b*x) :=
    (continuous_id.pow 3).add (continuous_const.mul continuous_id)
  have hmem : y ∈ Icc ((-m)^3 + b*(-m)) (m^3+b*m) := by
    constructor
    · nlinarith only [hbound, neg_abs_le y]
    · exact (le_abs_self y).trans hbound
  obtain ⟨x, _, h⟩ := intermediate_value_Icc (by linarith only [hm0] : -m ≤ m)
    hcont.continuousOn hmem
  exact ⟨x,h⟩

theorem problem16_c_surjective {a b : ℝ} (ha : a ≠ 0) :
    Function.Surjective (fun x : ℝ => a * x^3 + b*x) := by
  intro y
  obtain ⟨x,h⟩ := normalized_onto (b/a) (y/a)
  refine ⟨x,?_⟩
  change x^3 + (b/a)*x = y/a at h
  field_simp [ha] at h
  linarith only [h]

theorem problem16_c_injective {a b : ℝ} (ha : a ≠ 0) :
    Function.Injective (fun x : ℝ => a * x^3 + b*x) ↔ 0 ≤ b/a := by
  constructor
  · intro h
    by_contra! hbad
    let x := Real.sqrt (-(b/a))
    have hx : 0 < x := Real.sqrt_pos.2 (by linarith only [hbad])
    have hs : x^2 = -(b/a) := Real.sq_sqrt (by linarith only [hbad])
    have hz : a * x^2 + b = 0 := by
      rw [hs]
      field_simp [ha]
      ring
    have he : a * x^3 + b*x = a * (0:ℝ)^3 + b*0 := by
      nlinarith only [congrArg (fun z : ℝ => x*z) hz]
    exact hx.ne' (h he)
  · intro hb x y h
    have hmon : StrictMono (fun z : ℝ => z^3 + (b/a)*z) := by
      intro x y hxy
      exact add_lt_add_of_lt_of_le ((show Odd (3 : ℕ) by decide).strictMono_pow hxy)
        (mul_le_mul_of_nonneg_left hxy.le hb)
    apply hmon.injective
    change x^3 + (b/a)*x = y^3+(b/a)*y
    field_simp [ha]
    nlinarith only [h]
theorem problem16_a {a b : ℝ} (ha : a ≠ 0) : Bijective (fun x : ℝ => a*x+b) := by
  constructor
  · intro x y h
    exact mul_left_cancel₀ ha (by linarith only [h])
  · intro y
    exact ⟨(y-b)/a, by field_simp; ring⟩

theorem problem16_b {a b : ℝ} (ha : a ≠ 0) :
    ¬Injective (fun x : ℝ => a*x^2+b) ∧ ¬Surjective (fun x : ℝ => a*x^2+b) := by
  constructor
  · intro h
    exact (by norm_num : (1:ℝ) ≠ -1) (h (by norm_num : a*(1:ℝ)^2+b = a*(-1:ℝ)^2+b))
  · intro h
    obtain ⟨x,hx⟩ := h (b-a)
    have hn : x^2 = -1 := mul_left_cancel₀ ha (by linarith only [hx])
    nlinarith only [hn,sq_nonneg x]

noncomputable def cubicSquareBranch (x : ℝ) : ℝ := if x ≤ 0 then x^3 else x^2

theorem problem16_d : Bijective cubicSquareBranch := by
  constructor
  · apply StrictMono.injective
    intro x y h
    rcases le_or_gt y 0 with hy | hy
    · rw [cubicSquareBranch, if_pos (h.le.trans hy), cubicSquareBranch, if_pos hy]
      exact (show Odd (3:ℕ) by decide).strictMono_pow h
    · simp only [cubicSquareBranch, if_neg hy.not_ge]
      split_ifs with hx
      · exact ((show x^3 ≤ 0 by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hx])).trans_lt (by positivity)
      · exact pow_lt_pow_left₀ h (le_of_not_ge hx) (by decide)
  · intro y
    rcases le_or_gt y 0 with hy | hy
    · let a := (-y) ^ (1/3:ℝ)
      have ha : 0 ≤ a := Real.rpow_nonneg (neg_nonneg.mpr hy) _
      have hc : a^3 = -y := by
        dsimp [a]
        rw [← Real.rpow_mul_natCast (neg_nonneg.mpr hy), show (1/3:ℝ)*(↑(3:ℕ)) = 1 by norm_num, Real.rpow_one]
      refine ⟨-a,?_⟩
      rw [cubicSquareBranch, if_pos (neg_nonpos.mpr ha)]
      nlinarith only [hc]
    · exact ⟨Real.sqrt y, by rw [cubicSquareBranch, if_neg (Real.sqrt_pos.2 hy).not_ge, Real.sq_sqrt hy.le]⟩

noncomputable def signedSqrt (x : ℝ) : ℝ := if x ≤ 0 then -Real.sqrt (-x) else Real.sqrt x

theorem problem16_e_corrected : Bijective signedSqrt := by
  constructor
  · apply StrictMono.injective
    intro x y h
    rcases le_or_gt y 0 with hy | hy
    · rw [signedSqrt, if_pos (h.le.trans hy), signedSqrt, if_pos hy]
      exact neg_lt_neg (Real.sqrt_lt_sqrt (neg_nonneg.mpr hy) (neg_lt_neg h))
    · simp only [signedSqrt, if_neg hy.not_ge]
      split_ifs with hx
      · exact (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans_lt (Real.sqrt_pos.2 hy)
      · exact Real.sqrt_lt_sqrt (le_of_not_ge hx) h
  · intro y
    rcases le_or_gt y 0 with hy | hy
    · refine ⟨-(y^2),?_⟩
      rw [signedSqrt, if_pos (neg_nonpos.mpr (sq_nonneg _)), neg_neg, Real.sqrt_sq_eq_abs, abs_of_nonpos hy, neg_neg]
    · refine ⟨y^2,?_⟩
      rw [signedSqrt, if_neg (by positivity : 0 < y^2).not_ge, Real.sqrt_sq hy.le]

theorem problem16_e_printed :
    Injective (fun x : {x : ℝ // 0 ≤ x} => Real.sqrt x.val) ∧
      ¬Surjective (fun x : {x : ℝ // 0 ≤ x} => Real.sqrt x.val) := by
  constructor
  · intro a b h
    exact Subtype.ext ((Real.sqrt_inj a.property b.property).mp h)
  · intro h
    obtain ⟨x,hx⟩ := h (-1)
    linarith only [Real.sqrt_nonneg x.val,hx]

theorem problem16_f :
    ¬Injective (fun x : ℝ => Real.sqrt (x^2)) ∧
      ¬Surjective (fun x : ℝ => Real.sqrt (x^2)) := by
  constructor
  · intro h
    apply (by norm_num : (1:ℝ) ≠ -1)
    exact h (by simp)
  · intro h
    obtain ⟨x,hx⟩ := h (-1)
    linarith only [Real.sqrt_nonneg (x^2),hx]

theorem problem16_c_bijective {a b : ℝ} (ha : a ≠ 0) :
    Bijective (fun x : ℝ => a*x^3+b*x) ↔ 0 ≤ b/a :=
  ⟨fun h => (problem16_c_injective ha).mp h.1,
    fun h => ⟨(problem16_c_injective ha).mpr h,problem16_c_surjective ha⟩⟩

/-- The printed negative arm has the radicand x. Its real domain is the nonnegative ray. -/
theorem problem16_e_printed_domain (x : ℝ) :
    ((x ≤ 0 ∧ 0 ≤ x) ∨ (0 < x ∧ 0 ≤ x)) ↔ 0 ≤ x := by
  constructor
  · rintro (h | h) <;> exact h.2
  · intro h
    rcases le_or_gt x 0 with hx | hx
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩

theorem problem16_e_printed_branch (x : ℝ) (hx : 0 ≤ x) :
    (if x ≤ 0 then -√x else √x) = √x := by
  split_ifs with h
  · rw [le_antisymm h hx,Real.sqrt_zero,neg_zero]
  · rfl

theorem problem17 {α : Type u} (f : α → α) {n : ℕ} (hn : 0 < n)
    (h : f^[n] = id) : Bijective f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply (bijective_iff_inverse f).2
  refine ⟨f^[k], fun x => ?_, fun x => ?_⟩
  · rw [← Function.iterate_succ_apply (f := f) k x, h]
    rfl
  · rw [← Function.iterate_succ_apply' (f := f) k x, h]
    rfl

abbrev Bit := Fin 2

def gateOR (x y : Bit) : Bit := max x y
def gateAND (x y : Bit) : Bit := ⟨x.val*y.val, by have := x.isLt; have := y.isLt; interval_cases x.val <;> omega⟩
def gateNOT (x : Bit) : Bit := ⟨1 - x.val, by omega⟩

theorem problem18_a (x y : Bit) : (gateNOT (gateOR x y)).val = 1-max x.val y.val := by
  fin_cases x <;> fin_cases y <;> decide

theorem problem18_b (x y : Bit) :
    gateOR (gateAND x (gateNOT y)) (gateAND (gateNOT x) y) = 1 ↔ x ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

theorem problem18_c (x y : Bit) : gateOR x (gateNOT y) = 1 ↔ (y = 1 → x = 1) := by
  fin_cases x <;> fin_cases y <;> decide

theorem problem18_d (x y : Bit) :
    gateAND (gateOR x (gateNOT y)) (gateOR (gateNOT x) y) = 1 ↔ x = y := by
  fin_cases x <;> fin_cases y <;> decide

theorem problem19_a (α : Type u) : Injective (fun x : α => ({x} : Set α)) := by
  intro x y h
  change ({x} : Set α) = {y} at h
  have hx : x ∈ ({y} : Set α) := h ▸ Set.mem_singleton x
  exact Set.mem_singleton_iff.mp hx

theorem problem19_b (α : Type u) [Nonempty α] : ∃ f : Set α → α, Surjective f := by
  obtain ⟨g,hg⟩ := (problem19_a α).hasLeftInverse
  exact ⟨g,hg.surjective⟩

theorem problem19_b_empty : ¬Nonempty (Set Empty → Empty) :=
  fun ⟨f⟩ => isEmptyElim (f ∅)

theorem cantor_diagonal (α : Type u) (f : α → Set α) : ¬Surjective f := by
  intro hf
  obtain ⟨x,hx⟩ := hf {a | a ∉ f a}
  have he : (x ∈ f x) ↔ x ∉ f x := by
    conv_lhs => rw [hx]
    rfl
  by_cases hm : x ∈ f x
  · exact (he.mp hm) hm
  · exact hm (he.mpr hm)

theorem problem19_c (α : Type u) : ¬Equinumerous α (Set α) :=
  fun ⟨e⟩ => cantor_diagonal α e e.surjective

theorem problem20_a {α β γ : Type*} {f : α → β} {g : β → γ} (h : Injective (g ∘ f)) :
    Injective f := fun _ _ he => h (congrArg g he)

theorem problem20_b :
    ∃ (f : Unit → Bool) (g : Bool → Unit), Injective (g ∘ f) ∧ ¬Injective g :=
  ⟨fun _ => false,fun _ => (),fun _ _ _ => Subsingleton.elim _ _,fun h =>
    Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)⟩

theorem problem20_c :
    ∃ (f : Unit → Bool) (g : Bool → Unit), Surjective (g ∘ f) ∧ ¬Surjective f :=
  ⟨fun _ => false,fun _ => (),fun z => ⟨(),Subsingleton.elim _ z⟩,fun h =>
    by obtain ⟨_,he⟩ := h true; exact Bool.false_ne_true he⟩

theorem problem20_d {α β γ : Type*} {f : α → β} {g : β → γ} (h : Surjective (g ∘ f)) :
    Surjective g := by
  intro z
  obtain ⟨x,hx⟩ := h z
  exact ⟨f x,hx⟩

variable {α : Type u} {β : Type v} (f : α → β) (C D : Set α) (E F : Set β)

theorem problem21_a (h : C ⊆ D) : f '' C ⊆ f '' D := image_mono h
theorem problem21_b : f '' (C ∪ D) = f '' C ∪ f '' D := image_union _ _ _

/-- Parts (c) and (d) use the codomain subsets E and F declared in the exercise. -/
theorem problem21_c : f ⁻¹' (E ∪ F) = f ⁻¹' E ∪ f ⁻¹' F := rfl
theorem problem21_d : f ⁻¹' (E ∩ F) = f ⁻¹' E ∩ f ⁻¹' F := rfl
theorem problem21_e : f '' (C ∩ D) ⊆ f '' C ∩ f '' D := image_inter_subset f C D
theorem problem21_f (hf : Injective f) : f '' (C ∩ D) = f '' C ∩ f '' D := image_inter hf

end ApplicationExercises


section FurtherExamples

/-- A covering disjoint family in the printed definition may contain the empty set.
Deleting that block gives precisely the nonempty blocks used for the quotient. -/
theorem partition_without_empty {α : Type u} (P : Set (Set α))
    (hc : ∀ x : α, ∃ A ∈ P, x ∈ A)
    (hd : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) :
    IsPartition {A | A ∈ P ∧ A.Nonempty} := by
  refine ⟨?_,fun A h => h.2,fun A ha B hb => hd A ha.1 B hb.1⟩
  intro x
  obtain ⟨A, hA, hx⟩ := hc x
  exact ⟨A,⟨hA,x,hx⟩,hx⟩

private noncomputable def quotientOfSurjective {α : Type u} {β : Type v}
    (f : α → β) (hf : Surjective f) : Quotient (Setoid.ker f) ≃ β :=
  (canonicalBijection f).trans (Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun y => ⟨⟨y,hf y⟩,rfl⟩⟩)

noncomputable def integerPairQuotient : Quotient integerPairs ≃ ℤ :=
  quotientOfSurjective (fun p : ℕ × ℕ => (p.1 : ℤ)-p.2) (by
    intro z
    rcases z.eq_nat_or_neg with ⟨n,rfl | rfl⟩
    · exact ⟨(n,0),by simp⟩
    · exact ⟨(0,n),by simp⟩)

noncomputable def rationalPairQuotient : Quotient fractionPairs ≃ ℚ :=
  quotientOfSurjective (fun p : FractionPair => (p.1 : ℚ)/(p.2.val : ℚ)) (by
    intro q
    refine ⟨(q.num,⟨q.den,?x⟩),?_⟩
    · exact_mod_cast q.den_ne_zero
    · simpa using Rat.num_div_den q)

noncomputable def congruenceQuotient (n : ℕ) : Quotient (congruence n) ≃ ZMod n :=
  quotientOfSurjective (fun a : ℤ => (a : ZMod n)) ZMod.intCast_surjective

theorem congruence_rel_printed (n : ℕ) (a b : ℤ) :
    (congruence n).r a b ↔ (n : ℤ) ∣ a-b := by
  rw [congruence_rel, ← dvd_neg, neg_sub]

theorem period_representative {p : ℝ} (hp : 0 < p) (x : ℝ) :
    ∃ y ∈ Ico (0 : ℝ) p, periodRelation p x y := by
  let k : ℤ := ⌊x/p⌋
  have hlo : (k : ℝ)*p ≤ x := (le_div_iff₀ hp).mp (Int.floor_le (x/p))
  have hhi : x < ((k : ℝ)+1)*p := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/p))
  exact ⟨x-(k : ℝ)*p,⟨by linarith,by linarith⟩,k,by ring⟩

theorem period_representative_unique {p x y : ℝ} (hp : 0 < p)
    (hx : x ∈ Ico (0 : ℝ) p) (hy : y ∈ Ico (0 : ℝ) p)
    (h : periodRelation p x y) : x = y := by
  obtain ⟨k,hk⟩ := h
  have hlo : -(1 : ℝ)*p < (k : ℝ)*p := by
    linarith only [hk,hx.1,hy.2]
  have hhi : (k : ℝ)*p < (1:ℝ)*p := by
    linarith only [hk,hx.2,hy.1]
  have hkl : -1 < k := by exact_mod_cast (lt_of_mul_lt_mul_right hlo hp.le)
  have hkh : k < 1 := by exact_mod_cast (lt_of_mul_lt_mul_right hhi hp.le)
  have hz : k = 0 := by omega
  rw [hz, Int.cast_zero, zero_mul] at hk
  exact sub_eq_zero.mp hk

theorem bounded_iff_closed_interval {α : Type u} (r : Rel α) (S : Set α) :
    (upper r S).Nonempty ∧ (lower r S).Nonempty ↔ ∃ a b, S ⊆ closedInterval r a b := by
  constructor
  · rintro ⟨⟨b,hb⟩,⟨a,ha⟩⟩
    exact ⟨a,b,fun x hx => ⟨ha x hx,hb x hx⟩⟩
  · rintro ⟨a,b,h⟩
    exact ⟨⟨b,fun x hx => (h hx).2⟩,⟨a,fun x hx => (h hx).1⟩⟩

/-- The open-interval version on p. 87 fails in a one-point ordered set. -/
theorem bounded_open_interval_counterexample :
    (upper (· ≤ ·) (univ : Set Unit)).Nonempty ∧
      (lower (· ≤ ·) (univ : Set Unit)).Nonempty ∧
      ¬∃ a b : Unit, (univ : Set Unit) ⊆ Ioo a b := by
  refine ⟨⟨(),fun x _ => by cases x; exact le_rfl⟩,
    ⟨(),fun x _ => by cases x; exact le_rfl⟩,?_⟩
  rintro ⟨⟨⟩,⟨⟩,h⟩
  exact lt_irrefl () (h (mem_univ ())).1

def rationalSquareCut : Set ℚ := {q | q^2 < 2}

private theorem square_cut_iff (x : ℝ) : x^2 < 2 ↔ -√2 < x ∧ x < √2 := by
  have h₂ := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs := Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)
  calc
    x^2 < 2 ↔ |x|^2 < (√(2:ℝ))^2 := by rw [sq_abs,h₂]
    _ ↔ -√2 < x ∧ x < √2 := by rw [sq_lt_sq₀ (abs_nonneg x) hs.le,abs_lt]

theorem rational_cut_real_upper (u : ℝ) :
    u ∈ upper (· ≤ ·) ((fun q : ℚ => (q : ℝ)) '' rationalSquareCut) ↔ √2 ≤ u := by
  constructor
  · intro hu
    by_contra! h
    have hs := Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)
    have hm : max u (-√(2:ℝ)) < √2 := max_lt h (by linarith)
    obtain ⟨q,hq,hr⟩ := exists_rat_btwn hm
    have hx : (q : ℝ)^2 < 2 := (square_cut_iff _).mpr ⟨(le_max_right _ _).trans_lt hq,hr⟩
    have hqmem : q ∈ rationalSquareCut := by
      change q^2 < 2
      exact_mod_cast hx
    exact (not_le_of_gt ((le_max_left _ _).trans_lt hq)) (hu _ ⟨q,hqmem,rfl⟩)
  · rintro hu _ ⟨q,hq,rfl⟩
    have hq' : (q : ℝ)^2 < 2 := by exact_mod_cast (show q^2 < 2 from hq)
    exact ((square_cut_iff _).mp hq').2.le.trans hu

theorem rational_cut_real_lower (u : ℝ) :
    u ∈ lower (· ≤ ·) ((fun q : ℚ => (q : ℝ)) '' rationalSquareCut) ↔ u ≤ -√2 := by
  have h : (u ∈ lower (· ≤ ·) ((fun q : ℚ => (q : ℝ)) '' rationalSquareCut)) ↔
      -u ∈ upper (· ≤ ·) ((fun q : ℚ => (q : ℝ)) '' rationalSquareCut) := by
    constructor
    · rintro hl _ ⟨q,hq,rfl⟩
      have hq' : -q ∈ rationalSquareCut := by
        change (-q)^2 < 2
        simpa using (show q^2 < 2 from hq)
      have hd := hl _ ⟨-q,hq',rfl⟩
      push_cast at hd
      linarith
    · rintro hu _ ⟨q,hq,rfl⟩
      have hq' : -q ∈ rationalSquareCut := by
        change (-q)^2 < 2
        simpa using (show q^2 < 2 from hq)
      have hd := hu _ ⟨-q,hq',rfl⟩
      push_cast at hd
      linarith
  rw [h,rational_cut_real_upper]
  constructor <;> intro hineq <;> linarith

theorem rational_cut_no_rational_extrema :
    (¬∃ s : ℚ, IsSup (· ≤ ·) rationalSquareCut s) ∧
      (¬∃ i : ℚ, IsInf (· ≤ ·) rationalSquareCut i) := by
  have hup (s : ℚ) : s ∈ upper (· ≤ ·) rationalSquareCut ↔ √2 ≤ (s : ℝ) := by
    rw [← rational_cut_real_upper]
    constructor
    · rintro h _ ⟨q,hq,rfl⟩
      change (q : ℝ) ≤ (s : ℝ)
      exact Rat.cast_le.mpr (h q hq : q ≤ s)
    · intro h q hq
      exact Rat.cast_le.mp (h _ ⟨q,hq,rfl⟩ : (q : ℝ) ≤ (s : ℝ))
  have hdown (s : ℚ) : s ∈ lower (· ≤ ·) rationalSquareCut ↔ (s : ℝ) ≤ -√2 := by
    rw [← rational_cut_real_lower]
    constructor
    · rintro h _ ⟨q,hq,rfl⟩
      change (s : ℝ) ≤ (q : ℝ)
      exact Rat.cast_le.mpr (h q hq : s ≤ q)
    · intro h q hq
      exact Rat.cast_le.mp (h _ ⟨q,hq,rfl⟩ : (s : ℝ) ≤ (q : ℝ))
  constructor
  · rintro ⟨s,hs,hmin⟩
    have hlt := lt_of_le_of_ne ((hup s).mp hs) (irrational_sqrt_two.ne_rat s)
    obtain ⟨q,hq,hr⟩ := exists_rat_btwn hlt
    have hle : (s : ℝ) ≤ q := by exact_mod_cast (hmin _ ((hup q).mpr hq.le) : s ≤ q)
    exact (not_le_of_gt hr) hle
  · rintro ⟨s,hs,hmax⟩
    have hlt := lt_of_le_of_ne ((hdown s).mp hs) ((irrational_sqrt_two.neg.ne_rat s).symm)
    obtain ⟨q,hq,hr⟩ := exists_rat_btwn hlt
    have hle : (q : ℝ) ≤ s := by exact_mod_cast (hmax _ ((hdown q).mpr hr.le) : q ≤ s)
    exact (not_le_of_gt hq) hle

theorem rational_cut_real_extrema :
    IsSup (· ≤ ·) ((fun q : ℚ => (q : ℝ)) '' rationalSquareCut) (√2) ∧
      IsInf (· ≤ ·) ((fun q : ℚ => (q : ℝ)) '' rationalSquareCut) (-√2) :=
  ⟨⟨(rational_cut_real_upper _).mpr le_rfl,fun x hx => (rational_cut_real_upper x).mp hx⟩,
    ⟨(rational_cut_real_lower _).mpr le_rfl,fun x hx => (rational_cut_real_lower x).mp hx⟩⟩

theorem divisibility_example_327 :
    IsSup divides ({pnat 2,pnat 4,pnat 6} : Set PositiveNat) (pnat 12) ∧
      least divides ({pnat 2,pnat 4,pnat 6} : Set PositiveNat) (pnat 2) := by
  constructor
  · constructor
    · intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> first | exact ⟨6,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨2,rfl⟩
    · intro x hx
      have h₄ : 4 ∣ x.val := hx (pnat 4) (by simp)
      have h₆ : 6 ∣ x.val := hx (pnat 6) (by simp)
      exact Nat.lcm_dvd h₄ h₆
  · refine ⟨by simp,?_⟩
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> first | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩

theorem comparable_cardinality (α : Type u) (β : Type v) :
    Nonempty (α ↪ β) ∨ Nonempty (β ↪ α) := Function.Embedding.total α β

theorem finite_functions_cardinality (α : Type u) (β : Type v)
    [Fintype α] [Fintype β] [DecidableEq α] :
    Fintype.card (α → β) = Fintype.card β ^ Fintype.card α := Fintype.card_fun

theorem no_injection_from_larger_finite (α : Type u) (β : Type v) [Fintype α] [Fintype β]
    (h : Fintype.card β < Fintype.card α) : ¬∃ f : α → β, Injective f :=
  fun ⟨f,hf⟩ => h.not_ge (Fintype.card_le_of_injective f hf)

theorem no_surjection_to_larger_finite (α : Type u) (β : Type v) [Fintype α] [Fintype β]
    (h : Fintype.card α < Fintype.card β) : ¬∃ f : α → β, Surjective f :=
  fun ⟨f,hf⟩ => h.not_ge (Fintype.card_le_of_surjective f hf)

theorem zorn_maximal {α : Type u} [PartialOrder α] [Nonempty α]
    (h : ∀ s : Set α, IsChain (· ≤ ·) s → s.Nonempty → BddAbove s) : ∃ a : α, IsMax a :=
  zorn_le_nonempty h


/-- The rectangle from exercises 3.30 and 3.31, with an open top edge. -/
def exampleRectangle : Set Plane := {p | (1 ≤ p.1 ∧ p.1 ≤ 2) ∧ (1 ≤ p.2 ∧ p.2 < 2)}

theorem example_rectangle_least :
    least LexPlane exampleRectangle (1,1) ∧ least ProdPlane exampleRectangle (1,1) := by
  have hm : (1,1) ∈ exampleRectangle := ⟨⟨le_rfl,by norm_num⟩,le_rfl,by norm_num⟩
  refine ⟨⟨hm,fun p hp => ?_⟩,⟨hm,fun p hp => ⟨hp.1.1,hp.2.1⟩⟩⟩
  exact (lt_or_eq_of_le hp.1.1).elim Or.inl (fun he => Or.inr ⟨he,hp.2.1⟩)

private theorem approaching_top_edge (y : ℝ) (hy : y < 2) :
    ∃ z : ℝ, 1 ≤ z ∧ z < 2 ∧ y < z := by
  let z := (max (1:ℝ) y+2)/2
  have hmax : max (1:ℝ) y < 2 := max_lt (by norm_num) hy
  exact ⟨z,by dsimp [z]; linarith [le_max_left (1:ℝ) y],
    by dsimp [z]; linarith,by dsimp [z]; linarith [le_max_right (1:ℝ) y]⟩

theorem example_rectangle_upper (p : Plane) :
    (p ∈ upper LexPlane exampleRectangle ↔ LexPlane (2,2) p) ∧
      (p ∈ upper ProdPlane exampleRectangle ↔ 2 ≤ p.1 ∧ 2 ≤ p.2) := by
  have hm : (2,1) ∈ exampleRectangle := ⟨⟨by norm_num,le_rfl⟩,le_rfl,by norm_num⟩
  constructor
  · constructor
    · intro hu
      rcases hu (2,1) hm with h | ⟨he,_⟩
      · exact Or.inl h
      · refine Or.inr ⟨he,?_⟩
        by_contra! hy
        obtain ⟨z,hz,hz',hy'⟩ := approaching_top_edge p.2 hy
        rcases hu (2,z) ⟨⟨by norm_num,le_rfl⟩,hz,hz'⟩ with h | ⟨_,h⟩
        · exact h.ne he
        · exact (not_le_of_gt hy') h
    · intro h q hq
      have hq' : LexPlane q (2,2) := (lt_or_eq_of_le hq.1.2).elim Or.inl
        (fun he => Or.inr ⟨he,hq.2.2.le⟩)
      exact lex_total.1.2.2 hq' h
  · constructor
    · intro hu
      refine ⟨(hu (2,1) hm).1,?_⟩
      by_contra! hy
      obtain ⟨z,hz,hz',hy'⟩ := approaching_top_edge p.2 hy
      exact (not_le_of_gt hy') (hu (2,z) ⟨⟨by norm_num,le_rfl⟩,hz,hz'⟩).2
    · rintro ⟨hx,hy⟩ q hq
      exact ⟨hq.1.2.trans hx,hq.2.2.le.trans hy⟩

theorem examples330_331 :
    IsSup LexPlane exampleRectangle (2,2) ∧ IsSup ProdPlane exampleRectangle (2,2) ∧
      IsInf LexPlane exampleRectangle (1,1) ∧ IsInf ProdPlane exampleRectangle (1,1) ∧
      (¬∃ p, greatest LexPlane exampleRectangle p) ∧ (¬∃ p, greatest ProdPlane exampleRectangle p) := by
  have hlex : IsSup LexPlane exampleRectangle (2,2) :=
    ⟨(example_rectangle_upper _).1.mpr (lex_total.1.1 _),fun p hp => (example_rectangle_upper p).1.mp hp⟩
  have hprod : IsSup ProdPlane exampleRectangle (2,2) :=
    ⟨(example_rectangle_upper _).2.mpr ⟨le_rfl,le_rfl⟩,fun p hp => (example_rectangle_upper p).2.mp hp⟩
  have hnot : (2,2) ∉ exampleRectangle := fun h => (lt_irrefl (2 : ℝ)) h.2.2
  refine ⟨hlex,hprod,least_isInf example_rectangle_least.1,least_isInf example_rectangle_least.2,?_,?_⟩
  · rintro ⟨p,hp⟩
    exact hnot ((least_unique lex_total.1.2.1 (greatest_isSup hp) hlex) ▸ hp.1)
  · rintro ⟨p,hp⟩
    exact hnot ((least_unique (le_partial (α := Plane)).2.1 (greatest_isSup hp) hprod) ▸ hp.1)

/-- The bottom and left edges of the rectangle in Example 3.32. -/
def exampleEdges : Set Plane := {p | (1 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2 = 1) ∨
  (p.1 = 1 ∧ 1 ≤ p.2 ∧ p.2 < 2)}

theorem example332 :
    greatest LexPlane exampleEdges (2,1) ∧
      IsSup ProdPlane exampleEdges (2,2) ∧
      least LexPlane exampleEdges (1,1) ∧ least ProdPlane exampleEdges (1,1) := by
  have hm : (2,1) ∈ exampleEdges := Or.inl ⟨by norm_num,le_rfl,rfl⟩
  have hbase : (1,1) ∈ exampleEdges := Or.inl ⟨le_rfl,by norm_num,rfl⟩
  have hs : exampleEdges ⊆ exampleRectangle := by
    intro p hp
    rcases hp with ⟨hl,hu,he⟩ | ⟨he,hl,hu⟩
    · exact ⟨⟨hl,hu⟩,he.symm ▸ (show (1:ℝ) ≤ 1 from le_rfl), he.symm ▸ (by norm_num : (1:ℝ) < 2)⟩
    · exact ⟨⟨he ▸ le_rfl,he.symm ▸ (by norm_num : (1:ℝ) ≤ 2)⟩,hl,hu⟩
  refine ⟨⟨hm,?_⟩,⟨fun p hp => examples330_331.2.1.1 p (hs hp),?_⟩,
    ⟨hbase,fun p hp => example_rectangle_least.1.2 p (hs hp)⟩,
    ⟨hbase,fun p hp => example_rectangle_least.2.2 p (hs hp)⟩⟩
  · intro p hp
    rcases hp with ⟨_,hu,he⟩ | ⟨he,_,_⟩
    · exact (lt_or_eq_of_le hu).elim Or.inl (fun hx => Or.inr ⟨hx,he.le⟩)
    · exact Or.inl (by linarith)
  · intro p hp
    refine ⟨(hp (2,1) hm).1,?_⟩
    by_contra! hy
    obtain ⟨z,hz,hz',hy'⟩ := approaching_top_edge p.2 hy
    exact (not_le_of_gt hy') (hp (1,z) (Or.inr ⟨rfl,hz,hz'⟩)).2

/-- The closed triangle in exercise 3.35. -/
def exampleTriangle : Set Plane := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}

theorem example335 :
    greatest LexPlane exampleTriangle (1,0) ∧
      least LexPlane exampleTriangle (0,0) ∧ least ProdPlane exampleTriangle (0,0) ∧
      IsSup ProdPlane exampleTriangle (1,1) ∧
      ∀ p, maximal ProdPlane exampleTriangle p ↔ p ∈ exampleTriangle ∧ p.1+p.2 = 1 := by
  have h₁ : (1,0) ∈ exampleTriangle := ⟨by norm_num,le_rfl,by norm_num⟩
  have h₂ : (0,1) ∈ exampleTriangle := ⟨le_rfl,by norm_num,by norm_num⟩
  have h₀ : (0,0) ∈ exampleTriangle := ⟨le_rfl,le_rfl,by norm_num⟩
  refine ⟨⟨h₁,?_⟩,⟨h₀,?_⟩,⟨h₀,fun p hp => ⟨hp.1,hp.2.1⟩⟩,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨_,hy,hu⟩ := hp
    rcases lt_or_eq_of_le (show p.1 ≤ 1 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h,by linarith⟩
  · intro p hp
    exact (lt_or_eq_of_le hp.1).elim Or.inl (fun h => Or.inr ⟨h,hp.2.1⟩)
  · intro p hp
    obtain ⟨hx,hy,hu⟩ := hp
    exact ⟨by linarith,by linarith⟩
  · intro p hp
    exact ⟨(hp _ h₁).1,(hp _ h₂).2⟩
  · intro p
    constructor
    · rintro ⟨hp,hm⟩
      refine ⟨hp,?_⟩
      obtain ⟨hx,hy,hu⟩ := hp
      let q : Plane := (1-p.2,p.2)
      have hq : q ∈ exampleTriangle := ⟨by dsimp [q]; linarith,hy,by dsimp [q]; linarith⟩
      have hle : ProdPlane p q := ⟨by dsimp [q]; linarith,le_rfl⟩
      have h := congrArg Prod.fst (hm q hq hle)
      dsimp [q] at h
      linarith
    · rintro ⟨hp,he⟩
      refine ⟨hp,?_⟩
      rintro q ⟨_,_,hq⟩ ⟨hx,hy⟩
      exact Prod.ext (by linarith) (by linarith)

end FurtherExamples

end MathematicalLanguage.Chapter03
