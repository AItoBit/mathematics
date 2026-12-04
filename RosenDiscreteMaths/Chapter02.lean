import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Chapter 2: Basic Structures

Sets and set operations, functions, sequences and sums, cardinality,
and matrices. This module formalizes core results and selected examples
from Sections 2.1–2.6.
-/

section

namespace Rosen.DiscreteMaths.Chapter02

open Set
open scoped Finset

section Sets

variable {α β ι : Type*}

/-- Section 2.1, Theorem 1: the empty set and the set itself are subsets. -/
theorem rosen_empty_and_self_subset (S : Set α) : ∅ ⊆ S ∧ S ⊆ S :=
  ⟨Set.empty_subset S, fun _ h => h⟩

/-- Equality of sets is established by proving both inclusions. -/
theorem rosen_set_eq_iff_subsets (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A :=
  ⟨fun h => h ▸ ⟨le_rfl, le_rfl⟩, fun h => Set.Subset.antisymm h.1 h.2⟩

/-- A proper subset has an explicit counterexample to the reverse inclusion. -/
theorem rosen_proper_subset (A B : Set α) :
    A ⊂ B ↔ A ⊆ B ∧ ∃ x, x ∈ B ∧ x ∉ A := by
  classical
  rw [ssubset_iff_subset_not_subset]
  simp only [Set.subset_def, not_forall, exists_prop]

/-- Membership in a power set is inclusion in its underlying set. -/
theorem rosen_mem_powerset (A S : Set α) : A ∈ 𝒫 S ↔ A ⊆ S := Iff.rfl

theorem rosen_powerset_empty : 𝒫 (∅ : Set α) = {∅} := by
  ext A
  simp

theorem rosen_powerset_card [DecidableEq α] (s : Finset α) :
    s.powerset.card = 2 ^ s.card :=
  Finset.card_powerset s

theorem rosen_cartesian_membership (A : Set α) (B : Set β) (x : α × β) :
    x ∈ A ×ˢ B ↔ x.1 ∈ A ∧ x.2 ∈ B := Iff.rfl

theorem rosen_cartesian_card (A : Finset α) (B : Finset β) :
    (A ×ˢ B).card = A.card * B.card :=
  Finset.card_product A B

/-- A finite ordered tuple is equal to another tuple exactly by componentwise equality. -/
theorem rosen_tuple_eq_iff (a b : Fin n → α) : a = b ↔ ∀ i, a i = b i :=
  ⟨fun h _ => congrFun h _, funext⟩

/-- Example 2: roster and set-builder descriptions of the odd positives below ten. -/
theorem rosen_odd_positive_below_ten :
    {n : ℕ | 0 < n ∧ n < 10 ∧ Odd n} = {1, 3, 5, 7, 9} := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Nat.odd_iff]
  omega

/-- Section 2.2, Table 1: identity, domination, idempotence and complementation. -/
theorem rosen_set_basic_identities (A : Set α) :
    A ∩ univ = A ∧ A ∪ ∅ = A ∧ A ∪ univ = univ ∧ A ∩ ∅ = ∅ ∧
    A ∪ A = A ∧ A ∩ A = A ∧ Aᶜᶜ = A := by simp

/-- Section 2.2, Table 1: commutativity and associativity. -/
theorem rosen_set_comm_assoc (A B C : Set α) :
    A ∪ B = B ∪ A ∧ A ∩ B = B ∩ A ∧
    A ∪ (B ∪ C) = (A ∪ B) ∪ C ∧ A ∩ (B ∩ C) = (A ∩ B) ∩ C :=
  ⟨union_comm A B, inter_comm A B, (union_assoc A B C).symm, (inter_assoc A B C).symm⟩

/-- Section 2.2, Table 1: the two distributive laws. -/
theorem rosen_set_distributivity (A B C : Set α) :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) ∧
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  constructor <;> ext x <;> simp only [mem_union, mem_inter_iff] <;> tauto

/-- Section 2.2, Table 1: De Morgan, absorption, and complement laws. -/
theorem rosen_set_de_morgan (A B : Set α) :
    (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ ∧ (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  classical
  constructor <;> ext x <;> simp only [mem_compl_iff, mem_inter_iff, mem_union] <;> tauto

theorem rosen_set_absorption (A B : Set α) :
    A ∪ (A ∩ B) = A ∧ A ∩ (A ∪ B) = A := by
  constructor <;> ext x <;> simp only [mem_union, mem_inter_iff] <;> tauto

theorem rosen_set_complement (A : Set α) :
    A ∪ Aᶜ = univ ∧ A ∩ Aᶜ = ∅ := by simp

theorem rosen_set_difference (A B : Set α) : A \ B = A ∩ Bᶜ := rfl

/-- Union, intersection and difference for the numerical examples in Section 2.2. -/
theorem rosen_set_operations_examples :
    ({1, 3, 5} : Finset ℕ) ∪ {1, 2, 3} = {1, 2, 3, 5} ∧
    ({1, 3, 5} : Finset ℕ) ∩ {1, 2, 3} = {1, 3} ∧
    ({1, 3, 5} : Finset ℕ) \ {1, 2, 3} = {5} :=
  by decide

/-- Inclusion–exclusion for two finite sets. -/
theorem rosen_set_card_union [DecidableEq α] (A B : Finset α) :
    (A ∪ B).card = A.card + B.card - (A ∩ B).card := by
  have h := Finset.card_union_add_card_inter A B
  omega

/-- Generalized unions and intersections express existential and universal membership. -/
theorem rosen_indexed_membership (A : ι → Set α) (x : α) :
    (x ∈ ⋃ i, A i ↔ ∃ i, x ∈ A i) ∧ (x ∈ ⋂ i, A i ↔ ∀ i, x ∈ A i) :=
  ⟨mem_iUnion, mem_iInter⟩

/-- The infinite family of initial segments in Example 17. Index zero represents A₁. -/
theorem rosen_initial_segment_union :
    (⋃ i : ℕ, {x : ℕ | 1 ≤ x ∧ x ≤ i + 1}) = {x | 1 ≤ x} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hi.1
  · intro hx
    exact mem_iUnion.mpr ⟨x, hx, Nat.le_succ x⟩

theorem rosen_initial_segment_inter :
    (⋂ i : ℕ, {x : ℕ | 1 ≤ x ∧ x ≤ i + 1}) = {1} := by
  ext x
  constructor
  · intro hx
    have h : 1 ≤ x ∧ x ≤ 0 + 1 := mem_iInter.mp hx 0
    exact Set.mem_singleton_iff.mpr (by omega)
  · intro hx
    have h : x = 1 := Set.mem_singleton_iff.mp hx
    subst x
    exact mem_iInter.mpr fun i => ⟨le_rfl, by omega⟩

/-- The union and intersection of the first `n` positive-integer tails (Example 16). -/
theorem rosen_positive_tails (n : ℕ) (hn : 1 ≤ n) :
    (⋃ i ∈ Set.Icc (1 : ℕ) n, {x : ℕ | i ≤ x}) = {x | 1 ≤ x} ∧
    (⋂ i ∈ Set.Icc (1 : ℕ) n, {x : ℕ | i ≤ x}) = {x | n ≤ x} := by
  constructor <;> ext x
  · simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hi, hix⟩
      exact hi.1.trans hix
    · intro hx
      exact ⟨1, ⟨le_rfl, hn⟩, hx⟩
  · simp only [Set.mem_iInter, Set.mem_Icc, Set.mem_setOf_eq]
    constructor
    · intro h
      exact h n ⟨hn, le_rfl⟩
    · intro hx i hi
      exact hi.2.trans hx

/-- A bit in a finite universe records membership at the corresponding position. -/
def rosenMembershipBit [DecidableEq α] (S : Finset α) (x : α) : Bool :=
  decide (x ∈ S)

theorem rosen_union_bit [DecidableEq α] (A B : Finset α) (x : α) :
    rosenMembershipBit (A ∪ B) x = (rosenMembershipBit A x || rosenMembershipBit B x) := by
  simp [rosenMembershipBit, Finset.mem_union]

theorem rosen_inter_bit [DecidableEq α] (A B : Finset α) (x : α) :
    rosenMembershipBit (A ∩ B) x = (rosenMembershipBit A x && rosenMembershipBit B x) := by
  simp [rosenMembershipBit, Finset.mem_inter]

theorem rosen_complement_bit [DecidableEq α] (U A : Finset α) {x : α} (hx : x ∈ U) :
    rosenMembershipBit (U \ A) x = !rosenMembershipBit A x := by
  simp [rosenMembershipBit, Finset.mem_sdiff, hx]

/-- The increasing list of integers from 1 to 10 fixes the bit order in Example 18. -/
theorem rosen_ten_member_bit_strings :
    (List.range 10).map (fun i => rosenMembershipBit ({1, 3, 5, 7, 9} : Finset ℕ) (i + 1)) =
      [true, false, true, false, true, false, true, false, true, false] ∧
    (List.range 10).map (fun i => rosenMembershipBit ({2, 4, 6, 8, 10} : Finset ℕ) (i + 1)) =
      [false, true, false, true, false, true, false, true, false, true] ∧
    (List.range 10).map (fun i => rosenMembershipBit ({1, 2, 3, 4, 5} : Finset ℕ) (i + 1)) =
      [true, true, true, true, true, false, false, false, false, false] :=
  by decide

/-- The four multiset operations act on the multiplicities of each element. -/
theorem rosen_multiset_operations [DecidableEq α] (P Q : Multiset α) (x : α) :
    (P ∪ Q).count x = max (P.count x) (Q.count x) ∧
    (P ∩ Q).count x = min (P.count x) (Q.count x) ∧
    (P - Q).count x = P.count x - Q.count x ∧
    (P + Q).count x = P.count x + Q.count x :=
  ⟨Multiset.count_union x P Q, Multiset.count_inter x P Q,
    Multiset.count_sub x P Q, Multiset.count_add x P Q⟩

end Sets

end Rosen.DiscreteMaths.Chapter02

end

section

namespace Rosen.DiscreteMaths.Chapter02

section Functions

variable {A B C : Type*}

/-- Section 2.3: the graph consists of an input paired with its assigned output. -/
def functionGraph (f : A → B) : Set (A × B) := {p | f p.1 = p.2}

theorem graph_iff (f : A → B) (a : A) (b : B) :
    (a, b) ∈ functionGraph f ↔ f a = b := Iff.rfl

theorem graph_unique_output (f : A → B) (a : A) :
    ∃! b, (a, b) ∈ functionGraph f := by
  refine ⟨f a, rfl, ?_⟩
  intro b h
  exact h.symm

theorem image_membership (f : A → B) (S : Set A) (b : B) :
    b ∈ f '' S ↔ ∃ a ∈ S, f a = b := Iff.rfl

theorem image_of_composition (f : B → C) (g : A → B) (S : Set A) :
    (f ∘ g) '' S = f '' (g '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem range_of_composition (f : B → C) (g : A → B) :
    Set.range (f ∘ g) = f '' Set.range g := by
  simpa only [Set.image_univ] using image_of_composition f g Set.univ

theorem invertible_iff_bijective (f : A → B) :
    (∃ g : B → A, (g ∘ f = id) ∧ (f ∘ g = id)) ↔ Function.Bijective f := by
  rw [Function.bijective_iff_has_inverse]
  constructor
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨g, fun a => congrFun h₁ a, fun b => congrFun h₂ b⟩
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨g, funext h₁, funext h₂⟩

theorem integer_square_not_injective : ¬ Function.Injective (fun x : ℤ => x ^ 2) := by
  intro h
  have he : (-2 : ℤ) = 2 := h (by norm_num)
  norm_num at he

theorem integer_square_not_surjective : ¬ Function.Surjective (fun x : ℤ => x ^ 2) := by
  intro h
  obtain ⟨x, hx⟩ := h (-1)
  have hn := sq_nonneg x
  change x ^ 2 = -1 at hx
  omega

theorem real_successor_injective : Function.Injective (fun x : ℝ => x + 1) :=
  fun _ _ h => add_right_cancel h

/-- Section 2.3, Example 20: integer successor has predecessor as its inverse. -/
def integerSuccessorEquiv : ℤ ≃ ℤ where
  toFun x := x + 1
  invFun y := y - 1
  left_inv x := by simp
  right_inv y := by simp

theorem square_strictly_increasing_positive :
    StrictMonoOn (fun x : ℝ => x ^ 2) (Set.Ioi 0) := by
  intro a ha b hb hab
  exact (sq_lt_sq₀ (le_of_lt ha) (le_of_lt hb)).2 hab

/-- Section 2.3, Example 22: squaring and square root are mutually inverse on nonnegative reals. -/
noncomputable def nonnegativeSquareEquiv : Set.Ici (0 : ℝ) ≃ Set.Ici (0 : ℝ) where
  toFun x := ⟨(x : ℝ) ^ 2, by exact sq_nonneg (x : ℝ)⟩
  invFun y := ⟨Real.sqrt y, by exact Real.sqrt_nonneg (y : ℝ)⟩
  left_inv x := Subtype.ext (Real.sqrt_sq x.property)
  right_inv y := Subtype.ext (Real.sq_sqrt y.property)

theorem affine_composition_formulas (x : ℤ) :
    ((fun y : ℤ => 2 * y + 3) ∘ (fun y : ℤ => 3 * y + 2)) x = 6 * x + 7 ∧
    ((fun y : ℤ => 3 * y + 2) ∘ (fun y : ℤ => 2 * y + 3)) x = 6 * x + 11 := by
  constructor <;> dsimp [Function.comp_def] <;> ring

theorem affine_compositions_differ :
    (fun y : ℤ => 2 * y + 3) ∘ (fun y : ℤ => 3 * y + 2) ≠
    (fun y : ℤ => 3 * y + 2) ∘ (fun y : ℤ => 2 * y + 3) := by
  intro h
  have h₀ := congrFun h 0
  norm_num [Function.comp_def] at h₀

theorem floor_double (x : ℝ) : ⌊2 * x⌋ = ⌊x⌋ + ⌊x + 1 / 2⌋ := by
  have h₀ := Int.floor_le x
  have h₁ := Int.lt_floor_add_one x
  by_cases h : x < (⌊x⌋ : ℝ) + 1 / 2
  · have h₂ : ⌊x + 1 / 2⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [h₂]
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by linarith, by linarith⟩
  · have h₂ : ⌊x + 1 / 2⌋ = ⌊x⌋ + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      exact ⟨by linarith [le_of_not_gt h], by linarith⟩
    rw [h₂]
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by linarith [le_of_not_gt h], by linarith⟩

theorem ceiling_not_always_additive :
    ∃ x y : ℝ, ⌈x + y⌉ ≠ ⌈x⌉ + ⌈y⌉ := by
  have ha : ⌈(1 / 2 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr (by norm_num)
  have hb : ⌈(1 / 2 : ℝ) + 1 / 2⌉ = 1 := Int.ceil_eq_iff.mpr (by norm_num)
  exact ⟨1 / 2, 1 / 2, by rw [ha, hb]; decide⟩

/-- A partial function is represented by restricting the total function to its domain of definition. -/
noncomputable def nonnegativeIntegerSquareRoot (n : {n : ℤ // 0 ≤ n}) : ℝ :=
  Real.sqrt n.val

theorem nonnegativeIntegerSquareRoot_square (n : {n : ℤ // 0 ≤ n}) :
    nonnegativeIntegerSquareRoot n ^ 2 = (n.val : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast n.property)

end Functions

section Cardinality

variable {A B : Type*}

/-- Section 2.5, Theorem 1: the union of two countable sets is countable. -/
theorem countable_union_of_two {S T : Set A}
    (hS : S.Countable) (hT : T.Countable) : (S ∪ T).Countable :=
  hS.union hT

theorem integers_countable : Countable ℤ := inferInstance

theorem positive_rationals_countable : (Set.Ioi (0 : ℚ)).Countable :=
  Set.countable_univ.mono (Set.subset_univ _)

theorem reals_uncountable : Uncountable ℝ := inferInstance

/-- Section 2.5, Theorem 2, expressed with equivalences. -/
theorem schroederBernstein_equiv {f : A → B} {g : B → A}
    (hf : Function.Injective f) (hg : Function.Injective g) : Nonempty (A ≃ B) := by
  obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg
  exact ⟨Equiv.ofBijective h hh⟩

/-- Section 2.5, Example 6: inclusion and halving give injections in opposite directions. -/
theorem interval_open_equiv_half_open :
    Nonempty (Set.Ioo (0 : ℝ) 1 ≃ Set.Ioc (0 : ℝ) 1) := by
  let f (x : Set.Ioo (0 : ℝ) 1) : Set.Ioc (0 : ℝ) 1 :=
    ⟨x.val, x.property.1, x.property.2.le⟩
  let g (x : Set.Ioc (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
    ⟨x.val / 2, by
      have hx₀ := x.property.1
      have hx₁ := x.property.2
      exact ⟨by linarith, by linarith⟩⟩
  apply schroederBernstein_equiv (f := f) (g := g)
  · intro a b h
    have hval : a.val = b.val := congrArg (fun x : Set.Ioc (0 : ℝ) 1 => x.val) h
    exact Subtype.ext hval
  · intro a b h
    have hval : a.val / 2 = b.val / 2 := congrArg Subtype.val h
    exact Subtype.ext (by linarith)

theorem continuum_cardinality :
    Cardinal.mk (Set ℕ) = Cardinal.mk ℝ :=
  Cardinal.mk_set_nat.trans Cardinal.mk_real.symm

theorem natural_cardinality_lt_continuum :
    Cardinal.mk ℕ < Cardinal.mk ℝ := by
  rw [← continuum_cardinality, Cardinal.mk_set]
  exact Cardinal.cantor _

/-- Cantor's diagonal argument, in the form used in the discussion of the continuum. -/
theorem no_surjection_to_power_set (f : A → Set A) : ¬ Function.Surjective f := by
  intro h
  obtain ⟨a, ha⟩ := h {a | a ∉ f a}
  have hm : a ∈ f a ↔ a ∉ f a := by
    conv_lhs => rw [ha]
    exact Iff.rfl
  exact (fun hn => hn (hm.mpr hn)) (fun hm' => hm.mp hm' hm')

end Cardinality

end Rosen.DiscreteMaths.Chapter02

end

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter02

section Sequences

/-- The zeroth term of a geometric progression is its initial value. -/
def geometricTerm (a r : ℝ) (n : ℕ) : ℝ := a * r ^ n

theorem geometricTerm_succ (a r : ℝ) (n : ℕ) :
    geometricTerm a r (n + 1) = geometricTerm a r n * r := by
  simp [geometricTerm, pow_succ, mul_assoc]

def arithmeticTerm (a d : ℝ) (n : ℕ) : ℝ := a + (n : ℝ) * d

theorem arithmeticTerm_succ (a d : ℝ) (n : ℕ) :
    arithmeticTerm a d (n + 1) = arithmeticTerm a d n + d := by
  push_cast [arithmeticTerm]
  ring

/-- Section 2.4, Examples 5 and 10, indexed from the initial term. -/
theorem stepThree_recurrence (a : ℕ → ℤ) (h₀ : a 0 = 2)
    (h : ∀ n, a (n + 1) = a n + 3) (n : ℕ) :
    a n = 2 + 3 * (n : ℤ) := by
  induction n with
  | zero => simpa using h₀
  | succ n ih => rw [h, ih, Nat.cast_succ]; ring

theorem subtract_recurrence_terms (a : ℕ → ℤ) (h₀ : a 0 = 3) (h₁ : a 1 = 5)
    (h : ∀ n, a (n + 2) = a (n + 1) - a n) :
    a 2 = 2 ∧ a 3 = -3 := by
  have h₂ : a 2 = 2 := by rw [show a 2 = a 1 - a 0 from h 0, h₁, h₀]; decide
  exact ⟨h₂, by rw [show a 3 = a 2 - a 1 from h 1, h₂, h₁]; decide⟩

theorem fibonacci_initial_terms :
    Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧
      Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 := by decide

/-- The linear and constant sequences solve the recurrence of Example 9. -/
theorem linear_recurrence_examples (n : ℕ) :
    (3 : ℤ) * ((n : ℤ) + 2) = 2 * (3 * ((n : ℤ) + 1)) - 3 * n ∧
    (5 : ℤ) = 2 * 5 - 5 := by
  constructor <;> ring

theorem powers_of_two_not_linear_recurrence :
    ¬ ∀ n : ℕ, (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) - 2 ^ n := by
  intro h
  have h₀ := h 0
  norm_num at h₀

/-- Example 11: annual compounding makes the balance a geometric progression. -/
theorem compound_interest_balance (balance : ℕ → ℚ) (h₀ : balance 0 = 10000)
    (h : ∀ n, balance (n + 1) = (111 / 100) * balance n) (n : ℕ) :
    balance n = (111 / 100 : ℚ) ^ n * 10000 := by
  induction n with
  | zero => simpa using h₀
  | succ n ih => rw [h, ih, pow_succ]; ring

/-- Example 21: both finite ranges are shifted to start at one. -/
theorem double_sum_example :
    (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 3, (i + 1) * (j + 1)) = 60 := by
  norm_num [Finset.sum_range_succ]

/-- The finite geometric sum, with indices from zero through `n`.
The formula for ratios other than one also holds at ratio zero. -/
theorem finite_geometric_sum (a r : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), a * r ^ j) =
      if r = 1 then (n + 1 : ℝ) * a else (a * r ^ (n + 1) - a) / (r - 1) := by
  split_ifs with hr
  · simp [hr, Nat.cast_succ]
  · rw [← Finset.mul_sum, geom_sum_eq hr, ← mul_div_assoc, mul_sub, mul_one]

/-- In the three power sums, the extra summand at zero is zero. -/
theorem sum_first_n (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ)) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem sum_first_n_squares (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2) =
      (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem sum_first_n_cubes (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 3) =
      (n : ℝ) ^ 2 * (n + 1) ^ 2 / 4 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem infinite_geometric_sum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => x ^ n) (1 / (1 - x)) := by
  simpa only [one_div] using hasSum_geometric_of_abs_lt_one hx

/-- The second infinite sum in Table 2, shifted to start at index zero.
The Cauchy product counts the `n + 1` pairs of indices adding to `n`. -/
theorem infinite_weighted_geometric_sum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) (1 / (1 - x) ^ 2) := by
  have hnorm : Summable (fun n : ℕ => ‖x ^ n‖) := by
    simpa only [norm_pow, Real.norm_eq_abs] using
      summable_geometric_of_lt_one (abs_nonneg x) hx
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (f := fun n => x ^ n) (g := fun n => x ^ n) hnorm hnorm
  have hterm (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), x ^ k * x ^ (n - k)) = ((n : ℝ) + 1) * x ^ n := by
    calc
      _ = ∑ _k ∈ Finset.range (n + 1), x ^ n := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      _ = _ := by simp [Nat.cast_succ]
  rw [(infinite_geometric_sum hx).tsum_eq,
    ← pow_two, div_pow, one_pow] at hprod
  simpa only [hterm] using hprod

end Sequences

end Rosen.DiscreteMaths.Chapter02

end

section

namespace Rosen.DiscreteMaths.Chapter02

section Matrices

open scoped Matrix

/-- The matrix type encodes the row and column sizes, including rectangular matrices. -/
abbrev RectMatrix (m n : ℕ) (R : Type*) := Matrix (Fin m) (Fin n) R

theorem matrixAdd_entry {R : Type*} [Add R] {m n : ℕ}
    (A B : RectMatrix m n R) (i : Fin m) (j : Fin n) :
    (A + B) i j = A i j + B i j := rfl

theorem matrixMul_entry {R : Type*} [AddCommMonoid R] [Mul R] {m k n : ℕ}
    (A : RectMatrix m k R) (B : RectMatrix k n R) (i : Fin m) (j : Fin n) :
    (A * B) i j = ∑ t : Fin k, A i t * B t j := Matrix.mul_apply

theorem matrixMul_assoc {R : Type*} [Semiring R] {l m n o : ℕ}
    (A : RectMatrix l m R) (B : RectMatrix m n R) (C : RectMatrix n o R) :
    A * B * C = A * (B * C) := Matrix.mul_assoc A B C

theorem matrixMul_distributes {R : Type*} [Semiring R] {m k n : ℕ}
    (A B : RectMatrix m k R) (C D : RectMatrix k n R) :
    (A + B) * C = A * C + B * C ∧ A * (C + D) = A * C + A * D :=
  ⟨Matrix.add_mul A B C, Matrix.mul_add A C D⟩

theorem matrixIdentity_entry {R : Type*} [Zero R] [One R] {n : ℕ} (i j : Fin n) :
    (1 : RectMatrix n n R) i j = if i = j then 1 else 0 := by simp [Matrix.one_apply]

theorem matrix_identity_mul {R : Type*} [Semiring R] {m n : ℕ}
    (A : RectMatrix m n R) : (1 : RectMatrix m m R) * A = A ∧
      A * (1 : RectMatrix n n R) = A :=
  ⟨Matrix.one_mul A, Matrix.mul_one A⟩

theorem matrix_power_equations {R : Type*} [Semiring R] {n : ℕ}
    (A : RectMatrix n n R) (p : ℕ) : A ^ 0 = 1 ∧ A ^ (p + 1) = A ^ p * A :=
  ⟨pow_zero _, pow_succ _ _⟩

theorem matrix_transpose_entry {R : Type*} {m n : ℕ}
    (A : RectMatrix m n R) (i : Fin n) (j : Fin m) : Aᵀ i j = A j i := rfl

theorem matrix_symmetric_iff_entries {R : Type*} {n : ℕ} (A : RectMatrix n n R) :
    A = Aᵀ ↔ ∀ i j, A i j = A j i := by
  constructor
  · intro h i j
    exact congrFun (congrFun h i) j
  · intro h
    exact Matrix.ext h

/-- Exercise 17, transpose reverses the order of multiplication. -/
theorem matrix_transpose_mul {R : Type*} [CommSemiring R] {m k n : ℕ}
    (A : RectMatrix m k R) (B : RectMatrix k n R) : (A * B)ᵀ = Bᵀ * Aᵀ :=
  Matrix.transpose_mul A B

/-- Exercise 24(a), the matrix-vector equation encodes all row equations. -/
theorem matrix_linear_system {R : Type*} [Semiring R] {m n : ℕ}
    (A : RectMatrix m n R) (x : Fin n → R) (b : Fin m → R) :
    A.mulVec x = b ↔ ∀ i, (∑ j : Fin n, A i j * x j) = b i := by
  exact funext_iff

/-- Example 2. -/
theorem matrixAddition_example :
    (!![1, 0, -1; 2, 2, -3; 3, 4, 0] : RectMatrix 3 3 ℤ) +
      !![3, 4, -1; 1, -3, 0; -1, 1, 2] = !![4, 4, -2; 3, -1, -3; 2, 5, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Example 3, multiplying a 4-by-3 matrix by a 3-by-2 matrix. -/
theorem rectangularMatrixProduct_example :
    (!![1, 0, 4; 2, 1, 1; 3, 1, 0; 0, 2, 2] : RectMatrix 4 3 ℤ) *
      (!![2, 4; 1, 1; 3, 0] : RectMatrix 3 2 ℤ) =
      !![14, 4; 8, 9; 7, 13; 8, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Example 4 witnesses failure of commutativity even when both products are defined. -/
theorem matrixMultiplication_noncommutative :
    let A : RectMatrix 2 2 ℤ := !![1, 1; 2, 1]
    let B : RectMatrix 2 2 ℤ := !![2, 1; 1, 1]
    A * B ≠ B * A := by
  dsimp only
  intro h
  have he := congrArg (fun M : RectMatrix 2 2 ℤ => M 0 0) h
  exact (by decide : ¬ (3 : ℤ) = 4) he

/-- Example 5. -/
theorem matrixTranspose_example :
    (!![1, 2, 3; 4, 5, 6] : RectMatrix 2 3 ℤ)ᵀ = !![1, 4; 2, 5; 3, 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Example 6. -/
theorem symmetricMatrix_example :
    let A : RectMatrix 3 3 ℤ := !![1, 1, 0; 1, 0, 1; 0, 1, 0]
    A = Aᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- A zero–one matrix represents its entries by `Bool`. -/
abbrev ZeroOneMatrix (m n : ℕ) := RectMatrix m n Bool

def boolMatrixJoin {m n : ℕ} (A B : ZeroOneMatrix m n) : ZeroOneMatrix m n :=
  fun i j => A i j || B i j

def boolMatrixMeet {m n : ℕ} (A B : ZeroOneMatrix m n) : ZeroOneMatrix m n :=
  fun i j => A i j && B i j

/-- Exercises 30–33, entrywise lattice laws for zero–one matrices. -/
theorem boolMatrixJoinMeet_laws {m n : ℕ} (A B C : ZeroOneMatrix m n) :
    boolMatrixJoin A A = A ∧ boolMatrixMeet A A = A ∧
    boolMatrixJoin A B = boolMatrixJoin B A ∧ boolMatrixMeet A B = boolMatrixMeet B A ∧
    boolMatrixJoin (boolMatrixJoin A B) C = boolMatrixJoin A (boolMatrixJoin B C) ∧
    boolMatrixMeet (boolMatrixMeet A B) C = boolMatrixMeet A (boolMatrixMeet B C) ∧
    boolMatrixJoin A (boolMatrixMeet B C) =
      boolMatrixMeet (boolMatrixJoin A B) (boolMatrixJoin A C) ∧
    boolMatrixMeet A (boolMatrixJoin B C) =
      boolMatrixJoin (boolMatrixMeet A B) (boolMatrixMeet A C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp only [boolMatrixJoin, boolMatrixMeet] <;>
    cases A i j <;> cases B i j <;> cases C i j <;> decide

/-- Entry (i,j) is the disjunction of the conjunctions along row i and column j. -/
def boolMatrixProduct {m k n : ℕ} (A : ZeroOneMatrix m k) (B : ZeroOneMatrix k n) :
    ZeroOneMatrix m n :=
  fun i j => decide (∃ t : Fin k, A i t = true ∧ B t j = true)

theorem boolMatrixProduct_entry_iff {m k n : ℕ} (A : ZeroOneMatrix m k) (B : ZeroOneMatrix k n)
    (i : Fin m) (j : Fin n) :
    boolMatrixProduct A B i j = true ↔ ∃ t : Fin k, A i t = true ∧ B t j = true :=
  decide_eq_true_iff

theorem boolMatrixProduct_assoc {m k l n : ℕ}
    (A : ZeroOneMatrix m k) (B : ZeroOneMatrix k l) (C : ZeroOneMatrix l n) :
    boolMatrixProduct (boolMatrixProduct A B) C = boolMatrixProduct A (boolMatrixProduct B C) := by
  ext i j
  rw [Bool.eq_iff_iff]
  simp only [boolMatrixProduct_entry_iff]
  constructor
  · rintro ⟨y, ⟨x, ha, hb⟩, hc⟩
    exact ⟨x, ha, y, hb, hc⟩
  · rintro ⟨x, ha, y, hb, hc⟩
    exact ⟨y, ⟨x, ha, hb⟩, hc⟩

def boolMatrixIdentity (n : ℕ) : ZeroOneMatrix n n := fun i j => decide (i = j)

theorem boolMatrixProduct_identity {m n : ℕ} (A : ZeroOneMatrix m n) :
    boolMatrixProduct (boolMatrixIdentity m) A = A ∧
      boolMatrixProduct A (boolMatrixIdentity n) = A := by
  constructor <;> ext i j <;> rw [Bool.eq_iff_iff, boolMatrixProduct_entry_iff]
  · simp [boolMatrixIdentity]
  · simp only [boolMatrixIdentity, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro h
      exact ⟨j, h, rfl⟩

def boolMatrixPower {n : ℕ} (A : ZeroOneMatrix n n) : ℕ → ZeroOneMatrix n n
  | 0 => boolMatrixIdentity n
  | k + 1 => boolMatrixProduct (boolMatrixPower A k) A

theorem boolMatrixPower_add {n : ℕ} (A : ZeroOneMatrix n n) (a b : ℕ) :
    boolMatrixPower A (a + b) = boolMatrixProduct (boolMatrixPower A a) (boolMatrixPower A b) := by
  induction b with
  | zero => exact (boolMatrixProduct_identity _).2.symm
  | succ b ih => rw [Nat.add_succ, boolMatrixPower, boolMatrixPower, ih, boolMatrixProduct_assoc]

/-- Example 7. -/
theorem boolMatrixJoinMeet_example :
    let A : ZeroOneMatrix 2 3 := !![true, false, true; false, true, false]
    let B : ZeroOneMatrix 2 3 := !![false, true, false; true, true, false]
    boolMatrixJoin A B = !![true, true, true; true, true, false] ∧
      boolMatrixMeet A B = !![false, false, false; false, true, false] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- Example 8. -/
theorem boolMatrixProduct_example :
    boolMatrixProduct (!![true, false; false, true; true, false] : ZeroOneMatrix 3 2)
      (!![true, true, false; false, true, true] : ZeroOneMatrix 2 3) =
      !![true, true, false; false, true, true; true, true, false] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The matrix in Example 9. -/
def examplePowerMatrix : ZeroOneMatrix 3 3 :=
  !![false, false, true; true, false, false; true, true, false]

theorem examplePowerMatrix_first_powers :
    boolMatrixPower examplePowerMatrix 1 = examplePowerMatrix ∧
    boolMatrixPower examplePowerMatrix 2 =
      !![true, true, false; false, false, true; true, false, true] ∧
    boolMatrixPower examplePowerMatrix 3 =
      !![true, false, true; true, true, false; true, true, true] ∧
    boolMatrixPower examplePowerMatrix 4 =
      !![true, true, true; true, false, true; true, true, true] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- Every power from the fifth onward is the all-ones matrix. -/
theorem examplePowerMatrix_power_stable (n : ℕ) (hn : 5 ≤ n) :
    boolMatrixPower examplePowerMatrix n = fun _ _ => true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ k ih =>
    rw [Nat.add_succ, boolMatrixPower, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> decide

end Matrices

end Rosen.DiscreteMaths.Chapter02

end
