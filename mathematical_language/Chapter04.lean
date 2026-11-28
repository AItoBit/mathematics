import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.SetTheory.Cardinal.Divisibility
import Mathlib.Tactic

/-!
# Chapter 4: Internal operations and algebraic structures

A Lean 4 formalization of Chapter 4 of Delgado Pineda and Muñoz Bouzo,
*Lenguaje matemático, conjuntos y números*, using Mathlib v4.28.0.
The numbered exercise results use Mathlib's algebraic structures. Where the
printed statement is false, the file records the correction or a counterexample.

Check from a Mathlib v4.28.0 checkout with `lake env lean /path/to/Chapter04.lean`.
-/

namespace MathematicalLanguage.Chapter04

open Function Set
open scoped BigOperators symmDiff

/-! ## 4.1. Internal operations -/

def TwoSidedIdentity {α : Type*} (op : α → α → α) (e : α) : Prop :=
  (∀ a, op e a = a) ∧ (∀ a, op a e = a)

def TwoSidedInverse {α : Type*} (op : α → α → α) (e a b : α) : Prop :=
  op a b = e ∧ op b a = e

/-- Proposition 4.5. -/
theorem identity_unique {α : Type*} {op : α → α → α} {e f : α}
    (he : TwoSidedIdentity op e) (hf : TwoSidedIdentity op f) : e = f :=
  (hf.2 e).symm.trans (he.1 f)

/-- Proposition 4.7. -/
theorem inverse_unique {α : Type*} {op : α → α → α} {e a b c : α}
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (he : TwoSidedIdentity op e) (hb : TwoSidedInverse op e a b)
    (hc : TwoSidedInverse op e a c) : b = c := by
  calc
    b = op b e := (he.2 b).symm
    _ = op b (op a c) := by rw [hc.1]
    _ = op (op b a) c := (assoc b a c).symm
    _ = c := by rw [hb.2, he.1]

/-! ## 4.2. Groups -/

section Groups

variable {G : Type*} [Group G]

/-- Proposition 4.12. -/
theorem group_laws (a b c : G) :
    (a * b = a * c ↔ b = c) ∧ (b * a = c * a ↔ b = c) ∧
      (a⁻¹)⁻¹ = a ∧ (a * b)⁻¹ = b⁻¹ * a⁻¹ := by simp

theorem group_equations (a b x : G) :
    (a * x = b ↔ x = a⁻¹ * b) ∧ (x * a = b ↔ x = b * a⁻¹) :=
  ⟨eq_inv_mul_iff_mul_eq.symm, eq_mul_inv_iff_mul_eq.symm⟩

/-- Proposition 4.14. The identity and inverses follow from the single closure law. -/
theorem subgroup_criterion (s : Set G) :
    (∃ H : Subgroup G, (H : Set G) = s) ↔
      s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a * b⁻¹ ∈ s := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨⟨1, H.one_mem⟩, fun _ ha _ hb => H.mul_mem ha (H.inv_mem hb)⟩
  · rintro ⟨⟨a, ha⟩, closed⟩
    have h1 : (1 : G) ∈ s := by simpa using closed a ha a ha
    have hinv : ∀ x ∈ s, x⁻¹ ∈ s := fun x hx => by simpa using closed 1 h1 x hx
    exact ⟨{
      carrier := s
      one_mem' := h1
      inv_mem' := hinv _
      mul_mem' := fun {x y} hx hy => by simpa using closed x hx y⁻¹ (hinv y hy)
    }, rfl⟩

end Groups

/-! ## 4.3. Rings -/

section Rings

variable {R : Type*}

/-- Proposition 4.21, zero and signs. -/
theorem ring_zero_and_signs [NonUnitalRing R] (a b : R) :
    a * 0 = 0 ∧ 0 * a = 0 ∧
      (-a) * b = -(a * b) ∧ a * (-b) = -(a * b) ∧ (-a) * (-b) = a * b := by simp

theorem difference_of_squares {R : Type*} [CommRing R] (a b : R) :
    (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring

/-- Newton's binomial formula for commuting elements. -/
theorem binomial {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (a + b)^n = ∑ k ∈ Finset.range (n + 1), a^k * b^(n-k) * (n.choose k : R) :=
  add_pow a b n

/-- Proposition 4.24, without an identity requirement. -/
theorem nonunital_subring_criterion [NonUnitalRing R] (s : Set R) :
    (∃ S : NonUnitalSubring R, (S : Set R) = s) ↔
      s.Nonempty ∧ (∀ a ∈ s, ∀ b ∈ s, a - b ∈ s) ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨⟨0, S.zero_mem⟩, fun _ ha _ hb => S.sub_mem ha hb, fun _ ha _ hb => S.mul_mem ha hb⟩
  · rintro ⟨⟨a, ha⟩, hsub, hmul⟩
    have h0 : (0 : R) ∈ s := by simpa using hsub a ha a ha
    have hneg : ∀ x ∈ s, -x ∈ s := fun x hx => by simpa using hsub 0 h0 x hx
    exact ⟨{
      carrier := s
      zero_mem' := h0
      neg_mem' := hneg _
      add_mem' := fun {x y} hx hy => by simpa using hsub x hx (-y) (hneg y hy)
      mul_mem' := fun hx hy => hmul _ hx _ hy
    }, rfl⟩

/-- Proposition 4.24, in a ring with identity. -/
theorem subring_criterion [Ring R] (s : Set R) :
    (∃ S : Subring R, (S : Set R) = s) ↔
      1 ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a - b ∈ s) ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.one_mem, fun _ ha _ hb => S.sub_mem ha hb, fun _ ha _ hb => S.mul_mem ha hb⟩
  · rintro ⟨h1, hsub, hmul⟩
    have h0 : (0 : R) ∈ s := by simpa using hsub 1 h1 1 h1
    have hneg : ∀ a ∈ s, -a ∈ s := fun a ha => by simpa using hsub 0 h0 a ha
    exact ⟨{
      carrier := s
      zero_mem' := h0
      one_mem' := h1
      neg_mem' := hneg _
      add_mem' := fun {a b} ha hb => by simpa using hsub a ha (-b) (hneg b hb)
      mul_mem' := fun ha hb => hmul _ ha _ hb
    }, rfl⟩

/-- Definition 4.29, for a commutative ring with identity. -/
theorem principal_ideal_membership [CommRing R] (a x : R) :
    x ∈ Ideal.span ({a} : Set R) ↔ ∃ c, x = a * c :=
  Ideal.mem_span_singleton

end Rings

/-! ## 4.4. Fields -/

section Fields

variable {K : Type*} [Field K]

/-- Proposition 4.33. The carrier of the multiplicative group is the nonzero part. -/
theorem field_units_are_nonzero (a : K) : IsUnit a ↔ a ≠ 0 :=
  isUnit_iff_ne_zero

/-- Proposition 4.33, the solution of a linear equation in a field. -/
theorem field_linear_equation {a : K} (ha : a ≠ 0) (b x : K) :
    a * x + b = 0 ↔ x = -b / a := by
  rw [eq_div_iff ha]
  rw [mul_comm x a, eq_neg_iff_add_eq_zero]

/-- Proposition 4.34. The identity hypothesis rules out the zero subring. -/
theorem subfield_criterion (s : Set K) :
    (∃ S : Subfield K, (S : Set K) = s) ↔
      1 ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a - b ∈ s) ∧
        (∀ a ∈ s, ∀ b ∈ s, b ≠ 0 → a / b ∈ s) := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.one_mem, fun _ ha _ hb => S.sub_mem ha hb, fun _ ha _ hb _ => S.div_mem ha hb⟩
  · rintro ⟨h1, hsub, hdiv⟩
    have h0 : (0 : K) ∈ s := by simpa using hsub 1 h1 1 h1
    have hneg : ∀ a ∈ s, -a ∈ s := fun a ha => by simpa using hsub 0 h0 a ha
    have hinv : ∀ a ∈ s, a⁻¹ ∈ s := by
      intro a ha
      by_cases h : a = 0
      · simpa [h] using h0
      · simpa using hdiv 1 h1 a ha h
    have hmul : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s := by
      intro a ha b hb
      by_cases h : b = 0
      · simpa [h] using h0
      · simpa [div_eq_mul_inv] using hdiv a ha b⁻¹ (hinv b hb) (inv_ne_zero h)
    exact ⟨{
      carrier := s
      zero_mem' := h0
      one_mem' := h1
      neg_mem' := hneg _
      add_mem' := fun {a b} ha hb => by simpa using hsub a ha (-b) (hneg b hb)
      mul_mem' := fun ha hb => hmul _ ha _ hb
      inv_mem' := hinv
    }, rfl⟩

end Fields

/-! ## 4.5. Order and algebraic operations -/

section Order

variable {A : Type*} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]

/-- Proposition 4.35. -/
theorem ordered_group_laws {a b c d : A} :
    (a ≤ b ↔ 0 ≤ b - a) ∧ (a ≤ b → c ≤ d → a + c ≤ b + d) ∧
      (a ≤ b ↔ -b ≤ -a) :=
  ⟨sub_nonneg.symm, add_le_add, neg_le_neg_iff.symm⟩

end Order

/-! ## 4.6. Homomorphisms -/

section Homomorphisms

variable {G H : Type*} [Group G] [Group H]

/-- Theorem 4.40, image and kernel. -/
theorem group_hom_image_kernel (f : G →* H) :
    (f.range : Set H) = Set.range f ∧ (f.ker : Set G) = {x | f x = 1} := ⟨rfl, rfl⟩

theorem group_hom_injective_iff (f : G →* H) :
    Injective f ↔ f.ker = ⊥ := (MonoidHom.ker_eq_bot_iff f).symm

theorem group_hom_surjective_iff (f : G →* H) :
    Surjective f ↔ f.range = ⊤ := MonoidHom.range_eq_top.symm

noncomputable def group_first_iso (f : G →* H) : G ⧸ f.ker ≃* f.range :=
  QuotientGroup.quotientKerEquivRange f

noncomputable def ring_first_iso {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    R ⧸ RingHom.ker f ≃+* f.range := RingHom.quotientKerEquivRange f

end Homomorphisms

/-! ## Worked exercises and further results -/

/-- Exercises 4.10 and 4.20. The Boolean ring of subsets has the stated operations. -/
theorem powerset_boolean_ring {α : Type*} (s t : Set α) :
    (toBoolRing s + toBoolRing t : AsBoolRing (Set α)) = toBoolRing (s ∆ t) ∧
      (toBoolRing s * toBoolRing t : AsBoolRing (Set α)) = toBoolRing (s ∩ t) := ⟨rfl, rfl⟩

/-- The class of a group element is its left coset. -/
theorem congruence_class {G : Type*} [CommGroup G] (H : Subgroup G) (a : G) :
    {b | b * a⁻¹ ∈ H} = (fun h : G => a * h) '' (H : Set G) := by
  ext b
  constructor
  · intro hb
    refine ⟨b * a⁻¹, hb, ?_⟩
    change a * (b * a⁻¹) = b
    rw [← mul_assoc, mul_comm a b, mul_assoc, mul_inv_cancel, mul_one]
  · rintro ⟨h, hh, rfl⟩
    change a * h * a⁻¹ ∈ H
    rw [mul_comm a h, mul_assoc, mul_inv_cancel, mul_one]
    exact hh

/-- Lagrange's theorem, stated for all groups. -/
theorem subgroup_card_dvd {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card H ∣ Nat.card G := H.card_subgroup_dvd_card

private theorem exists_integerSqrtTwo :
    ∃ S : Subring ℝ, (S : Set ℝ) = {x | ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * √2} := by
  apply (subring_criterion _).mpr
  refine ⟨⟨1, 0, by norm_num⟩, ?_, ?_⟩
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    refine ⟨a - c, b - d, ?_⟩
    push_cast
    ring
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    refine ⟨a * c + 2 * b * d, a * d + b * c, ?_⟩
    push_cast
    have hs : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination ((b : ℝ) * (d : ℝ)) * hs

/-- Exercises 4.15 and 4.25. Its underlying additive subgroup is obtained by coercion. -/
noncomputable def integerSqrtTwo : Subring ℝ := exists_integerSqrtTwo.choose

@[simp] theorem mem_integerSqrtTwo {x : ℝ} :
    x ∈ integerSqrtTwo ↔ ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * √2 := by
  change x ∈ (integerSqrtTwo : Set ℝ) ↔ _
  rw [show (integerSqrtTwo : Set ℝ) = _ from exists_integerSqrtTwo.choose_spec]
  rfl

/-- Exercise 4.16. Integer multiples of any element of an additive group form a subgroup. -/
theorem integer_multiples {G : Type*} [AddGroup G] (x : G) :
    ((AddSubgroup.zmultiples x : AddSubgroup G) : Set G) = Set.range (fun n : ℤ => n • x) :=
  rfl

/-- Exercise 4.23. A unit cannot annihilate a nonzero element. -/
theorem unit_not_zero_divisor {R : Type*} [Ring R] {a b : R}
    (ha : IsUnit a) (hb : b ≠ 0) : a * b ≠ 0 := by
  obtain ⟨u, rfl⟩ := ha
  intro hab
  have h := congrArg (fun z : R => (↑u⁻¹ : R) * z) hab
  exact hb (by simpa [← mul_assoc] using h)

/-- Exercise 4.26. The multiples of n omit the identity when n > 1. -/
theorem multiples_not_unital_subring {n : ℕ} (hn : 1 < n) :
    ¬ ∃ S : Subring ℤ, ∀ x : ℤ, x ∈ S ↔ (n : ℤ) ∣ x := by
  rintro ⟨S, hS⟩
  have h : (n : ℤ) ∣ 1 := (hS 1).mp S.one_mem
  have hd : n ∣ 1 := by exact_mod_cast h
  exact (ne_of_gt hn) (Nat.dvd_one.mp hd)

/-- Proposition 4.37(4–10). The additive clauses are in `ordered_group_laws`. -/
theorem ordered_ring_laws {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) :
    (a ≤ b → 0 ≤ c → a * c ≤ b * c) ∧
      (a ≤ b → c ≤ 0 → b * c ≤ a * c) ∧
      0 ≤ a ^ 2 ∧ 0 < (1 : R) ∧
      (0 ≤ |a| ∧ (|a| = 0 ↔ a = 0)) ∧
      |a * b| = |a| * |b| ∧ |a + b| ≤ |a| + |b| :=
  ⟨mul_le_mul_of_nonneg_right, mul_le_mul_of_nonpos_right, sq_nonneg a, zero_lt_one,
    ⟨abs_nonneg a, abs_eq_zero⟩, abs_mul a b, abs_add_le a b⟩

/-- Proposition 4.37(11–13). Inversion reverses order on each side of zero. -/
theorem ordered_field_inverse_laws {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b : K} :
    (0 ≤ a → 0 ≤ a⁻¹) ∧ (0 < a → a ≤ b → b⁻¹ ≤ a⁻¹) ∧
      (a ≤ b → b < 0 → b⁻¹ ≤ a⁻¹) := by
  refine ⟨inv_nonneg.mpr, ?_, ?_⟩
  · intro ha hab
    exact inv_le_inv₀ (ha.trans_le hab) ha |>.mpr hab
  · intro hab hb
    exact inv_le_inv_of_neg hb (hab.trans_lt hb) |>.mpr hab

/-- Proposition 4.39. Images and preimages under a group homomorphism are subgroups. -/
theorem group_hom_subgroups {G H : Type*} [Group G] [Group H]
    (f : G →* H) (S : Subgroup G) (T : Subgroup H) :
    (S.map f : Set H) = f '' (S : Set G) ∧
      (T.comap f : Set G) = f ⁻¹' (T : Set H) := ⟨rfl, rfl⟩

/-- A ring homomorphism in the book's sense preserves addition and multiplication. -/
theorem nonunital_ring_hom_image {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]
    (f : R →ₙ+* S) :
    ∃ T : NonUnitalSubring S, (T : Set S) = Set.range f := ⟨f.range, rfl⟩

/-- The zero fiber of a ring homomorphism is an ideal, even without preservation of one. -/
def nonunitalRingHomKernel {R S : Type*} [CommRing R] [NonUnitalRing S]
    (f : R →ₙ+* S) : Ideal R where
  carrier := {x | f x = 0}
  zero_mem' := f.map_zero
  add_mem' := fun {a b} (ha : f a = 0) (hb : f b = 0) => by
    show f (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  smul_mem' := fun c a (ha : f a = 0) => by
    show f (c * a) = 0
    rw [map_mul, ha, mul_zero]

/-! ## Cardinal arithmetic -/

open Cardinal in
theorem cardinal_sum_product {α β : Type u} :
    #(α ⊕ β) = #α + #β ∧ #(α × β) = #α * #β := by simp

open Cardinal in
theorem cardinal_disjoint_union {α : Type u} {s t : Set α} (h : Disjoint s t) :
    #(s ∪ t : Set α) = #s + #t := by
  classical
  calc
    #(s ∪ t : Set α) = #(s ⊕ t) := mk_congr (Equiv.Set.union h)
    _ = #s + #t := by simp

/-- Exercise 4.42. -/
theorem cardinal_add_laws (a b c : Cardinal.{u}) :
    a + b = b + a ∧ (a + b) + c = a + (b + c) ∧ a + 0 = a ∧
      (a + b = 0 ↔ a = 0 ∧ b = 0) :=
  ⟨add_comm _ _, add_assoc _ _ _, add_zero _, by simp⟩

/-- Exercise 4.43. -/
theorem cardinal_le_iff (a b : Cardinal.{u}) :
    a ≤ b ↔ ∃ c, a + c = b := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_add_of_le h
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    exact le_self_add

/-- Exercise 4.44. -/
theorem cardinal_mul_laws (a b c : Cardinal.{u}) :
    a * b = b * a ∧ (a * b) * c = a * (b * c) ∧ a * 1 = a ∧ a * 0 = 0 ∧
      (a * b = 1 ↔ a = 1 ∧ b = 1) ∧ (a * b = 0 ↔ a = 0 ∨ b = 0) ∧
        a * (b + c) = a * b + a * c := by
  refine ⟨mul_comm _ _, mul_assoc _ _ _, mul_one _, mul_zero _, ?_, mul_eq_zero, mul_add _ _ _⟩
  constructor
  · intro h
    have ha : IsUnit a := (isUnit_iff_exists_inv).mpr ⟨b, h⟩
    have hb : IsUnit b := (isUnit_iff_exists_inv).mpr ⟨a, (mul_comm b a).trans h⟩
    exact ⟨Cardinal.isUnit_iff.mp ha, Cardinal.isUnit_iff.mp hb⟩
  · rintro ⟨rfl, rfl⟩
    exact one_mul 1

/-! ## Proposed exercises -/

/-- Exercise 1. With the identity labeled 0, addition modulo 3 is the unique table. -/
theorem exercise01 :
    ∃! op : Fin 3 → Fin 3 → Fin 3,
      TwoSidedIdentity op 0 ∧
      (∀ a b c, op (op a b) c = op a (op b c)) ∧
      (∀ a, ∃ b, TwoSidedInverse op 0 a b) := by
  refine ⟨(· + ·), ⟨⟨zero_add, add_zero⟩, add_assoc, fun a => ⟨-a, by simp [TwoSidedInverse]⟩⟩, ?_⟩
  rintro op ⟨he, ha, hInv⟩
  have left : ∀ a, Injective (op a) := by
    intro a b c h
    obtain ⟨d, _, hd⟩ := hInv a
    simpa only [← ha, hd, he.1] using congrArg (op d) h
  have right : ∀ a, Injective (fun x => op x a) := by
    intro a b c h
    obtain ⟨d, hd, _⟩ := hInv a
    simpa only [ha, hd, he.2] using congrArg (fun x => op x d) h
  have square : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b → op a a = b := by
    intro a b ha0 hb0 hab
    have cover : ∀ x : Fin 3, x = 0 ∨ x = a ∨ x = b := by
      intro x
      fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all
    have hne : op a a ≠ a := fun h => ha0 (left a (h.trans (he.2 a).symm))
    have hab0 : op a b ≠ b := fun h => ha0 (right b (h.trans (he.1 b).symm))
    rcases cover (op a a) with h | h | h
    · rcases cover (op a b) with h' | h' | h'
      · exact (hab (left a (h.trans h'.symm))).elim
      · exact (hb0 (left a (h'.trans (he.2 a).symm))).elim
      · exact (hab0 h').elim
    · exact (hne h).elim
    · exact h
  have h11 : op 1 1 = 2 := square 1 2 (by decide) (by decide) (by decide)
  have h22 : op 2 2 = 1 := square 2 1 (by decide) (by decide) (by decide)
  have cross : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b → op a a = b → op a b = 0 := by
    intro a b ha0 hb0 hab h
    have hne₁ : op a b ≠ a := fun h' => hb0 (left a (h'.trans (he.2 a).symm))
    have hne₂ : op a b ≠ b := fun h' => hab (left a (h.trans h'.symm))
    have cover : ∀ x : Fin 3, x = 0 ∨ x = a ∨ x = b := by
      intro x
      fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all
    exact (cover (op a b)).resolve_right (not_or_intro hne₁ hne₂)
  have h12 : op 1 2 = 0 := cross 1 2 (by decide) (by decide) (by decide) h11
  have h21 : op 2 1 = 0 := cross 2 1 (by decide) (by decide) (by decide) h22
  funext a b
  fin_cases a <;> fin_cases b <;> first
  | exact he.1 _
  | exact he.2 _
  | exact h11
  | exact h12
  | exact h21
  | exact h22

/-- Exercise 2. -/
theorem exercise02 {G : Type*} [Group G] (H J : Subgroup G) :
    ((H ⊓ J : Subgroup G) : Set G) = (H : Set G) ∩ (J : Set G) := rfl

section GroupCongruences

variable {G : Type*} [CommGroup G]

/-- Exercise 3(i). -/
theorem exercise03_mul (H : Subgroup G) {a a' b b' : G}
    (ha : a * a'⁻¹ ∈ H) (hb : b * b'⁻¹ ∈ H) :
    a * b * (a' * b')⁻¹ ∈ H := by
  convert H.mul_mem ha hb using 1
  rw [mul_inv_rev]
  ac_rfl

theorem exercise03_congruence (H : Subgroup G) (a b : G) :
    (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b ↔ a * b⁻¹ ∈ H := by
  simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem (N := H) (x := a) (y := b))

/-- Exercise 3(ii). The quotient group multiplication is induced by the representatives. -/
theorem exercise03_quotient (H : Subgroup G) (a b : G) :
    QuotientGroup.mk (a * b) = (QuotientGroup.mk a : G ⧸ H) * QuotientGroup.mk b := rfl

/-- Exercise 4. A multiplicatively compatible equivalence is congruence modulo its identity class. -/
theorem exercise04 (r : Setoid G)
    (compat : ∀ {a a' b b'}, r.r a a' → r.r b b' → r.r (a * b) (a' * b')) :
    ∃ H : Subgroup G, (∀ a, a ∈ H ↔ r.r a 1) ∧
      ∀ a b, r.r a b ↔ a * b⁻¹ ∈ H := by
  let H : Subgroup G := {
    carrier := {x | r.r x 1}
    one_mem' := r.refl 1
    mul_mem' := fun hx hy => by simpa only [one_mul] using compat hx hy
    inv_mem' := fun {x} hx => by
      have h := compat hx (r.refl x⁻¹)
      simpa only [mul_inv_cancel, one_mul] using r.symm h
  }
  refine ⟨H, fun _ => Iff.rfl, fun a b => ?_⟩
  change r.r a b ↔ r.r (a * b⁻¹) 1
  constructor
  · intro h
    simpa only [mul_inv_cancel] using compat h (r.refl b⁻¹)
  · intro h
    simpa only [one_mul, mul_assoc, inv_mul_cancel, mul_one] using compat h (r.refl b)

end GroupCongruences

/-- Exercise 5. Doubling is additive exactly when the additive group is commutative. -/
theorem exercise05 {G : Type*} [AddGroup G] :
    (∃ f : G →+ G, ∀ a, f a = a + a) ↔ ∀ a b : G, a + b = b + a := by
  constructor
  · rintro ⟨f, hf⟩ a b
    have h := f.map_add b a
    rw [hf, hf, hf] at h
    have h' : b + ((a + b) + a) = b + ((b + a) + a) := by
      simpa only [add_assoc] using h
    exact add_right_cancel (add_left_cancel h')
  · intro h
    refine ⟨{ toFun := fun a => a + a, map_zero' := zero_add 0, map_add' := ?_ }, fun _ => rfl⟩
    intro a b
    rw [add_assoc a b (a + b), ← add_assoc b a b, h b a]
    simp only [add_assoc]

/-! ### Exercise 6. The real affine group -/

noncomputable def affineProduct (x y : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * y.1, x.1 * y.2 + x.2)

theorem affineProduct_identity : TwoSidedIdentity affineProduct (1, 0) := by
  constructor <;> intro x <;> simp [affineProduct]

theorem exercise06_singular :
    ¬ ∃ y, affineProduct (0, 0) y = (1, 0) := by
  rintro ⟨y, hy⟩
  have h := congrArg Prod.fst hy
  norm_num [affineProduct] at h

theorem exercise06_not_group :
    ¬ ∃ e : ℝ × ℝ, TwoSidedIdentity affineProduct e ∧
      ∀ x, ∃ y, TwoSidedInverse affineProduct e x y := by
  rintro ⟨e, he, h⟩
  obtain rfl := identity_unique he affineProduct_identity
  obtain ⟨y, hy, _⟩ := h (0, 0)
  exact exercise06_singular ⟨y, hy⟩

/-- Affine transformations with nonzero slope. -/
def Affine := {x : ℝ × ℝ // x.1 ≠ 0}

namespace Affine

def slope (x : Affine) : ℝ := x.val.1

def offset (x : Affine) : ℝ := x.val.2

theorem slope_ne_zero (x : Affine) : x.slope ≠ 0 := x.property

noncomputable def mk (a b : ℝ) (ha : a ≠ 0) : Affine := ⟨(a, b), ha⟩

@[ext] theorem ext {x y : Affine} (h₁ : x.slope = y.slope) (h₂ : x.offset = y.offset) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

private noncomputable def identity : Affine := mk 1 0 one_ne_zero

private noncomputable def compose (x y : Affine) : Affine :=
  mk (x.slope * y.slope) (x.slope * y.offset + x.offset)
    (mul_ne_zero x.slope_ne_zero y.slope_ne_zero)

private noncomputable def inverse (x : Affine) : Affine :=
  mk x.slope⁻¹ (-(x.slope⁻¹ * x.offset)) (inv_ne_zero x.slope_ne_zero)

noncomputable instance : Group Affine where
  one := identity
  mul := compose
  inv := inverse
  mul_assoc x y z := by
    change compose (compose x y) z = compose x (compose y z)
    apply ext
    · change x.slope * y.slope * z.slope = x.slope * (y.slope * z.slope)
      exact mul_assoc _ _ _
    · change x.slope * y.slope * z.offset + (x.slope * y.offset + x.offset) =
        x.slope * (y.slope * z.offset + y.offset) + x.offset
      ring
  one_mul x := by
    change compose identity x = x
    apply ext
    · exact one_mul _
    · change 1 * x.offset + 0 = x.offset
      simp
  mul_one x := by
    change compose x identity = x
    apply ext
    · exact mul_one _
    · change x.slope * 0 + x.offset = x.offset
      simp
  inv_mul_cancel x := by
    change compose (inverse x) x = identity
    apply ext
    · exact inv_mul_cancel₀ x.slope_ne_zero
    · exact add_neg_cancel _

@[simp] theorem slope_one : (1 : Affine).slope = 1 := rfl
@[simp] theorem offset_one : (1 : Affine).offset = 0 := rfl
@[simp] theorem slope_mul (x y : Affine) : (x * y).slope = x.slope * y.slope := rfl
@[simp] theorem offset_mul (x y : Affine) : (x * y).offset = x.slope * y.offset + x.offset := rfl
@[simp] theorem slope_inv (x : Affine) : x⁻¹.slope = x.slope⁻¹ := rfl
@[simp] theorem offset_inv (x : Affine) : x⁻¹.offset = -(x.slope⁻¹ * x.offset) := rfl

theorem product_coordinates (x y : Affine) : (x * y).val = affineProduct x.val y.val := rfl

theorem exercise06_noncommutative : ∃ x y : Affine, x * y ≠ y * x := by
  refine ⟨mk 2 0 (by norm_num), mk 1 1 one_ne_zero, fun h => ?_⟩
  have h' := congrArg offset h
  change (2 : ℝ) * 1 + 0 = 1 * 0 + 1 at h'
  norm_num at h'

noncomputable def positiveSlope : Subgroup Affine where
  carrier := {x | 0 < x.slope}
  one_mem' := by change (0 : ℝ) < 1; norm_num
  mul_mem' := fun {x y} hx hy => show 0 < x.slope * y.slope from mul_pos hx hy
  inv_mem' := fun {x} hx => show 0 < x.slope⁻¹ from inv_pos.mpr hx

noncomputable def translations : Subgroup Affine where
  carrier := {x | x.slope = 1}
  one_mem' := rfl
  mul_mem' := fun {x y} hx hy => by
    change x.slope = 1 at hx
    change y.slope = 1 at hy
    change (x * y).slope = 1
    simp [hx, hy]
  inv_mem' := fun {x} hx => by
    change x.slope = 1 at hx
    change x⁻¹.slope = 1
    simp [hx]

noncomputable def rationalCoefficients : Subgroup Affine where
  carrier := {x | ∃ a b : ℚ, (a : ℝ) = x.slope ∧ (b : ℝ) = x.offset}
  one_mem' := ⟨1, 0, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    exact ⟨a * c, a * d + b, by simp [ha, hc], by simp [ha, hb, hd]⟩
  inv_mem' := by
    rintro x ⟨a, b, ha, hb⟩
    exact ⟨a⁻¹, -(a⁻¹ * b), by simp [ha], by simp [ha, hb]⟩

theorem exercise06_integer_not_subgroup :
    ¬ ∃ H : Subgroup Affine,
      ∀ x, x ∈ H ↔ ∃ a b : ℤ, (a : ℝ) = x.slope ∧ (b : ℝ) = x.offset := by
  rintro ⟨H, hH⟩
  let x := mk 2 0 (by norm_num)
  have hx : x ∈ H := (hH x).2 ⟨2, 0, by norm_num [x, slope, mk], by simp [x, offset, mk]⟩
  obtain ⟨a, _, ha, _⟩ := (hH x⁻¹).1 (H.inv_mem hx)
  have hreal : (a : ℝ) * 2 = 1 := by
    rw [ha, slope_inv]
    change (2 : ℝ)⁻¹ * 2 = 1
    norm_num
  have hint : a * 2 = 1 := by exact_mod_cast hreal
  omega

/-- The operation on the image is composition of bijections of the line. -/
noncomputable def acting : Affine →* Equiv.Perm ℝ where
  toFun x := {
    toFun := fun t => x.slope * t + x.offset
    invFun := fun t => x.slope⁻¹ * (t - x.offset)
    left_inv := fun t => by field_simp [x.slope_ne_zero]; ring
    right_inv := fun t => by field_simp [x.slope_ne_zero]; ring
  }
  map_one' := by ext t; change (1 : ℝ) * t + 0 = t; ring
  map_mul' x y := by
    ext t
    change x.slope * y.slope * t + (x.slope * y.offset + x.offset) =
      x.slope * (y.slope * t + y.offset) + x.offset
    ring

theorem acting_injective : Injective acting := by
  intro x y h
  have h0 := congrArg (fun p : Equiv.Perm ℝ => p 0) h
  have h1 := congrArg (fun p : Equiv.Perm ℝ => p 1) h
  change x.slope * 0 + x.offset = y.slope * 0 + y.offset at h0
  change x.slope * 1 + x.offset = y.slope * 1 + y.offset at h1
  simp only [mul_zero, zero_add] at h0
  simp only [mul_one, h0] at h1
  exact ext (add_right_cancel h1) h0

noncomputable def exercise06_iso : Affine ≃* acting.range :=
  MonoidHom.ofInjective acting_injective

end Affine

/-- Exercise 7. The units form a group and represent exactly the invertible elements. -/
theorem exercise07 {R : Type*} [Ring R] (a : R) :
    (∃ u : Rˣ, (u : R) = a) ↔ ∃ b, a * b = 1 ∧ b * a = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(u⁻¹ : Rˣ), u.val_inv, u.inv_val⟩
  · rintro ⟨b, hab, hba⟩
    exact ⟨⟨a, b, hab, hba⟩, rfl⟩

/-- Exercise 8, for rings without a required identity. -/
theorem exercise08 {R : Type*} [NonUnitalRing R] (S T : NonUnitalSubring R) :
    ((S ⊓ T : NonUnitalSubring R) : Set R) = (S : Set R) ∩ (T : Set R) := rfl

theorem exercise08_unital {R : Type*} [Ring R] (S T : Subring R) :
    ((S ⊓ T : Subring R) : Set R) = (S : Set R) ∩ (T : Set R) := rfl

section RingCongruences

variable {R : Type*} [CommRing R]

/-- Exercise 9(i). -/
theorem exercise09_mul (I : Ideal R) {a a' b b' : R}
    (ha : a - a' ∈ I) (hb : b - b' ∈ I) : a * b - a' * b' ∈ I := by
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem] at ha hb ⊢
  simp only [map_mul, ha, hb]

/-- Exercise 9(ii). The quotient ring operations are induced by those of the base ring. -/
theorem exercise09_quotient (I : Ideal R) (a b : R) :
    Ideal.Quotient.mk I (a + b) = Ideal.Quotient.mk I a + Ideal.Quotient.mk I b ∧
      Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I a * Ideal.Quotient.mk I b :=
  ⟨map_add _ _ _, map_mul _ _ _⟩

/-- Exercise 10. An equivalence compatible with both operations comes from an ideal. -/
theorem exercise10 (r : Setoid R)
    (hadd : ∀ {a a' b b'}, r.r a a' → r.r b b' → r.r (a + b) (a' + b'))
    (hmul : ∀ {a a' b b'}, r.r a a' → r.r b b' → r.r (a * b) (a' * b')) :
    ∃ I : Ideal R, (∀ a, a ∈ I ↔ r.r a 0) ∧ ∀ a b, r.r a b ↔ a - b ∈ I := by
  let I : Ideal R := {
    carrier := {a | r.r a 0}
    zero_mem' := r.refl 0
    add_mem' := fun ha hb => by simpa only [add_zero] using hadd ha hb
    smul_mem' := fun a _ hb => by simpa only [smul_eq_mul, mul_zero] using hmul (r.refl a) hb
  }
  refine ⟨I, fun _ => Iff.rfl, fun a b => ?_⟩
  change r.r a b ↔ r.r (a - b) 0
  constructor
  · intro h
    simpa only [← sub_eq_add_neg, sub_self] using hadd h (r.refl (-b))
  · intro h
    simpa only [sub_add_cancel, zero_add] using hadd h (r.refl b)

end RingCongruences

/-- Exercise 11(i). A proper factorization gives two nonzero classes with zero product. -/
theorem exercise11_composite {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    ∃ a b : ZMod n, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hp
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab; omega
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [Ne, CharP.cast_eq_zero_iff (ZMod n) n]
    exact fun h => (not_le_of_gt ha) (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) h)
  · rw [Ne, CharP.cast_eq_zero_iff (ZMod n) n]
    exact fun h => (not_le_of_gt hb) (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h)
  · rw [← Nat.cast_mul, hab, ZMod.natCast_self]

/-- Exercise 11(ii). The nonzero hypothesis is part of the book's definition of zero divisor. -/
theorem exercise11_nonunit {R : Type*} [CommRing R] [Finite R] {a : R}
    (_ha : a ≠ 0) (hu : ¬ IsUnit a) : ∃ b : R, b ≠ 0 ∧ a * b = 0 := by
  classical
  by_contra h
  letI := Fintype.ofFinite R
  have injective : Injective (fun x : R => a * x) := by
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hz
    exact h ⟨x - y, hz, by rw [mul_sub]; exact sub_eq_zero.mpr hxy⟩
  obtain ⟨b, hb⟩ := Finite.injective_iff_surjective.mp injective (1 : R)
  exact hu ((isUnit_iff_exists_inv).mpr ⟨b, hb⟩)

/-- Exercise 11, conclusion. The lower bound excludes the trivial ring and modulus zero. -/
theorem exercise11_field_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    IsField (ZMod n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨a, b, ha, hb, hab⟩ := exercise11_composite hn hp
    letI := h.toField
    exact (mul_ne_zero ha hb) hab
  · intro hp
    letI : Fact n.Prime := ⟨hp⟩
    exact Field.toIsField _

/-- Exercise 12. -/
theorem exercise12 {R : Type*} [CommRing R] [IsDomain R] [Finite R] : IsField R :=
  Finite.isField_of_domain R

/-- Exercise 13. Mathlib's trivial square-zero extension has these real pair operations. -/
theorem exercise13_operations (x y : TrivSqZeroExt ℝ ℝ) :
    (x + y).fst = x.fst + y.fst ∧ (x + y).snd = x.snd + y.snd ∧
      (x * y).fst = x.fst * y.fst ∧ (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul]

theorem exercise13_zero_divisor :
    ∃ e : TrivSqZeroExt ℝ ℝ, e ≠ 0 ∧ e * e = 0 := by
  refine ⟨⟨0, 1⟩, ?_, ?_⟩
  · intro h
    have h' := congrArg TrivSqZeroExt.snd h
    change (1 : ℝ) = 0 at h'
    norm_num at h'
  · ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]

section IdealOperations

variable {R : Type*} [CommRing R]

/-- Exercise 14(i), intersection. -/
theorem exercise14_inter (I J : Ideal R) :
    ((I ⊓ J : Ideal R) : Set R) = (I : Set R) ∩ (J : Set R) := rfl

/-- Exercise 14(i), union. -/
theorem exercise14_union (I J : Ideal R) :
    (∃ K : Ideal R, (K : Set R) = (I : Set R) ∪ (J : Set R)) ↔ I ≤ J ∨ J ≤ I := by
  constructor
  · rintro ⟨K, hK⟩
    by_contra h
    push_neg at h
    obtain ⟨x, hxI, hxJ⟩ : ∃ x, x ∈ I ∧ x ∉ J := by simpa only [SetLike.not_le_iff_exists] using h.1
    obtain ⟨y, hyJ, hyI⟩ : ∃ y, y ∈ J ∧ y ∉ I := by simpa only [SetLike.not_le_iff_exists] using h.2
    have hx : x ∈ K := by change x ∈ (K : Set R); rw [hK]; exact Or.inl hxI
    have hy : y ∈ K := by change y ∈ (K : Set R); rw [hK]; exact Or.inr hyJ
    have hxy : x + y ∈ (K : Set R) := K.add_mem hx hy
    rw [hK] at hxy
    rcases hxy with hi | hj
    · exact hyI (by simpa using I.sub_mem hi hxI)
    · exact hxJ (by simpa using J.sub_mem hj hyJ)
  · rintro (h | h)
    · exact ⟨J, (union_eq_right.mpr h).symm⟩
    · exact ⟨I, (union_eq_left.mpr h).symm⟩

/-- Exercise 14(ii), sum. -/
theorem exercise14_sum (I J : Ideal R) (x : R) :
    x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x := Submodule.mem_sup

/-- Exercise 14(ii), product. Lists encode finite sums of products, including zero. -/
theorem exercise14_product (I J : Ideal R) (x : R) :
    x ∈ I * J ↔
      ∃ l : List (R × R), (∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ J) ∧
        (l.map fun p => p.1 * p.2).sum = x := by
  constructor
  · intro hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · refine ⟨[(a, b)], ?_, by simp⟩
      intro p hp
      rw [List.mem_singleton] at hp
      subst p
      exact ⟨ha, hb⟩
    · obtain ⟨l, hl, hla⟩ := ha
      obtain ⟨m, hm, hmb⟩ := hb
      refine ⟨l ++ m, ?_, by simp [hla, hmb]⟩
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hl p hp
      · exact hm p hp
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact (I * J).zero_mem
    | cons p l ih =>
      obtain ⟨hpI, hpJ⟩ := hl p (by simp)
      exact (I * J).add_mem (Ideal.mul_mem_mul hpI hpJ) (ih (fun q hq => hl q (by simp [hq])))

end IdealOperations

section AbsoluteValues

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Exercise 15. The right-hand side is the absolute value of the difference. -/
theorem exercise15 (a b : R) : |(|a| - |b|)| ≤ |a - b| := by
  have hab : |a| ≤ |a - b| + |b| := by
    simpa only [sub_add_cancel] using (abs_add_le (a - b) b)
  have hba : |b| ≤ |a - b| + |a| := by
    simpa only [sub_add_cancel, abs_sub_comm b a] using (abs_add_le (b - a) a)
  exact abs_le.mpr ⟨by simpa using neg_le_neg (sub_le_iff_le_add.mpr hba),
    sub_le_iff_le_add.mpr hab⟩

theorem exercise15_printed_counterexample :
    ¬ (|(|(0 : ℤ)| - |(1 : ℤ)|)| ≤ |(0 : ℤ)| - |(1 : ℤ)|) := by norm_num

/-- Exercise 16. The minimum requires a minus sign. -/
theorem exercise16 (a b : R) :
    2 * max a b = a + b + |a - b| ∧ 2 * min a b = a + b - |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> noncomm_ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> noncomm_ring

theorem exercise16_printed_counterexample :
    2 * min (0 : ℤ) 1 ≠ 0 + 1 + |(0 : ℤ) - 1| := by norm_num

end AbsoluteValues

/-- Exercise 17. In Mathlib's convention the identity also holds at zero. -/
theorem exercise17 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a : K) :
    |a⁻¹| = |a|⁻¹ := abs_inv a

/-- Exercise 18. In fact the bound holds with a factor of two on the left. -/
theorem exercise18_sharp {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
  have h := sq_nonneg (|a| - |b|)
  rw [abs_mul]
  nlinarith only [h, sq_abs a, sq_abs b]

theorem exercise18 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) : |a * b| ≤ a ^ 2 + b ^ 2 := by
  linarith only [exercise18_sharp a b, abs_nonneg (a * b)]

/-- Exercise 19(i), the binomial expansion at `1 + 1`. -/
theorem exercise19_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), n.choose k) = 2 ^ n := by
  simpa using (add_pow (1 : ℕ) 1 n).symm

/-- Exercise 19(ii), the binomial expansion at `1 - 1`, with the boundary case. -/
theorem exercise19_alternating (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((-1) ^ k * n.choose k : ℤ)) =
      if n = 0 then 1 else 0 := by
  have h : (∑ k ∈ Finset.range (n + 1), ((-1) ^ k * n.choose k : ℤ)) = 0 ^ n := by
    simpa using (binomial (-1 : ℤ) 1 n).symm
  rw [h]
  cases n <;> simp

/-- Exercise 20(a). -/
theorem exercise20_upper_bound {U V : Type*} [Preorder U] [Preorder V]
    {f : U → V} (hf : Monotone f) {s : Set U} {m : U} (hm : m ∈ upperBounds s) :
    f m ∈ upperBounds (f '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  exact hf (hm hx)

/-- Exercise 20(b). -/
theorem exercise20_maximum {U V : Type*} [Preorder U] [Preorder V]
    {f : U → V} (hf : Monotone f) {s : Set U} {m : U} (hm : IsGreatest s m) :
    IsGreatest (f '' s) (f m) :=
  ⟨⟨m, hm.1, rfl⟩, exercise20_upper_bound hf hm.2⟩

/-- Exercise 20(c) fails even for a strictly increasing real function. -/
theorem exercise20_supremum_counterexample :
    ∃ (f : ℝ → ℝ) (s : Set ℝ) (m : ℝ),
      StrictMono f ∧ s.Nonempty ∧ IsLUB s m ∧ ¬ IsLUB (f '' s) (f m) := by
  let f : ℝ → ℝ := fun x => if x < 0 then x else x + 1
  refine ⟨f, Iio 0, 0, ?_, ⟨-1, by norm_num⟩, isLUB_Iio, ?_⟩
  · intro x y h
    dsimp [f]
    by_cases hx : x < 0
    · by_cases hy : y < 0
      · simpa [hx, hy] using h
      · rw [if_pos hx, if_neg hy]
        linarith
    · have hy : ¬ y < 0 := fun hy => hx (h.trans hy)
      simpa only [if_neg hx, if_neg hy, add_lt_add_iff_right] using h
  · have h0 : (0 : ℝ) ∈ upperBounds (f '' Iio 0) := by
      rintro _ ⟨x, hx, rfl⟩
      change x < 0 at hx
      simpa [f, hx] using hx.le
    intro h
    have h' := h.2 h0
    norm_num [f] at h'

/-- An order isomorphism does preserve the least upper bound in Exercise 20(c). -/
theorem exercise20_supremum_order_iso {U V : Type*} [Preorder U] [Preorder V]
    (f : U ≃o V) {s : Set U} {m : U} (hm : IsLUB s m) :
    IsLUB (f '' s) (f m) :=
  f.isLUB_image'.mpr hm

end MathematicalLanguage.Chapter04
