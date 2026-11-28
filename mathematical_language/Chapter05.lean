import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

/-!
# Chapter 5: Natural numbers and integers

A Lean 4 formalization of Chapter 5 of Delgado Pineda and Muñoz Bouzo,
*Lenguaje matemático, conjuntos y números*. Natural numbers use Lean's inductive
type and integers are also realized as the quotient of pairs in the book.
Lean extends the book's natural power operation by setting `0 ^ 0 = 1`.

Check from a Mathlib v4.28.0 checkout with `lake env lean /path/to/Chapter05.lean`.
-/

namespace MathematicalLanguage.Chapter05

open Function Finset
open scoped BigOperators

/-! ## Natural numbers, induction and finite sets -/

theorem peano_successor (n m : ℕ) : n.succ ≠ 0 ∧ (n.succ = m.succ ↔ n = m) :=
  ⟨Nat.succ_ne_zero n, by simp⟩

theorem natural_induction {P : ℕ → Prop} (base : P 0) (step : ∀ n, P n → P (n + 1)) :
    ∀ n, P n := Nat.rec base step

theorem strong_induction {P : ℕ → Prop} (step : ∀ n, (∀ m < n, P m) → P n) :
    ∀ n, P n := fun n => Nat.strongRecOn n step

theorem least_natural {P : ℕ → Prop} [DecidablePred P] (h : ∃ n, P n) :
    P (Nat.find h) ∧ ∀ m, P m → Nat.find h ≤ m :=
  ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩

theorem natural_arithmetic (a b c : ℕ) :
    a + 0 = a ∧ a + b.succ = (a + b).succ ∧
      a * 0 = 0 ∧ a * b.succ = a * b + a ∧
      (a ≤ b ↔ ∃ d, b = a + d) ∧ (a + c ≤ b + c ↔ a ≤ b) := by
  exact ⟨rfl, rfl, rfl, rfl, ⟨exists_add_of_le, by rintro ⟨d, rfl⟩; omega⟩,
    Nat.add_le_add_iff_right⟩

theorem natural_powers (a b m n : ℕ) :
    a^0 = 1 ∧ a^(n+1) = a^n*a ∧ a^(m+n) = a^m*a^n ∧
      (a*b)^n = a^n*b^n ∧ (a^m)^n = a^(m*n) :=
  ⟨pow_zero _, pow_succ _ _, pow_add _ _ _, mul_pow _ _ _, (pow_mul _ _ _).symm⟩

/-- Proposition 5.10. A set of naturals is finite exactly when bounded above. -/
theorem natural_finite_iff_bounded (s : Set ℕ) : s.Finite ↔ BddAbove s := by
  constructor
  · exact Set.Finite.bddAbove
  · rintro ⟨m, hm⟩
    exact (Set.finite_lt_nat (m+1)).subset fun n hn => Nat.lt_succ_of_le (hm hn)

theorem finite_card_equivalence {α β : Type*} [Fintype α] [Fintype β] :
    Nonempty (α ≃ β) ↔ Fintype.card α = Fintype.card β :=
  ⟨fun ⟨e⟩ => Fintype.card_congr e, fun h => ⟨Fintype.equivOfCardEq h⟩⟩

theorem injective_card_le {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Injective f) : Fintype.card α ≤ Fintype.card β :=
  Fintype.card_le_of_injective f hf

theorem surjective_card_le {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Surjective f) : Fintype.card β ≤ Fintype.card α :=
  Fintype.card_le_of_surjective f hf

theorem bijective_of_surjective_equal_cards {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Surjective f) (h : Fintype.card α = Fintype.card β) : Bijective f :=
  (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, h⟩

theorem counting_principles {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] :
    Fintype.card (α ⊕ β) = Fintype.card α + Fintype.card β ∧
      Fintype.card (α × β) = Fintype.card α * Fintype.card β ∧
      Fintype.card (α → β) = Fintype.card β ^ Fintype.card α := by simp

theorem subsets_of_size {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    (s.powersetCard k).card = s.card.choose k := card_powersetCard k s

/-- Propositions 5.15 and 5.16, finite inclusion-exclusion for two sets. -/
theorem finite_union_card {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∪ t).card + (s ∩ t).card = s.card + t.card :=
  card_union_add_card_inter _ _

/-- Propositions 5.20–5.22. -/
theorem finite_function_counts {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] :
    Fintype.card (Finset α) = 2 ^ Fintype.card α ∧
      Fintype.card (α ↪ β) = (Fintype.card β).descFactorial (Fintype.card α) :=
  ⟨Fintype.card_finset, Fintype.card_embedding_eq⟩

theorem finite_bijection_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (e : α ≃ β) :
    Fintype.card (α ≃ β) = (Fintype.card α).factorial :=
  Fintype.card_equiv e

/-! ## Infinite sets -/

/-- Theorem 5.26. -/
theorem cantor_no_equivalence (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  rintro ⟨e⟩
  exact Function.cantor_surjective e e.surjective

/-- Proposition 5.30. -/
def naturalPairing : (ℕ × ℕ) ≃ ℕ := Nat.pairEquiv

/-- Proposition 5.32(ii). -/
theorem countably_infinite_product (α β : Type) [Countable α] [Countable β]
    [Infinite α] [Infinite β] : Nonempty (ℕ ≃ α × β) :=
  Cardinal.eq.mp (by simp [Cardinal.mk_eq_aleph0])

/-- Proposition 5.32(iv). The union is countable and is infinite when it contains
an infinite member of the family. -/
theorem countable_union_of_countable {α ι : Type*} [Countable ι] (s : ι → Set α)
    (hc : ∀ i, (s i).Countable) (hi : ∃ i, (s i).Infinite) :
    (⋃ i, s i).Countable ∧ (⋃ i, s i).Infinite :=
  ⟨Set.countable_iUnion hc, by
    obtain ⟨i, h⟩ := hi
    exact h.mono (Set.subset_iUnion s i)⟩

theorem integers_and_rationals_countable : Nonempty (ℕ ≃ ℤ) ∧ Nonempty (ℕ ≃ ℚ) := by
  exact ⟨Cardinal.eq.mp (by simp [Cardinal.mk_eq_aleph0]),
    Cardinal.eq.mp (by simp [Cardinal.mk_eq_aleph0])⟩

/-! ## The quotient construction of the integers -/

def pairDifference (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

def differenceSetoid : Setoid (ℕ × ℕ) := Setoid.ker pairDifference

theorem pairs_related (a b c d : ℕ) :
    differenceSetoid.r (a, b) (c, d) ↔ a + d = b + c := by
  change (a : ℤ) - b = (c : ℤ) - d ↔ _
  omega

def PairInteger := Quotient differenceSetoid

def integerClass (a b : ℕ) : PairInteger := Quotient.mk differenceSetoid (a, b)

def toInteger : PairInteger → ℤ := Quotient.lift pairDifference (fun _ _ h => h)

@[simp] theorem toInteger_class (a b : ℕ) :
    toInteger (integerClass a b) = (a : ℤ) - (b : ℤ) := rfl

theorem toInteger_injective : Injective toInteger := by
  intro x y h
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound h

def fromInteger : ℤ → PairInteger
  | .ofNat n => integerClass n 0
  | .negSucc n => integerClass 0 (n + 1)

@[simp] theorem toInteger_fromInteger (z : ℤ) : toInteger (fromInteger z) = z := by
  cases z <;> simp [fromInteger, Int.negSucc_eq]

def pairIntegerEquiv : PairInteger ≃ ℤ where
  toFun := toInteger
  invFun := fromInteger
  left_inv _ := toInteger_injective (toInteger_fromInteger _)
  right_inv := toInteger_fromInteger

instance : CommRing PairInteger := pairIntegerEquiv.commRing

def pairIntegerRingEquiv : PairInteger ≃+* ℤ := pairIntegerEquiv.ringEquiv

theorem integerClass_eq_iff (a b c d : ℕ) :
    integerClass a b = integerClass c d ↔ a + d = b + c :=
  Quotient.eq.trans (pairs_related a b c d)

theorem integerClass_add (a b c d : ℕ) :
    integerClass a b + integerClass c d = integerClass (a + c) (b + d) := by
  apply pairIntegerRingEquiv.injective
  rw [map_add]
  change toInteger (integerClass a b) + toInteger (integerClass c d) =
    toInteger (integerClass (a + c) (b + d))
  simp only [toInteger_class, Nat.cast_add]
  ring

theorem integerClass_mul (a b c d : ℕ) :
    integerClass a b * integerClass c d = integerClass (a * c + b * d) (a * d + b * c) := by
  apply pairIntegerRingEquiv.injective
  rw [map_mul]
  change toInteger (integerClass a b) * toInteger (integerClass c d) =
    toInteger (integerClass (a * c + b * d) (a * d + b * c))
  simp only [toInteger_class, Nat.cast_add, Nat.cast_mul]
  ring

theorem integerClass_neg (a b : ℕ) : -integerClass a b = integerClass b a := by
  apply pairIntegerRingEquiv.injective
  rw [map_neg]
  change -toInteger (integerClass a b) = toInteger (integerClass b a)
  simp

theorem integerClass_natural (n : ℕ) : (n : PairInteger) = integerClass n 0 := by
  apply pairIntegerRingEquiv.injective
  rw [map_natCast]
  change (n : ℤ) = toInteger (integerClass n 0)
  simp

theorem integerClass_order (a b c d : ℕ) :
    toInteger (integerClass a b) ≤ toInteger (integerClass c d) ↔ a + d ≤ b + c := by
  simp only [toInteger_class]
  omega

/-- Proposition 5.41. -/
theorem integer_bounded_greatest (s : Set ℤ) (hs : s.Nonempty) (hb : BddAbove s) :
    ∃ m, IsGreatest s m :=
  Int.exists_greatest_of_bdd hb hs

theorem integer_bounded_least (s : Set ℤ) (hs : s.Nonempty) (hb : BddBelow s) :
    ∃ m, IsLeast s m :=
  Int.exists_least_of_bdd hb hs

/-- Proposition 5.42. -/
theorem integer_archimedean {a : ℤ} (ha : 0 < a) (b : ℤ) : ∃ n : ℕ, b < (n : ℤ) * a := by
  refine ⟨b.natAbs + 1, ?_⟩
  have hb : b < (b.natAbs : ℤ) + 1 := by omega
  rw [Nat.cast_add, Nat.cast_one]
  have hn : 0 ≤ (b.natAbs : ℤ) + 1 := by omega
  have ha1 : 1 ≤ a := by omega
  exact hb.trans_le (le_mul_of_one_le_right hn ha1)

/-! ## Division, ideals and factorization -/

theorem integerDivision (a b : ℤ) (hb : 0 < b) :
    ∃! qr : ℤ × ℤ, a = b * qr.1 + qr.2 ∧ 0 ≤ qr.2 ∧ qr.2 < b := by
  refine ⟨(a / b, a % b), ⟨(Int.mul_ediv_add_emod _ _).symm,
    Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩, ?_⟩
  rintro ⟨q, r⟩ ⟨he, hr, hrb⟩
  dsimp at he hr hrb ⊢
  have hmod : a % b = r := by
    rw [he, Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod,
      Int.emod_eq_of_lt hr hrb]
  have hq : a / b = q := by
    have h := Int.mul_ediv_add_emod a b
    rw [hmod] at h
    exact mul_left_cancel₀ hb.ne' (add_right_cancel (h.trans he))
  exact Prod.ext hq.symm hmod.symm

theorem bezout (a b : ℤ) : ∃ x y : ℤ, (Int.gcd a b : ℤ) = a * x + b * y :=
  ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩

theorem gcd_characterization (a b : ℤ) :
    (Int.gcd a b : ℤ) ∣ a ∧ (Int.gcd a b : ℤ) ∣ b ∧
      ∀ c : ℤ, c ∣ a → c ∣ b → c ∣ (Int.gcd a b : ℤ) :=
  ⟨Int.gcd_dvd_left a b, Int.gcd_dvd_right a b, fun _ => Int.dvd_coe_gcd⟩

theorem lcm_characterization (a b : ℤ) :
    a ∣ (Int.lcm a b : ℤ) ∧ b ∣ (Int.lcm a b : ℤ) ∧
      ∀ c : ℤ, a ∣ c → b ∣ c → (Int.lcm a b : ℤ) ∣ c :=
  ⟨Int.dvd_lcm_left a b, Int.dvd_lcm_right a b, fun _ => Int.coe_lcm_dvd⟩

theorem integer_ideal_is_principal (I : Ideal ℤ) : ∃ d : ℤ, I = Ideal.span {d} := by
  exact ⟨Submodule.IsPrincipal.generator I, (Ideal.span_singleton_generator I).symm⟩

/-- Theorem 5.45. An intersection of ideals of multiples is generated by the lcm. -/
theorem lcm_ideal (a b : ℤ) :
    Ideal.span ({a} : Set ℤ) ⊓ Ideal.span {b} = Ideal.span {(Int.lcm a b : ℤ)} := by
  ext z
  simp only [Ideal.mem_inf, Ideal.mem_span_singleton, Int.coe_lcm_dvd_iff]

/-- Theorem 5.46. A sum of ideals of multiples is generated by the gcd. -/
theorem gcd_ideal (a b : ℤ) :
    Ideal.span ({a} : Set ℤ) ⊔ Ideal.span {b} = Ideal.span {(Int.gcd a b : ℤ)} := by
  apply le_antisymm
  · apply sup_le
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact Int.gcd_dvd_left a b
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact Int.gcd_dvd_right a b
  · rw [Ideal.span_singleton_le_iff_mem]
    rw [Int.gcd_eq_gcd_ab]
    exact Submodule.mem_sup.mpr
      ⟨a * Int.gcdA a b, Ideal.mem_span_singleton.mpr ⟨_, rfl⟩,
        b * Int.gcdB a b, Ideal.mem_span_singleton.mpr ⟨_, rfl⟩, rfl⟩

theorem euclidean_step (a b : ℕ) : a.gcd b = b.gcd (a % b) :=
  (Nat.gcd_comm a b).trans ((Nat.gcd_rec b a).trans (Nat.gcd_comm _ _))

/-- Example 5.48. -/
theorem euclidean_example : (4704 : ℕ).gcd 903 = 21 := by decide

/-- Theorem 5.52. -/
theorem gauss_lemma {a b c : ℕ} (h : a.Coprime b) (hd : a ∣ b*c) : a ∣ c :=
  h.dvd_of_dvd_mul_left hd

/-- Theorem 5.51, Bézout's identity for relatively prime integers. -/
theorem bezout_coprime (a b : ℤ) :
    Int.gcd a b = 1 ↔ ∃ u v : ℤ, a * u + b * v = 1 := by
  constructor
  · intro h
    exact ⟨Int.gcdA a b, Int.gcdB a b, by simpa only [h, Nat.cast_one] using (Int.gcd_eq_gcd_ab a b).symm⟩
  · rintro ⟨u, v, huv⟩
    have ha : (Int.gcd a b : ℤ) ∣ a * u := dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) u
    have hb : (Int.gcd a b : ℤ) ∣ b * v := dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) v
    have h := dvd_add ha hb
    rw [huv] at h
    exact Nat.dvd_one.mp (by exact_mod_cast h)

/-- Theorem 5.52, Gauss's divisibility lemma. -/
theorem gauss_integer {a b c : ℤ} (hab : Int.gcd a b = 1) (h : a ∣ b * c) : a ∣ c :=
  Int.dvd_of_dvd_mul_right_of_gcd_one h hab

/-- Exercise 5.55. -/
theorem integer_linear_example (x y : ℤ) :
    -5*x + 3*y = 1 ↔ ∃ k : ℤ, x = 1 + 3*k ∧ y = 2 + 5*k := by
  constructor
  · intro h
    refine ⟨(x - 1) / 3, ?_, ?_⟩ <;> omega
  · rintro ⟨k, rfl, rfl⟩
    ring

theorem prime_divides_product {p a b : ℕ} (hp : p.Prime) :
    p ∣ a * b ↔ p ∣ a ∨ p ∣ b := hp.dvd_mul

theorem natural_prime_factorization {n : ℕ} (hn : n ≠ 0) :
    ∃ l : List ℕ, l.prod = n ∧ (∀ p ∈ l, p.Prime) ∧
      ∀ m : List ℕ, m.prod = n → (∀ p ∈ m, p.Prime) → m.Perm l :=
  ⟨n.primeFactorsList, Nat.prod_primeFactorsList hn, fun _ h => Nat.prime_of_mem_primeFactorsList h,
    fun _ h hp => Nat.primeFactorsList_unique h hp⟩

/-- The cardinal definition of finiteness used in the chapter's comments. -/
theorem finite_iff_cardinal_add_one (α : Type*) :
    Finite α ↔ Cardinal.mk α + 1 ≠ Cardinal.mk α := by
  constructor
  · intro hf
    letI := hf
    letI := Fintype.ofFinite α
    rw [Cardinal.mk_fintype]
    intro h
    have hc : ((Fintype.card α + 1 : ℕ) : Cardinal) = (Fintype.card α : Cardinal) := by
      simpa only [Nat.cast_add, Nat.cast_one] using h
    exact (Nat.succ_ne_self _) (by exact_mod_cast hc)
  · intro h
    cases finite_or_infinite α with
    | inl hf => exact hf
    | inr hi =>
      letI := hi
      exact (h Cardinal.mk_add_one_eq).elim

/-! ## Proposed exercises -/

/-- Exercise 1. The shift by one sends the new operation to multiplication. -/
def star (a b : ℕ) : ℕ := a + b + a * b

def starPower (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => star (starPower a n) a

theorem exercise01_laws (a b c : ℕ) :
    star a b = star b a ∧ star (star a b) c = star a (star b c) ∧
      star 0 a = a ∧ star a 0 = a ∧ ((∃ x, star a x = 0) ↔ a = 0) := by
  refine ⟨by unfold star; ring, by unfold star; ring, by simp [star], by simp [star], ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    unfold star at hx
    omega
  · rintro rfl
    exact ⟨0, rfl⟩

theorem exercise01_powers (a n : ℕ) :
    starPower a 2 = a^2 + 2*a ∧ starPower a 3 = a^3 + 3*a^2 + 3*a ∧
      starPower a 4 = a^4 + 4*a^3 + 6*a^2 + 4*a ∧
      starPower a (n + 1) = (a + 1) * starPower a n + a := by
  simp only [starPower, star]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem starPower_shift (a n : ℕ) : starPower a n + 1 = (a + 1)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [starPower, pow_succ, ← ih]
    unfold star
    ring

/-- Exercise 1(c), including the exponent zero. -/
theorem exercise01_add (a m n : ℕ) : star (starPower a m) (starPower a n) = starPower a (m + n) := by
  apply Nat.add_right_cancel (m := 1)
  rw [starPower_shift, pow_add, ← starPower_shift, ← starPower_shift]
  unfold star
  ring

theorem exercise01_zero_unique (a z : ℕ) (h : star z (starPower a 1) = starPower a 1) : z = 0 := by
  unfold star at h
  omega

private theorem sum_first_mul_two (n : ℕ) :
    2 * (∑ k ∈ range n, (k + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-- Exercise 2. -/
theorem exercise02 (n : ℕ) : (∑ k ∈ range n, (k + 1)) = n * (n + 1) / 2 := by
  rw [← sum_first_mul_two, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- Exercise 3. -/
theorem exercise03 (n : ℕ) : (∑ k ∈ range n, (2*k + 1)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- Exercise 4, with the summands indexed as `4*k+1`. -/
theorem exercise04 (n : ℕ) : (∑ k ∈ range n, (4*k + 1)) = n*(2*n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    cases n with
    | zero => decide
    | succ n =>
      rw [show 2 * (n + 1) - 1 = 2*n + 1 by omega,
        show 2 * (n + 1 + 1) - 1 = 2*n + 3 by omega]
      ring

private theorem sum_squares_mul_six (n : ℕ) :
    6 * (∑ k ∈ range n, (k + 1)^2) = n*(n + 1)*(2*n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-- Exercise 5. -/
theorem exercise05 (n : ℕ) :
    (∑ k ∈ range n, (k + 1)^2) = n*(n + 1)*(2*n + 1)/6 := by
  rw [← sum_squares_mul_six, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 6)]

/-- Exercise 6. -/
theorem exercise06 (n : ℕ) :
    (∑ k ∈ range n, (k + 1)^3) = (∑ k ∈ range n, (k + 1))^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    have h := sum_first_mul_two n
    let s := ∑ k ∈ range n, (k + 1)
    change s^2 + (n+1)^3 = (s+(n+1))^2
    change 2*s = n*(n+1) at h
    have hm := congrArg (fun z : ℕ => z*(n+1)) h
    nlinarith only [hm]

/-- Exercise 7. -/
theorem exercise07 (n : ℕ) : (∑ k ∈ range (n + 1), 2^k) = 2^(n + 1) - 1 := by
  have h : ∀ j : ℕ, (∑ k ∈ range j, 2^k) + 1 = 2^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, add_right_comm, ih, pow_succ]
      omega
  exact Nat.eq_sub_of_add_eq (h (n+1))

/-- Exercise 8. -/
theorem exercise08 (n : ℕ) : (∑ k ∈ range n, (k+1)*(k+1).factorial) = (n+1).factorial - 1 := by
  have h : ∀ j : ℕ, (∑ k ∈ range j, (k+1)*(k+1).factorial) + 1 = (j+1).factorial := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, add_right_comm, ih, Nat.factorial_succ (j+1)]
      ring
  exact Nat.eq_sub_of_add_eq (h n)

/-- Exercise 9, decomposing subsets by membership of one distinguished point. -/
theorem exercise09 {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m - 1) :
    (m-1).choose (n-1) + (m-1).choose n = m.choose n := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  exact (Nat.choose_succ_succ m n).symm

/-- At a distinguished element, split subsets according to whether they contain it. -/
theorem exercise09_partition {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α) (ha : a ∉ s) (n : ℕ) :
    (insert a s).powersetCard (n + 1) =
      s.powersetCard (n + 1) ∪ (s.powersetCard n).image (insert a) := by
  ext t
  constructor
  · intro ht
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
    by_cases hat : a ∈ t
    · have he : t.erase a ⊆ s := by
        intro x hx
        obtain ⟨hne, hxt⟩ := mem_erase.mp hx
        exact (mem_insert.mp (hs hxt)).resolve_left hne
      have hn : (t.erase a).card = n := by
        have h := card_erase_add_one hat
        omega
      exact mem_union_right _ (mem_image.mpr ⟨_, mem_powersetCard.mpr ⟨he, hn⟩, insert_erase hat⟩)
    · have hs' : t ⊆ s := by
        intro x hx
        rcases mem_insert.mp (hs hx) with rfl | hm
        · exact (hat hx).elim
        · exact hm
      exact mem_union_left _ (mem_powersetCard.mpr ⟨hs', hc⟩)
  · intro ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨hs, hc⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨hs.trans (subset_insert a s), hc⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
      exact mem_powersetCard.mpr ⟨insert_subset_insert a hs,
        (card_insert_of_notMem fun h => ha (hs h)).trans (congrArg (· + 1) hc)⟩

/-! ### Surjection counts -/

private theorem card_surjections (m n : ℕ) :
    (Fintype.card { f : Fin m → Fin n // Function.Surjective f } : ℤ) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ t.card * ((n - t.card : ℕ) : ℤ) ^ m := by
  classical
  let avoid (y : Fin n) : Finset (Fin m → Fin n) := Finset.univ.filter (fun f => ∀ x, f x ≠ y)
  have hsurj : ∀ f, f ∈ (Finset.univ : Finset (Fin n)).inf (fun i => (avoid i)ᶜ) ↔ Function.Surjective f := by
    intro f
    simp only [Finset.mem_inf, Finset.mem_univ, true_implies, Finset.mem_compl, avoid,
      Finset.mem_filter, true_and, not_forall, not_not, Function.Surjective]
  have havoid (t : Finset (Fin n)) : (t.inf avoid).card = (n - t.card) ^ m := by
    let e : ↥(t.inf avoid) ≃ (Fin m → ↥(tᶜ)) :=
      { toFun := fun f x => ⟨f.val x, by
          rw [Finset.mem_compl]
          intro hx
          have h := (Finset.mem_inf.mp f.property) (f.val x) hx
          exact (Finset.mem_filter.mp h).2 x rfl⟩
        invFun := fun f => ⟨fun x => (f x).val, by
          apply Finset.mem_inf.mpr
          intro y hy
          simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x he
          exact Finset.mem_compl.mp (f x).property (he.symm ▸ hy)⟩
        left_inv := by intro f; rfl
        right_inv := by intro f; rfl }
    simpa [Fintype.card_fun] using Fintype.card_congr e
  calc
    _ = (((Finset.univ : Finset (Fin n)).inf (fun i => (avoid i)ᶜ)).card : ℤ) :=
      congrArg (fun k : ℕ => (k : ℤ)) (Fintype.card_of_subtype _ hsurj)
    _ = _ := by rw [Finset.inclusion_exclusion_card_inf_compl]; simp_rw [havoid, Nat.cast_pow]

private theorem card_surjections_range (m n : ℕ) :
    (Fintype.card { f : Fin m → Fin n // Function.Surjective f } : ℤ) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • ((-1 : ℤ)^k * ((n-k : ℕ) : ℤ)^m) := by
  rw [card_surjections]
  simpa only [Fintype.card_fin, Finset.card_univ] using
    (Finset.sum_powerset_apply_card (fun k => (-1 : ℤ)^k * ((n-k : ℕ) : ℤ)^m)
      (x := (Finset.univ : Finset (Fin n))))

theorem exercise10 (m : ℕ) :
    Fintype.card {f : Fin m → Fin 2 // Function.Surjective f} = 2^m - 2 := by
  have h := card_surjections_range m 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  cases m with
  | zero => exact_mod_cast (show (Fintype.card {f : Fin 0 → Fin 2 // Function.Surjective f} : ℤ) = 0 by norm_num at h ⊢)
  | succ m =>
    norm_num [pow_succ] at h
    have hpos : 2 ≤ (2 : ℕ) ^ (m + 1) := by
      rw [pow_succ]
      have := pow_pos (by decide : 0 < (2 : ℕ)) m
      omega
    rw [← Int.natCast_inj, Nat.cast_sub hpos]
    push_cast
    simpa [pow_succ] using h

theorem exercise11 :
    Fintype.card {f : Fin 8 → Fin 7 // Function.Surjective f} = 141120 := by
  have h := card_surjections_range 8 7
  have hval : ∑ k ∈ Finset.range (7 + 1), (7 : ℕ).choose k • ((-1 : ℤ)^k * ((7-k : ℕ) : ℤ)^8) = 141120 := by decide
  rw [hval] at h
  exact_mod_cast h

/-! ### Finite counting examples -/

/-- Exercise 12(a), positions on the podium are distinct and ordered. -/
theorem exercise12_riders : Fintype.card (Fin 3 ↪ Fin 9) = 504 := by
  rw [Fintype.card_embedding_eq]
  decide

/-- Team sizes in the order A, B, C, D, E. -/
def teamSize : Fin 5 → ℕ := ![3, 2, 1, 1, 2]

def teamPodiums : Finset (Fin 5 × Fin 5 × Fin 5) :=
  univ.filter fun p => ∀ t, ([p.1, p.2.1, p.2.2].count t) ≤ teamSize t

/-- Exercise 12(b). Each team must have enough distinct riders for its positions. -/
theorem exercise12_teams : teamPodiums.card = 97 := by decide

/-- Four-digit decimal numbers are represented by their inclusive numeric interval. -/
def fourDigitNumbers : Finset ℕ := Ioc 999 9999

theorem fourDigitMultiples (p : ℕ) :
    (fourDigitNumbers.filter fun x => p ∣ x).card = 9999 / p - 999 / p := by
  let low := (Ioc 0 999).filter fun x => p ∣ x
  let high := fourDigitNumbers.filter fun x => p ∣ x
  have hunion : low ∪ high = (Ioc 0 9999).filter fun x => p ∣ x := by
    ext x
    simp only [low, high, fourDigitNumbers, mem_union, mem_filter, mem_Ioc]
    omega
  have hdisj : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro x
    simp only [low, high, fourDigitNumbers, mem_filter, mem_Ioc]
    omega
  have heq := Finset.card_union_of_disjoint hdisj
  rw [hunion, Nat.Ioc_filter_dvd_card_eq_div] at heq
  have hlo : low.card = 999 / p := Nat.Ioc_filter_dvd_card_eq_div _ _
  change high.card = 9999 / p - 999 / p
  omega

/-- Exercise 13. -/
theorem exercise13 :
    fourDigitNumbers.card = 9000 ∧
      (fourDigitNumbers.filter fun x => 5 ∣ x).card = 1800 ∧
      (fourDigitNumbers.filter fun x => 2 ∣ x).card = 4500 ∧
      (fourDigitNumbers.filter fun x => 10 ∣ x).card = 900 ∧
      (fourDigitNumbers.filter fun x => 2 ∣ x ∨ 5 ∣ x).card = 5400 := by
  have h5 := fourDigitMultiples 5
  have h2 := fourDigitMultiples 2
  have h10 := fourDigitMultiples 10
  norm_num at h5 h2 h10
  refine ⟨by simp [fourDigitNumbers], h5, h2, h10, ?_⟩
  let evenNumbers := fourDigitNumbers.filter fun x => 2 ∣ x
  let multiplesOfFive := fourDigitNumbers.filter fun x => 5 ∣ x
  have hu : evenNumbers ∪ multiplesOfFive = fourDigitNumbers.filter fun x => 2 ∣ x ∨ 5 ∣ x := by
    ext x
    simp only [evenNumbers, multiplesOfFive, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, h₂⟩ | ⟨hx, h₅⟩)
      · exact ⟨hx, Or.inl h₂⟩
      · exact ⟨hx, Or.inr h₅⟩
    · rintro ⟨hx, h₂ | h₅⟩
      · exact Or.inl ⟨hx, h₂⟩
      · exact Or.inr ⟨hx, h₅⟩
  have hi : evenNumbers ∩ multiplesOfFive = fourDigitNumbers.filter fun x => 10 ∣ x := by
    ext x
    simp only [evenNumbers, multiplesOfFive, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hx, h₂⟩, _, h₅⟩
      exact ⟨hx, (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h₂ h₅⟩
    · rintro ⟨hx, hd⟩
      exact ⟨⟨hx, (by decide : 2 ∣ 10).trans hd⟩, hx, (by decide : 5 ∣ 10).trans hd⟩
  rw [← hu]
  have h := Finset.card_union_add_card_inter evenNumbers multiplesOfFive
  rw [hi] at h
  change (evenNumbers ∪ multiplesOfFive).card +
    (fourDigitNumbers.filter fun x => 10 ∣ x).card =
    (fourDigitNumbers.filter fun x => 2 ∣ x).card +
    (fourDigitNumbers.filter fun x => 5 ∣ x).card at h
  omega

/-! ### Exercise 14. Unordered hands from a Spanish deck -/

abbrev Rank := Fin 10

abbrev Suit := Fin 4

abbrev Card := Rank × Suit

/-- Describing a hand by the suit set at each rank is lossless. -/
def handSuits : Finset Card ≃ (Rank → Finset Suit) where
  toFun h r := univ.filter (fun s => (r,s) ∈ h)
  invFun f := univ.filter (fun c : Card => c.2 ∈ f c.1)
  left_inv h := by
    ext c
    rcases c with ⟨r,s⟩
    simp
  right_inv f := by
    funext r
    ext s
    simp

/-- Exercise 14(a). -/
theorem exercise14_all : Fintype.card {h : Finset Card // h.card = 5} = 658008 := by
  rw [Fintype.card_finset_len]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 5 ≤ 10 * 4)]
  decide

abbrev PairRankSet := ↥((univ : Finset (Fin 10)).powersetCard 2)
abbrev PairSuitSet := ↥((univ : Finset (Fin 4)).powersetCard 2)

abbrev TwoPairChoices :=
  Σ p : PairRankSet, (↥p.val → PairSuitSet) × (↥(p.valᶜ) × Fin 4)

/-- Each rank records its set of suits, so the representation has no card ordering. -/
def twoPairHand (c : TwoPairChoices) (r : Fin 10) : Finset (Fin 4) :=
  if h : r ∈ c.1.val then (c.2.1 ⟨r, h⟩).val
  else if r = c.2.2.1.val then {c.2.2.2} else ∅

private theorem twoPairHand_rankCard (c : TwoPairChoices) (r : Fin 10) :
    (twoPairHand c r).card = if r ∈ c.1.val then 2 else if r = c.2.2.1.val then 1 else 0 := by
  unfold twoPairHand
  split_ifs with hr hk
  · exact (mem_powersetCard.mp (c.2.1 ⟨r, hr⟩).property).2
  · simp
  · simp

private theorem twoPairHand_kicker_not_mem (c : TwoPairChoices) :
    c.2.2.1.val ∉ c.1.val :=
  mem_compl.mp c.2.2.1.property

private theorem twoPairHand_pair_iff (c : TwoPairChoices) (r : Fin 10) :
    (twoPairHand c r).card = 2 ↔ r ∈ c.1.val := by
  rw [twoPairHand_rankCard]
  split_ifs <;> simp_all

private theorem twoPairHand_kicker_iff (c : TwoPairChoices) (r : Fin 10) :
    (twoPairHand c r).card = 1 ↔ r = c.2.2.1.val := by
  rw [twoPairHand_rankCard]
  have h := twoPairHand_kicker_not_mem c
  split_ifs with hr hk <;> simp_all
  exact fun he => h (he ▸ hr)

theorem twoPairHand_injective : Injective twoPairHand := by
  rintro ⟨p, f, k, w⟩ ⟨q, g, j, z⟩ h
  have hpq : p = q := by
    apply Subtype.ext
    ext r
    exact (twoPairHand_pair_iff ⟨p, f, k, w⟩ r).symm.trans
      ((congrArg (fun v => (v r).card) h) ▸ twoPairHand_pair_iff ⟨q, g, j, z⟩ r)
  subst q
  have hkj : k = j := by
    apply Subtype.ext
    apply (twoPairHand_kicker_iff ⟨p, g, j, z⟩ k.val).mp
    rw [← h]
    exact (twoPairHand_kicker_iff ⟨p, f, k, w⟩ k.val).mpr rfl
  subst j
  have hfg : f = g := by
    funext r
    apply Subtype.ext
    simpa only [twoPairHand, dif_pos r.property] using congrFun h r.val
  subst g
  have hwz : w = z := by
    have hn : k.val ∉ p.val := mem_compl.mp k.property
    have hw := congrFun h k.val
    simpa [twoPairHand, hn, Finset.singleton_inj] using hw
  subst z
  rfl

/-- Precisely two ranks have two cards, one other rank has one, and all others are absent. -/
def IsTwoPairHand (h : Fin 10 → Finset (Fin 4)) : Prop :=
  ∃ p : Finset (Fin 10), p.card = 2 ∧
    ∃ k : Fin 10, k ∉ p ∧ (h k).card = 1 ∧
      (∀ r ∈ p, (h r).card = 2) ∧ ∀ r ∉ p, r ≠ k → h r = ∅

theorem twoPairHand_range_iff (h : Fin 10 → Finset (Fin 4)) :
    h ∈ Set.range twoPairHand ↔ IsTwoPairHand h := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c.1.val, (mem_powersetCard.mp c.1.property).2, c.2.2.1.val,
      twoPairHand_kicker_not_mem c, (twoPairHand_kicker_iff c _).mpr rfl,
      fun r hr => (twoPairHand_pair_iff c r).mpr hr, ?_⟩
    intro r hr hk
    simp [twoPairHand, hr, hk]
  · rintro ⟨p, hp, k, hk, h1, h2, h0⟩
    obtain ⟨w, hw⟩ := card_eq_one.mp h1
    let pp : PairRankSet := ⟨p, mem_powersetCard.mpr ⟨subset_univ _, hp⟩⟩
    let f : ↥pp.val → PairSuitSet := fun r =>
      ⟨h r, mem_powersetCard.mpr ⟨subset_univ _, h2 r r.property⟩⟩
    let kk : ↥(pp.valᶜ) := ⟨k, mem_compl.mpr hk⟩
    refine ⟨⟨pp, f, kk, w⟩, ?_⟩
    funext r
    change (if hr : r ∈ p then (f ⟨r, hr⟩).val else if r = k then {w} else ∅) = h r
    split_ifs with hr hk'
    · rfl
    · exact hk'.symm ▸ hw.symm
    · exact (h0 r hr hk').symm

theorem exercise14_two_pairs :
    Nat.card {h : Fin 10 → Finset (Fin 4) // IsTwoPairHand h} = 51840 := by
  let e : TwoPairChoices ≃ {h : Fin 10 → Finset (Fin 4) // IsTwoPairHand h} :=
    Equiv.ofBijective (fun c => ⟨twoPairHand c, (twoPairHand_range_iff _).mp ⟨c, rfl⟩⟩)
      ⟨fun _ _ he => twoPairHand_injective (congrArg Subtype.val he), by
        rintro ⟨h, hh⟩
        obtain ⟨c, rfl⟩ := (twoPairHand_range_iff _).mpr hh
        exact ⟨c, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hcard (p : PairRankSet) : Fintype.card
      ((↥p.val → PairSuitSet) × (↥(p.valᶜ) × Fin 4)) = 1152 := by
    have hp := (mem_powersetCard.mp p.property).2
    simp [Fintype.card_prod, Fintype.card_coe, card_powersetCard, hp]
    decide
  simp_rw [hcard]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp [card_powersetCard]
  decide

/-- A configuration for two distinct ranks, each bearing a specified number of suits. -/
abbrev TwoRanks (a b : ℕ) :=
  {rs : Rank × Rank // rs.1 ≠ rs.2} × {s : Finset Suit // s.card = a} ×
    {s : Finset Suit // s.card = b}

def twoRankSuits {a b : ℕ} (x : TwoRanks a b) (r : Rank) : Finset Suit :=
  if r = x.1.1.1 then x.2.1.1 else if r = x.1.1.2 then x.2.2.1 else ∅

theorem twoRankSuits_first {a b : ℕ} (ha : a ≠ 0) (hab : a ≠ b) (x : TwoRanks a b)
    (r : Rank) : (twoRankSuits x r).card = a ↔ r = x.1.1.1 := by
  by_cases h₁ : r = x.1.1.1
  · simp [twoRankSuits, h₁, x.2.1.2]
  · by_cases h₂ : r = x.1.1.2
    · subst r
      simp [twoRankSuits, x.1.2.symm, x.2.2.2, hab.symm]
    · simp [twoRankSuits, h₁, h₂, ha.symm]

theorem twoRankSuits_second {a b : ℕ} (hb : b ≠ 0) (hab : a ≠ b) (x : TwoRanks a b)
    (r : Rank) : (twoRankSuits x r).card = b ↔ r = x.1.1.2 := by
  by_cases h₁ : r = x.1.1.1
  · subst r
    simp [twoRankSuits, x.1.2, x.2.1.2, hab]
  · by_cases h₂ : r = x.1.1.2
    · subst r
      simp [twoRankSuits, x.1.2.symm, x.2.2.2]
    · simp [twoRankSuits, h₁, h₂, hb.symm]

theorem twoRankSuits_injective {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Injective (twoRankSuits (a := a) (b := b)) := by
  intro x y h
  have h₁ : x.1.1.1 = y.1.1.1 := (twoRankSuits_first ha hab y _).mp
    (h ▸ (twoRankSuits_first ha hab x _).mpr rfl)
  have h₂ : x.1.1.2 = y.1.1.2 := (twoRankSuits_second hb hab y _).mp
    (h ▸ (twoRankSuits_second hb hab x _).mpr rfl)
  apply Prod.ext (Subtype.ext (Prod.ext h₁ h₂))
  apply Prod.ext <;> apply Subtype.ext
  · have hh := congrFun h x.1.1.1
    simpa [twoRankSuits, h₁] using hh
  · have hh := congrFun h x.1.1.2
    rw [twoRankSuits, if_neg x.1.2.symm, if_pos rfl, twoRankSuits, h₂,
      if_neg y.1.2.symm, if_pos rfl] at hh
    exact hh

/-- Exactly the two indicated ranks appear, with the required multiplicities. -/
theorem twoRankSuits_range_iff {a b : ℕ} (f : Rank → Finset Suit) :
    f ∈ Set.range (twoRankSuits (a := a) (b := b)) ↔
      ∃ r s : Rank, r ≠ s ∧ (f r).card = a ∧ (f s).card = b ∧
        ∀ t, t ≠ r → t ≠ s → f t = ∅ := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1.1.1, x.1.1.2, x.1.2, by simp [twoRankSuits, x.2.1.2],
      by simp [twoRankSuits, x.1.2.symm, x.2.2.2], fun _ hr hs => by simp [twoRankSuits, hr, hs]⟩
  · rintro ⟨r, s, h, hr, hs, hout⟩
    refine ⟨(⟨(r,s), h⟩, ⟨f r, hr⟩, ⟨f s, hs⟩), ?_⟩
    funext t
    by_cases h₁ : t = r
    · subst t
      simp [twoRankSuits]
    · by_cases h₂ : t = s
      · subst t
        simp [twoRankSuits, h₁]
      · simp [twoRankSuits, h₁, h₂, hout t h₁ h₂]

private theorem distinct_rank_count : Fintype.card {rs : Rank × Rank // rs.1 ≠ rs.2} = 90 := by
  decide

private theorem twoRankSuits_count {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Nat.card (Set.range (twoRankSuits (a := a) (b := b))) =
      90 * (4 : ℕ).choose a * (4 : ℕ).choose b := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (twoRankSuits_injective ha hb hab))]
  simp only [Nat.card_eq_fintype_card, TwoRanks, Fintype.card_prod, Fintype.card_finset_len,
    Fintype.card_fin, distinct_rank_count]
  ring

/-- Exercise 14(c), in the rank-by-suit representation. -/
theorem exercise14_full_house :
    Nat.card (Set.range (twoRankSuits (a := 2) (b := 3))) = 2160 := by
  rw [twoRankSuits_count (by decide) (by decide) (by decide)]
  decide

theorem exercise14_four_of_a_kind :
    Nat.card (Set.range (twoRankSuits (a := 4) (b := 1))) = 360 := by
  rw [twoRankSuits_count (by decide) (by decide) (by decide)]
  decide

/-- A four-digit natural number is a member of the interval used in Exercise 13. -/
theorem mem_fourDigitNumbers {n : ℕ} :
    n ∈ fourDigitNumbers ↔ 1000 ≤ n ∧ n < 10000 := by
  simp only [fourDigitNumbers, mem_Ioc]
  omega

/-- The counts from Exercise 14(b–d) as subtypes of unordered sets of cards. -/
theorem exercise14_pattern_counts :
    Nat.card {h : Finset Card // IsTwoPairHand (handSuits h)} = 51840 ∧
      Nat.card {h : Finset Card // handSuits h ∈ Set.range (twoRankSuits (a := 2) (b := 3))} = 2160 ∧
      Nat.card {h : Finset Card // handSuits h ∈ Set.range (twoRankSuits (a := 4) (b := 1))} = 360 :=
  ⟨(Nat.card_congr (Equiv.subtypeEquiv handSuits fun _ => Iff.rfl)).trans exercise14_two_pairs,
    (Nat.card_congr (Equiv.subtypeEquiv handSuits fun _ => Iff.rfl)).trans exercise14_full_house,
    (Nat.card_congr (Equiv.subtypeEquiv handSuits fun _ => Iff.rfl)).trans exercise14_four_of_a_kind⟩

/-! ### Countability and infinite subsets -/

/-- Exercise 15. Here countably infinite means equivalent to the natural numbers. -/
theorem exercise15 (s : Set ℕ) (h : ¬ BddAbove s) : Nonempty (ℕ ≃ s) := by
  have hinf : s.Infinite := fun hs => h hs.bddAbove
  letI := hinf.to_subtype
  exact Cardinal.eq.mp (by simp [Cardinal.mk_eq_aleph0])

/-- Exercise 16. For finite types the power set is finite. For infinite types Cantor's
inequality and the lower bound by aleph zero exclude a countably infinite power set. -/
theorem exercise16 (X : Type u) : ¬ Nonempty (Set X ≃ ℕ) := by
  rintro ⟨e⟩
  have h : Cardinal.mk (Set X) = Cardinal.aleph0 := by
    simpa using Cardinal.mk_congr (e.trans (Equiv.ulift.symm : ℕ ≃ ULift.{u} ℕ))
  cases finite_or_infinite X with
  | inl hf =>
    letI := hf
    exact (Cardinal.mk_lt_aleph0_iff.mpr (inferInstance : Finite (Set X))).ne h
  | inr hi =>
    letI := hi
    have hl := Cardinal.aleph0_le_mk X
    have hc : Cardinal.mk X < Cardinal.mk (Set X) := by
      rw [Cardinal.mk_set]
      exact Cardinal.cantor _
    exact (not_lt_of_ge (h ▸ hl)) hc

/-- Exercise 17. An injection cannot eventually move every index strictly downward. -/
theorem exercise17 (f : ℕ → ℕ) (hf : Injective f) : Set.Infinite {n | n ≤ f n} := by
  intro h
  obtain ⟨N, hN⟩ := h.bddAbove
  obtain ⟨M, hM⟩ := ((Set.finite_lt_nat (N + 1)).image f).bddAbove
  let B := max N M + 1
  have hb : ∀ k ≤ B, f k < B := by
    intro k hk
    by_cases hkn : k ≤ N
    · have hh : f k ≤ M := hM ⟨k, by simpa using hkn, rfl⟩
      exact lt_of_le_of_lt hh (Nat.lt_succ_of_le (le_max_right N M))
    · have hlt : f k < k := lt_of_not_ge fun hc => hkn (hN hc)
      exact hlt.trans_le hk
  let g : Fin (B + 1) → Fin B := fun k => ⟨f k, hb k (by omega)⟩
  have hg : Injective g := fun a b he => Fin.ext (hf (congrArg Fin.val he))
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin] at hc
  omega

private theorem exists_mem_ge {s : Set ℕ} (hs : s.Infinite) (n : ℕ) : ∃ m, m ∈ s ∧ n ≤ m := by
  by_contra! h
  exact hs ((Set.finite_lt_nat n).subset fun m hm => h m hm)

/-- The least member of an infinite subset at or above a given index. -/
noncomputable def roundUp {s : Set ℕ} (hs : s.Infinite) (n : ℕ) : ℕ :=
  @Nat.find (fun m => m ∈ s ∧ n ≤ m) (Classical.decPred _) (exists_mem_ge hs n)

theorem roundUp_spec {s : Set ℕ} (hs : s.Infinite) (n : ℕ) :
    roundUp hs n ∈ s ∧ n ≤ roundUp hs n := by
  exact @Nat.find_spec _ (Classical.decPred _) (exists_mem_ge hs n)

theorem roundUp_min {s : Set ℕ} (hs : s.Infinite) {n m : ℕ} (hm : m ∈ s) (hn : n ≤ m) :
    roundUp hs n ≤ m := by
  exact @Nat.find_min' _ (Classical.decPred _) (exists_mem_ge hs n) m ⟨hm, hn⟩

/-- Exercise 18. Rounding up is a monotone, extensive and idempotent map. -/
theorem exercise18 {s : Set ℕ} (hs : s.Infinite) :
    Monotone (roundUp hs) ∧ (∀ n, n ≤ roundUp hs n) ∧
      s = {n | n = roundUp hs n} ∧ ∀ n, roundUp hs (roundUp hs n) = roundUp hs n := by
  have fixed : ∀ n ∈ s, roundUp hs n = n := fun n hn =>
    le_antisymm (roundUp_min hs hn le_rfl) (roundUp_spec hs n).2
  refine ⟨fun n m h => roundUp_min hs (roundUp_spec hs m).1 (h.trans (roundUp_spec hs m).2),
    fun n => (roundUp_spec hs n).2, ?_, fun n => fixed _ (roundUp_spec hs n).1⟩
  ext n
  change n ∈ s ↔ n = roundUp hs n
  exact ⟨fun hn => (fixed n hn).symm, fun h => h.symm ▸ (roundUp_spec hs n).1⟩

/-! ### Integer arithmetic exercises -/

theorem exercise19a (x : ℝ) : x - 1 + |x - 1| = if x ≤ 1 then 0 else 2*x-2 := by
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring

theorem exercise19b (x : ℝ) : x - |x - 1| = if x ≤ 1 then 2*x-1 else 1 := by
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring

theorem exercise19c (x : ℝ) :
    |x+1| + |x+2| + |x+3| =
      if x ≤ -3 then -3*x-6 else if x ≤ -2 then -x else if x ≤ -1 then x+4 else 3*x+6 := by
  split_ifs with h₃ h₂ h₁
  · rw [abs_of_nonpos (show x+1 ≤ 0 by linarith), abs_of_nonpos (show x+2 ≤ 0 by linarith),
      abs_of_nonpos (show x+3 ≤ 0 by linarith)]
    ring
  · rw [abs_of_nonpos (show x+1 ≤ 0 by linarith), abs_of_nonpos (show x+2 ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ x+3 by linarith)]
    ring
  · rw [abs_of_nonpos (show x+1 ≤ 0 by linarith), abs_of_nonneg (show 0 ≤ x+2 by linarith),
      abs_of_nonneg (show 0 ≤ x+3 by linarith)]
    ring
  · rw [abs_of_nonneg (show 0 ≤ x+1 by linarith), abs_of_nonneg (show 0 ≤ x+2 by linarith),
      abs_of_nonneg (show 0 ≤ x+3 by linarith)]
    ring

theorem exercise19d (x : ℝ) :
    |(x+1)*(x+2)| + |x+3| =
      if x ≤ -3 then x^2+2*x-1 else if x ≤ -2 then x^2+4*x+5 else
        if x ≤ -1 then -x^2-2*x+1 else x^2+4*x+5 := by
  split_ifs with h₃ h₂ h₁
  · rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)),
      abs_of_nonpos (show x+3 ≤ 0 by linarith)]
    ring
  · rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)),
      abs_of_nonneg (show 0 ≤ x+3 by linarith)]
    ring
  · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      abs_of_nonneg (show 0 ≤ x+3 by linarith)]
    ring
  · rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith)),
      abs_of_nonneg (show 0 ≤ x+3 by linarith)]
    ring

theorem exercise20 (a b : ℤ) {n : ℤ} (hn : 0 < n) : (n*a)/(n*b) = a/b :=
  Int.mul_ediv_mul_of_pos _ _ hn

theorem exercise21 (a b : ℕ) : a.gcd b * a.lcm b = a*b := Nat.gcd_mul_lcm a b

def recurrence : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => recurrence (n+1) + 2 * recurrence n

theorem exercise22_odd (n : ℕ) : Odd (recurrence n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | (_ | n)
    · exact odd_one
    · exact odd_one
    · obtain ⟨k, hk⟩ := ih (n+1) (by omega)
      exact ⟨k + recurrence n, by rw [recurrence, hk]; ring⟩

theorem exercise22_gcd (n : ℕ) :
    Nat.gcd (recurrence n) (recurrence (n+1)) = 1 ∧
      Nat.gcd (recurrence n) (recurrence (n+2)) = 1 := by
  have adj : ∀ i, Nat.Coprime (recurrence i) (recurrence (i+1)) := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      change Nat.Coprime (recurrence (i+1)) (recurrence (i+1) + 2 * recurrence i)
      have ho : Nat.Coprime (recurrence (i+1)) 2 := by
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
        exact (exercise22_odd _).not_two_dvd_nat
      rw [Nat.coprime_self_add_right]
      exact ho.mul_right ih.symm
  refine ⟨adj n, ?_⟩
  change Nat.Coprime (recurrence n) (recurrence (n+1) + 2 * recurrence n)
  exact (Nat.coprime_add_mul_right_right _ _ _).mpr (adj n)

/-- Exercise 23. The sum is empty at exponent zero. -/
theorem exercise23 (n : ℕ) (x y : ℤ) :
    x^n - y^n = (x-y) * ∑ k ∈ range n, x^(n-1-k)*y^k := by
  have h := geom_sum₂_mul y x n
  simp_rw [mul_comm (y ^ _) (x ^ _)] at h
  linear_combination h

/-- Exercise 24. Coordinatewise operations give a unital commutative ring. -/
theorem exercise24_operations (a b c d : ℤ) :
    (a,b) + (c,d) = (a+c,b+d) ∧ (a,b) * (c,d) = (a*c,b*d) ∧
      (1 : ℤ × ℤ) = (1,1) := ⟨rfl, rfl, rfl⟩

theorem exercise24_not_domain : ¬ NoZeroDivisors (ℤ × ℤ) := by
  intro h
  have hzero : ((1,0) : ℤ × ℤ) * (0,1) = 0 := by decide
  rcases h.eq_zero_or_eq_zero_of_mul_eq_zero hzero with h₁ | h₂
  · exact (by decide : ((1,0) : ℤ × ℤ) ≠ 0) h₁
  · exact (by decide : ((0,1) : ℤ × ℤ) ≠ 0) h₂

end MathematicalLanguage.Chapter05
