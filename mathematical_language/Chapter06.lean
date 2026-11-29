import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Order.CompleteField
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Chapter 6: Rational and real numbers

A Lean 4 formalization of Chapter 6 of Delgado Pineda and Muñoz Bouzo,
*Lenguaje matemático, conjuntos y números*. Existence of the complete ordered
field of real numbers uses Mathlib's construction. The Dedekind-cut section
uses the book's convention of upward-closed rational subsets with no minimum.

Check from a Mathlib v4.28.0 checkout with `lake env lean /path/to/Chapter06.lean`.
-/

namespace MathematicalLanguage.Chapter06

open Set Function

set_option autoImplicit false

/-! ## Rational numbers and terminating decimals -/

abbrev Fraction := ℤ × {d : ℤ // d ≠ 0}

def fractionValue (p : Fraction) : ℚ := (p.1 : ℚ) / (p.2.val : ℚ)

theorem fractionValue_eq_iff (p q : Fraction) :
    fractionValue p = fractionValue q ↔ p.1 * q.2.val = q.1 * p.2.val := by
  unfold fractionValue
  rw [div_eq_div_iff (by exact_mod_cast p.2.property) (by exact_mod_cast q.2.property)]
  exact_mod_cast Iff.rfl

def fractionSetoid : Setoid Fraction := Setoid.ker fractionValue

/-- §6.1. Fractions modulo cross-multiplication give the rationals. -/
noncomputable def quotientFractionsEquiv : Quotient fractionSetoid ≃ ℚ := by
  let f : Quotient fractionSetoid → ℚ := Quotient.lift fractionValue (fun _ _ h => h)
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact Quotient.sound h
  · intro q
    refine ⟨Quotient.mk _ (q.num, ⟨(q.den : ℤ), by exact_mod_cast q.den_nz⟩), ?_⟩
    change (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q
    simpa using Rat.num_div_den q

theorem fraction_order_iff (p q : Fraction) (hp : 0 < p.2.val) (hq : 0 < q.2.val) :
    fractionValue p ≤ fractionValue q ↔ p.1 * q.2.val ≤ q.1 * p.2.val := by
  unfold fractionValue
  rw [div_le_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast hq)]
  exact_mod_cast Iff.rfl

theorem rational_archimedean {a : ℚ} (ha : 0 < a) (b : ℚ) :
    ∃ n : ℕ, b < (n : ℚ) * a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
  exact ⟨n, (div_lt_iff₀ ha).mp hn⟩

theorem rational_between {a b : ℚ} (h : a < b) : ∃ q : ℚ, a < q ∧ q < b := exists_between h

def Terminating (q : ℚ) : Prop := ∃ z : ℤ, ∃ k : ℕ, q = (z : ℚ) / 10^k

/-- Exercise 1. The inherited order is the order on ℚ, and its ring is a domain. -/
def decimalSubring : Subring ℚ where
  carrier := {q | Terminating q}
  zero_mem' := ⟨0, 0, by norm_num⟩
  one_mem' := ⟨1, 0, by norm_num⟩
  neg_mem' := by
    rintro q ⟨z, k, rfl⟩
    exact ⟨-z, k, by simp [neg_div]⟩
  add_mem' := by
    rintro q r ⟨z, k, rfl⟩ ⟨w, n, rfl⟩
    refine ⟨z * (10:ℤ)^n + w * (10:ℤ)^k, k+n, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  mul_mem' := by
    rintro q r ⟨z, k, rfl⟩ ⟨w, n, rfl⟩
    refine ⟨z*w, k+n, ?_⟩
    push_cast
    rw [pow_add, div_mul_div_comm]

theorem exercise01_decimal_not_field : ¬ Terminating ((3 : ℚ)⁻¹) := by
  rintro ⟨z, k, h⟩
  have hn : (10 : ℚ)^k ≠ 0 := by positivity
  have hq : (10 : ℚ)^k = 3 * (z : ℚ) := by
    rw [inv_eq_one_div] at h
    have he := (div_eq_div_iff (by norm_num : (3 : ℚ) ≠ 0) hn).mp h
    linarith only [he]
  have hi : (10 : ℤ)^k = 3*z := by exact_mod_cast hq
  have hm := congrArg (fun x : ℤ => (x : ZMod 3)) hi
  push_cast at hm
  rw [show (10 : ZMod 3) = 1 by decide, one_pow, show (3 : ZMod 3) = 0 by decide, zero_mul] at hm
  exact (by decide : (1 : ZMod 3) ≠ 0) hm

/-- Exercise 2. Exactly one of three consecutive denominators is divisible by three. -/
theorem exercise02 (n : ℕ) (hn : 0 < n) :
    ¬ Terminating (1 / (n : ℚ) + 1 / ((n : ℚ) + 1) + 1 / ((n : ℚ) + 2)) := by
  rintro ⟨z, k, h⟩
  have hn₀ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hn₁ : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn₂ : (n : ℚ) + 2 ≠ 0 := by positivity
  have hsum : 1 / (n : ℚ) + 1 / ((n : ℚ) + 1) + 1 / ((n : ℚ) + 2) =
      (((n : ℚ) + 1) * ((n : ℚ) + 2) + (n : ℚ) * ((n : ℚ) + 2) +
        (n : ℚ) * ((n : ℚ) + 1)) / ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
    field_simp [hn₀, hn₁, hn₂]
  rw [hsum] at h
  have hcross := (div_eq_div_iff (mul_ne_zero (mul_ne_zero hn₀ hn₁) hn₂)
    (pow_ne_zero k (by norm_num : (10 : ℚ) ≠ 0))).mp h
  have hInt : (((n : ℤ) + 1) * ((n : ℤ) + 2) + (n : ℤ) * ((n : ℤ) + 2) +
        (n : ℤ) * ((n : ℤ) + 1)) * 10^k =
      z * ((n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2)) := by
    exact_mod_cast hcross
  have hmod := congrArg (fun m : ℤ => (m : ZMod 3)) hInt
  push_cast at hmod
  have residues : ∀ a : ZMod 3,
      (a + 1) * (a + 2) + a * (a + 2) + a * (a + 1) = 2 ∧
        a * (a + 1) * (a + 2) = 0 := by decide
  obtain ⟨hnum, hden⟩ := residues (n : ZMod 3)
  have hten : (10 : ZMod 3) = 1 := by decide
  rw [hnum, hden, hten, one_pow, mul_one, mul_zero] at hmod
  exact (by decide : (2 : ZMod 3) ≠ 0) hmod

/-- Exercise 3. The order defined using the ratio is the ordinary rational order. -/
theorem exercise03 {a b : ℚ} (hb : 0 < b) : a * b⁻¹ ≤ 1 ↔ a ≤ b := by
  rw [← div_eq_mul_inv, div_le_iff₀ hb, one_mul]

theorem exercise03_compatible {a b c : ℚ} (hb : 0 < b) (hc : 0 < c) (h : a * b⁻¹ ≤ 1) :
    (a*c) * (b*c)⁻¹ ≤ 1 :=
  (exercise03 (mul_pos hb hc)).mpr (mul_le_mul_of_nonneg_right ((exercise03 hb).mp h) hc.le)

/-! ## Completeness, bounds and intervals -/

theorem real_completeness {s : Set ℝ} (hne : s.Nonempty) (hb : BddAbove s) :
    IsLUB s (sSup s) := isLUB_csSup hne hb

theorem real_infimum {s : Set ℝ} (hne : s.Nonempty) (hb : BddBelow s) :
    IsGLB s (sInf s) := isGLB_csInf hne hb

theorem positive_sqrt_unique {x : ℝ} (hx : 0 < x) :
    ∃! y : ℝ, 0 < y ∧ y^2 = x := by
  refine ⟨√x, ⟨Real.sqrt_pos.2 hx, Real.sq_sqrt hx.le⟩, ?_⟩
  rintro y ⟨hy, he⟩
  rw [← he, Real.sqrt_sq hy.le]

theorem real_integer_part (x : ℝ) : ∃! z : ℤ, (z : ℝ) ≤ x ∧ x < (z : ℝ) + 1 := by
  refine ⟨⌊x⌋, ⟨Int.floor_le x, Int.lt_floor_add_one x⟩, ?_⟩
  rintro z ⟨h₁, h₂⟩
  exact (Int.floor_eq_iff).mpr ⟨h₁, h₂⟩ |>.symm

theorem real_archimedean {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ n : ℕ, b < (n : ℝ) * a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
  exact ⟨n, (div_lt_iff₀ ha).mp hn⟩

theorem rationals_dense_in_reals {a b : ℝ} (h : a < b) :
    ∃ q : ℚ, a < q ∧ (q : ℝ) < b := exists_rat_btwn h

/-- The rational cut below √2 has no rational least upper bound. -/
theorem rational_gap : ¬ ∃ q : ℚ, IsLUB {r : ℚ | 0 ≤ r ∧ r^2 < 2} q := by
  rintro ⟨q, hq⟩
  have hne : (q : ℝ) ≠ √2 := by
    intro he
    exact irrational_sqrt_two ⟨q, he⟩
  have hs : (√(2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (max_lt h hpos)
    have hr₀ : (0 : ℝ) < r := (le_max_right _ _).trans_lt hr₁
    have hrq : q < r := by exact_mod_cast (le_max_left _ _).trans_lt hr₁
    have hrs : (r : ℝ)^2 < 2 := by nlinarith [mul_pos (sub_pos.mpr hr₂) (show 0 < (r : ℝ) + √2 by positivity)]
    exact hrq.not_ge (hq.1 (show r ∈ {r : ℚ | 0 ≤ r ∧ r^2 < 2} from
      ⟨by exact_mod_cast hr₀.le, by exact_mod_cast hrs⟩))
  · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn h
    have hu : r ∈ upperBounds {r : ℚ | 0 ≤ r ∧ r^2 < 2} := by
      rintro t ⟨ht₀, ht₂⟩
      have ht₀' : (0 : ℝ) ≤ t := by exact_mod_cast ht₀
      have ht₂' : (t : ℝ)^2 < 2 := by exact_mod_cast ht₂
      have ht : (t : ℝ) ≤ √2 := by
        by_contra! hbad
        nlinarith [mul_pos (sub_pos.mpr hbad) (show 0 < (t : ℝ) + √2 by positivity)]
      exact_mod_cast ht.trans hr₁.le
    exact hr₂.not_ge (by exact_mod_cast hq.2 hu)

theorem exercise14_pairwise_intersection {ι : Type*} [Nonempty ι] (a b : ι → ℝ)
    (h : ∀ i j, (Icc (a i) (b i) ∩ Icc (a j) (b j)).Nonempty) :
    BddAbove (range a) ∧ BddBelow (range b) ∧ (⋂ i, Icc (a i) (b i)).Nonempty := by
  have hab (i j : ι) : a i ≤ b j := by
    obtain ⟨x, hx, hy⟩ := h i j
    exact hx.1.trans hy.2
  let i₀ : ι := Classical.choice inferInstance
  have ha : BddAbove (range a) := ⟨b i₀, by rintro _ ⟨i, rfl⟩; exact hab i i₀⟩
  have hb : BddBelow (range b) := ⟨a i₀, by rintro _ ⟨i, rfl⟩; exact hab i₀ i⟩
  refine ⟨ha, hb, sSup (range a), mem_iInter.mpr fun i => ⟨le_csSup ha (mem_range_self i), ?_⟩⟩
  exact csSup_le ⟨a i₀, mem_range_self i₀⟩ (by rintro _ ⟨j, rfl⟩; exact hab j i)

theorem nested_interval_nonempty (a b : ℕ → ℝ) (ha : Monotone a) (hb : Antitone b)
    (hab : ∀ n, a n ≤ b n) : (⋂ n, Icc (a n) (b n)).Nonempty := by
  apply (exercise14_pairwise_intersection a b ?_).2.2
  intro i j
  refine ⟨a (max i j), ⟨ha (le_max_left _ _), (hab _).trans (hb (le_max_left _ _))⟩,
    ⟨ha (le_max_right _ _), (hab _).trans (hb (le_max_right _ _))⟩⟩

theorem nested_interval_unique (a b : ℕ → ℝ)
    (hsmall : ∀ ε > 0, ∃ n, b n - a n < ε) :
    (⋂ n, Icc (a n) (b n)).Subsingleton := by
  intro x hx y hy
  by_contra hne
  obtain ⟨n, hn⟩ := hsmall |x-y| (abs_pos.mpr (sub_ne_zero.mpr hne))
  have X := mem_iInter.mp hx n
  have Y := mem_iInter.mp hy n
  rcases abs_cases (x-y) with ⟨he, _⟩ | ⟨he, _⟩ <;> linarith [X.1, X.2, Y.1, Y.2]

/-- Theorem 6.22. -/
noncomputable def completeFieldIso (K : Type*) [ConditionallyCompleteLinearOrderedField K] : K ≃+*o ℝ := by
  letI : ConditionallyCompleteLinearOrderedField ℝ :=
    { inferInstanceAs (Field ℝ), inferInstanceAs (ConditionallyCompleteLinearOrder ℝ),
      inferInstanceAs (IsStrictOrderedRing ℝ) with }
  exact LinearOrderedField.inducedOrderRingIso K ℝ

/-! ## Irreducible fractions and continued fractions -/

/-- Exercise 4. Reduction means coprimality with the positive denominator. -/
theorem exercise04_first {a b : ℕ} (h : a.Coprime b) : (a+b).Coprime a :=
  Nat.coprime_self_add_left.mpr h.symm

theorem exercise04_difference {a b : ℕ} (h : a.Coprime b) :
    (Int.natAbs ((a : ℤ) - b)).Coprime (a*b) := by
  rcases le_total b a with hab | hab
  · rw [← Int.natCast_sub hab, Int.natAbs_natCast]
    have h₁ : (a-b).Coprime b := (Nat.coprime_sub_self_left hab).mpr h
    have he : a = (a-b)+b := by omega
    have h₂ : (a-b).Coprime a := by
      have hc := Nat.coprime_add_self_right.mpr h₁
      rwa [Nat.add_comm b, ← he] at hc
    exact h₂.mul_right h₁
  · rw [show (a : ℤ)-b = -((b : ℤ)-a) by ring, Int.natAbs_neg, ← Int.natCast_sub hab, Int.natAbs_natCast]
    have h₁ : (b-a).Coprime a := (Nat.coprime_sub_self_left hab).mpr h.symm
    have he : b = (b-a)+a := by omega
    have h₂ : (b-a).Coprime b := by
      have hc := Nat.coprime_add_self_right.mpr h₁
      rwa [Nat.add_comm a, ← he] at hc
    exact h₁.mul_right h₂

theorem exercise04_square_product {a b : ℕ} (h : a.Coprime b) :
    (a^2+b^2).Coprime (a*b) := by
  have h₁ : a.Coprime (b^2) := h.pow_right _
  have h₂ : b.Coprime (a^2) := h.symm.pow_right _
  have ha : a.Coprime (a^2+b^2) := by
    simpa [pow_two, add_comm (a*a)] using (Nat.coprime_add_mul_right_right a (b^2) a).mpr h₁
  have hb : b.Coprime (a^2+b^2) := by
    simpa [pow_two] using (Nat.coprime_add_mul_right_right b (a^2) b).mpr h₂
  exact ha.symm.mul_right hb.symm

theorem exercise04_square_sum {a b : ℕ} (h : a.Coprime b) :
    (a+b).gcd (a^2+b^2) = (a+b).gcd 2 := by
  have hcop : (a+b).Coprime (a*b) := (exercise04_first h).mul_right
    (Nat.coprime_add_self_left.mpr h)
  have switch : ∀ d : ℕ, d ∣ a+b → (d ∣ a^2+b^2 ↔ d ∣ 2*(a*b)) := by
    intro d hd
    have hs : d ∣ (a+b)^2 := dvd_pow hd (by decide)
    have he : (a+b)^2 = (a^2+b^2)+2*(a*b) := by ring
    rw [he] at hs
    constructor
    · intro ha
      exact (Nat.dvd_add_iff_right ha).mpr hs
    · intro hb
      exact (Nat.dvd_add_iff_left hb).mpr hs
  calc
    _ = (a+b).gcd (2*(a*b)) := Nat.gcd_right_eq_iff.mpr switch
    _ = _ := by rw [mul_comm 2, Nat.gcd_mul_right_right_of_gcd_eq_one hcop]

theorem exercise04_square_sum_iff {a b : ℕ} (h : a.Coprime b) :
    (a^2+b^2).Coprime (a+b) ↔ Odd (a+b) := by
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, exercise04_square_sum h,
    ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd,
    ← even_iff_two_dvd, Nat.not_even_iff_odd]

/-- Finite simple continued fractions, evaluated from right to left. -/
def continuedValue : List ℕ → ℚ
  | [] => 0
  | a :: l => (a : ℚ) + (continuedValue l)⁻¹

/-- Exercise 5. Euclidean division yields a nonempty list of positive partial quotients. -/
theorem exercise05 (a b : ℕ) (hb : 0 < b) (hba : b ≤ a) :
    ∃ l : List ℕ, l ≠ [] ∧ (∀ n ∈ l, 0 < n) ∧
      continuedValue l = (a : ℚ) / (b : ℚ) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    let c := a/b
    let r := a%b
    have hdiv : a = b*c+r := (Nat.div_add_mod a b).symm
    have hc : 0 < c := Nat.div_pos hba hb
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    by_cases hr : r = 0
    · refine ⟨[c], by simp, by simpa, ?_⟩
      simp only [continuedValue, inv_zero, add_zero]
      apply (eq_div_iff hbq.ne').mpr
      rw [hdiv, hr, add_zero]
      push_cast
      ring
    · have hrp : 0 < r := Nat.pos_of_ne_zero hr
      have hlt : r < b := Nat.mod_lt a hb
      obtain ⟨l, _, hl, he⟩ := ih r hlt b hrp hlt.le
      refine ⟨c::l, by simp, ?_, ?_⟩
      · intro n hn
        rcases List.mem_cons.mp hn with h | h
        · exact h ▸ hc
        · exact hl n h
      · simp only [continuedValue, he, inv_div]
        have hq : (a : ℚ) = b*c+r := by exact_mod_cast hdiv
        rw [hq, add_div, mul_comm (b:ℚ) (c:ℚ), mul_div_cancel_right₀ _ hbq.ne']

theorem exercise05_example : continuedValue [4,5,1,3,2] = (217:ℚ)/52 := by
  norm_num [continuedValue]

/-! ## Exercise 6: inequalities -/

theorem exercise06a (x : ℝ) : |x+1| < 2 ↔ x ∈ Ioo (-3) 1 := by
  rw [abs_lt]
  change _ ↔ -3 < x ∧ x < 1
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem exercise06b (x : ℝ) : |x+1| < |x| ↔ x < -(1/2) := by
  rw [← sq_lt_sq]
  constructor <;> intro h <;> nlinarith only [h]

theorem exercise06c (x : ℝ) : |x+2|+|x-2| < 12 ↔ x ∈ Ioo (-6) 6 := by
  change _ ↔ -6 < x ∧ x < 6
  rcases le_total x (-2) with h | h
  · rw [abs_of_nonpos (show x+2 ≤ 0 by linarith), abs_of_nonpos (show x-2 ≤ 0 by linarith)]
    constructor <;> intro H
    · constructor <;> linarith
    · linarith [H.1]
  · rcases le_total x 2 with h₂ | h₂
    · rw [abs_of_nonneg (show 0 ≤ x+2 by linarith), abs_of_nonpos (show x-2 ≤ 0 by linarith)]
      constructor <;> intro H
      · constructor <;> linarith
      · linarith
    · rw [abs_of_nonneg (show 0 ≤ x+2 by linarith), abs_of_nonneg (show 0 ≤ x-2 by linarith)]
      constructor <;> intro H
      · constructor <;> linarith
      · linarith [H.2]

theorem exercise06d (x : ℝ) : (x < x^2-12 ∧ x^2-12 < 4*x) ↔ x ∈ Ioo 4 6 := by
  change _ ↔ 4 < x ∧ x < 6
  constructor
  · rintro ⟨h₁,h₂⟩
    have hn : (x+2)*(x-6) < 0 := by nlinarith only [h₂]
    have hp : 0 < (x+3)*(x-4) := by nlinarith only [h₁]
    rcases mul_neg_iff.mp hn with h | h
    · rcases mul_pos_iff.mp hp with h' | h'
      · constructor <;> linarith [h.2,h'.2]
      · exfalso; linarith [h.1,h'.1]
    · exfalso; linarith [h.1,h.2]
  · rintro ⟨h₁,h₂⟩
    exact ⟨by nlinarith [mul_pos (show 0 < x+3 by linarith) (show 0 < x-4 by linarith)],
      by nlinarith [mul_neg_of_pos_of_neg (show 0 < x+2 by linarith) (show x-6 < 0 by linarith)]⟩

/-- Ordinary division excludes the pole at one. -/
theorem exercise06e (x : ℝ) :
    (x ≠ 1 ∧ 0 ≤ (x+1)/(x-1)) ↔ x ∈ Iic (-1) ∪ Ioi 1 := by
  change _ ↔ x ≤ -1 ∨ 1 < x
  constructor
  · rintro ⟨hne,h⟩
    rcases lt_or_gt_of_ne hne with h₁ | h₁
    · left
      have := (div_nonneg_iff.mp h)
      rcases this with hpos | hneg
      · exfalso; linarith [hpos.2]
      · linarith [hneg.1]
    · exact Or.inr h₁
  · rintro (h | h)
    · exact ⟨by linarith, div_nonneg_iff.mpr (Or.inr ⟨by linarith, by linarith⟩)⟩
    · exact ⟨h.ne', div_nonneg (by linarith) (by linarith)⟩

theorem exercise06f (x : ℝ) : x^2 < |1-x|+1 ↔ x ∈ Ioo (-2) 1 := by
  change _ ↔ -2 < x ∧ x < 1
  rcases le_total x 1 with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · intro hx
      have hp : (x+2)*(x-1) < 0 := by nlinarith only [hx]
      rcases mul_neg_iff.mp hp with hh | hh
      · constructor <;> linarith [hh.1,hh.2]
      · exfalso; linarith [hh.2]
    · rintro ⟨hl,hr⟩
      nlinarith [mul_neg_of_pos_of_neg (show 0 < x+2 by linarith) (show x-1 < 0 by linarith)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · intro hx
      have hp := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x-1 by linarith)
      exfalso
      nlinarith only [hp,hx]
    · rintro ⟨_,hx⟩
      linarith

theorem exercise06g (x : ℝ) :
    |x*(1-x)| ≤ 1/2 ↔ x ∈ Icc ((1-√3)/2) ((1+√3)/2) := by
  have hsq : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √(3:ℝ) := Real.sqrt_nonneg _
  have huv : x*(1-x) ≤ 1/2 := by nlinarith [sq_nonneg (x-1/2)]
  rw [abs_le]
  change _ ↔ (1-√3)/2 ≤ x ∧ x ≤ (1+√3)/2
  have heq : -(1/2) ≤ x*(1-x) ↔ (2*x-1)^2 ≤ (√(3:ℝ))^2 := by
    rw [hsq]
    constructor <;> intro h <;> nlinarith only [h]
  rw [heq, and_iff_left huv, sq_le_sq, abs_of_nonneg hnn, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem exercise06h (x : ℝ) : |(|x+1|-|x-1|)| < 1 ↔ x ∈ Ioo (-(1/2)) (1/2) := by
  change _ ↔ -(1/2) < x ∧ x < 1/2
  rcases le_total x (-1) with h | h
  · rw [abs_of_nonpos (show x+1 ≤ 0 by linarith), abs_of_nonpos (show x-1 ≤ 0 by linarith),
      show -(x+1) - -(x-1) = -2 by ring]
    norm_num [show ¬ -(1/2:ℝ) < x by linarith]
  · rcases le_total x 1 with h' | h'
    · rw [abs_of_nonneg (show 0 ≤ x+1 by linarith), abs_of_nonpos (show x-1 ≤ 0 by linarith),
        show x+1 - -(x-1) = 2*x by ring, abs_lt]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    · rw [abs_of_nonneg (show 0 ≤ x+1 by linarith), abs_of_nonneg (show 0 ≤ x-1 by linarith),
        show x+1-(x-1) = 2 by ring]
      norm_num [show ¬ x < (1/2:ℝ) by linarith]

/-! ## Exercises 7–10: bounds and decimal representations -/

theorem exercise07a : (fun x : ℝ => x^2) '' Ico (-2) 1 = Icc 0 4 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨sq_nonneg _, by
      have hx₂ : -(2:ℝ) ≤ x := hx.1
      have hx₁ : x < 1 := hx.2
      have hh := sq_le_sq' hx₂ (show x ≤ 2 by linarith)
      norm_num at hh
      exact hh⟩
  · intro hy
    have hs : √y ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt
      norm_num
      exact hy.2
    exact ⟨-√y, ⟨by linarith, by linarith [Real.sqrt_nonneg y]⟩, by
      change (-√y)^2 = y
      rw [neg_pow_two, Real.sq_sqrt hy.1]⟩

theorem exercise07b : {x : ℝ | x^2-x+4 < 0} = ∅ := by
  ext x
  have h : ¬ x^2-x+4 < 0 := by nlinarith [sq_nonneg (x-1/2)]
  simp [h]

theorem exercise07c : {x : ℝ | x^2+x+1 > 0} = univ := by
  ext x
  have h : 0 < x^2+x+1 := by nlinarith [sq_nonneg (x+1/2)]
  simp [h]

def harmonicValues : Set ℝ := {x | ∃ n : ℕ, 0 < n ∧ x = ((n:ℝ)+1)/n}

theorem exercise07d : IsGreatest harmonicValues 2 ∧ IsGLB harmonicValues 1 ∧
    (1 : ℝ) ∉ harmonicValues := by
  have eval (n : ℕ) (hn : 0 < n) : ((n:ℝ)+1)/n = 1+1/n := by
    rw [add_div, div_self (by exact_mod_cast hn.ne')]
  have hl : ∀ x ∈ harmonicValues, 1 < x := by
    rintro _ ⟨n,hn,rfl⟩
    rw [eval n hn]
    have : (0:ℝ) < 1/n := by positivity
    linarith
  refine ⟨⟨⟨1, by decide, by norm_num⟩, ?_⟩, ⟨fun x hx => (hl x hx).le, ?_⟩,
    fun h => (lt_irrefl 1) (hl 1 h)⟩
  · rintro _ ⟨n,hn,rfl⟩
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ hp).mpr
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · intro b hb
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1/(b-1)) 0)
    have hp : (0:ℝ) < n := (le_max_right _ _).trans_lt hn
    have hn' : 0 < n := by exact_mod_cast hp
    have hc : 1/(b-1) < (n:ℝ) := (le_max_left _ _).trans_lt hn
    have he : (1:ℝ)/n < b-1 := by
      apply (div_lt_iff₀ hp).mpr
      simpa [mul_comm] using (div_lt_iff₀ (sub_pos.mpr h)).mp hc
    have hag := hb (show ((n:ℝ)+1)/n ∈ harmonicValues from ⟨n,hn',rfl⟩)
    rw [eval n hn'] at hag
    linarith

theorem exercise07e : range (fun x : ℝ => 1/(1+x^2)) = Ioc 0 1 := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    have h : (0:ℝ) < 1+x^2 := by positivity
    exact ⟨by positivity, (div_le_iff₀ h).mpr (by nlinarith [sq_nonneg x])⟩
  · intro hy
    have hp : 0 < y := hy.1
    have hy₁ : y ≤ 1 := hy.2
    have h₁ : 1 ≤ 1/y := (le_div_iff₀ hp).mpr (by simpa using hy₁)
    refine ⟨√(1/y-1), ?_⟩
    change 1/(1+(√(1/y-1))^2) = y
    rw [Real.sq_sqrt (sub_nonneg.mpr h₁), show 1+ (1/y-1) = 1/y by ring, one_div_div, div_one]

theorem exercise07a_bounds :
    IsLeast ((fun x : ℝ => x^2) '' Ico (-2) 1) 0 ∧
      IsGreatest ((fun x : ℝ => x^2) '' Ico (-2) 1) 4 := by
  rw [exercise07a]
  exact ⟨isLeast_Icc (by norm_num), isGreatest_Icc (by norm_num)⟩

theorem exercise07b_no_extrema :
    (¬ ∃ y, IsLUB {x : ℝ | x^2-x+4 < 0} y) ∧
      (¬ ∃ y, IsGLB {x : ℝ | x^2-x+4 < 0} y) := by
  rw [exercise07b]
  constructor
  · rintro ⟨y, hy⟩
    have h := hy.2 (show y-1 ∈ upperBounds (∅ : Set ℝ) by simp)
    linarith
  · rintro ⟨y, hy⟩
    have h := hy.2 (show y+1 ∈ lowerBounds (∅ : Set ℝ) by simp)
    linarith

theorem exercise07c_unbounded :
    (¬ BddAbove {x : ℝ | x^2+x+1 > 0}) ∧ (¬ BddBelow {x : ℝ | x^2+x+1 > 0}) := by
  rw [exercise07c]
  exact ⟨not_bddAbove_univ, not_bddBelow_univ⟩

theorem exercise07e_bounds :
    IsGreatest (range fun x : ℝ => 1/(1+x^2)) 1 ∧
      IsGLB (range fun x : ℝ => 1/(1+x^2)) 0 ∧
      (0 : ℝ) ∉ (range fun x : ℝ => 1/(1+x^2)) := by
  rw [exercise07e]
  exact ⟨isGreatest_Ioc zero_lt_one, isGLB_Ioc zero_lt_one, by simp⟩

theorem exercise08a {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, (2*(n:ℝ)+2)/(3*n+1) - 2/3 < x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4/(3*x))
  refine ⟨n, ?_⟩
  have hd : (0:ℝ) < 3*n+1 := by positivity
  have h₁ : 4 < (n:ℝ)*(3*x) := (div_lt_iff₀ (by positivity)).mp hn
  have he : (2*(n:ℝ)+2)/(3*n+1) - 2/3 = 4/(3*(3*n+1)) := by
    field_simp
    ring
  rw [he]
  apply (div_lt_iff₀ (by positivity)).mpr
  have hp : 0 ≤ (n:ℝ)*x := by positivity
  nlinarith only [h₁, hp, hx]

/-- The printed Exercise 8(b) fails at x = -1. Lean's total division also covers n = 1. -/
theorem exercise08b_counterexample : ¬ ∃ n : ℕ, ((n:ℝ)^2+n)/(n-1) < -1 := by
  rintro ⟨n, hn⟩
  rcases n with _ | (_ | n)
  · norm_num at hn
  · norm_num at hn
  · have hd : (0:ℝ) ≤ ((n+2 : ℕ) : ℝ)-1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have he : (0:ℝ) ≤ (((n+2 : ℕ) : ℝ)^2+(n+2:ℕ))/(((n+2:ℕ):ℝ)-1) :=
      div_nonneg (by positivity) hd
    linarith

/-- Place a repeated block of width k immediately after a finite decimal prefix. -/
def repeatingDecimal (whole initial : ℕ) (places block width : ℕ) : ℚ :=
  whole + (initial:ℚ)/10^places + (block:ℚ)/(10^places*(10^width-1))

/-- Placing the block at the successive decimal positions gives the rational
tail used by Exercises 9 and 10. -/
theorem repeatingDecimal_tail_hasSum (places block width : ℕ) (hw : 0 < width) :
    HasSum (fun i : ℕ => (block : ℝ) / (10^places * 10^(width*(i+1))))
      ((block : ℝ) / (10^places * (10^width-1))) := by
  let t : ℝ := (10 : ℝ)^width
  have ht : 1 < t := one_lt_pow₀ (by norm_num) hw.ne'
  have htpos : 0 < t := zero_lt_one.trans ht
  have hi : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr htpos.le) hi).mul_left
    ((block : ℝ) / (10^places*t))
  have hf : (fun i : ℕ => (block : ℝ) / (10^places * 10^(width*(i+1)))) =
      fun i : ℕ => ((block : ℝ) / (10^places*t)) * (t⁻¹)^i := by
    funext i
    rw [Nat.mul_succ, pow_add, pow_mul, inv_pow]
    change (block : ℝ) / (10^places * (t^i*t)) =
      ((block : ℝ) / (10^places*t)) * (t^i)⁻¹
    field_simp
  have hs : ((block : ℝ) / (10^places*t)) * (1-t⁻¹)⁻¹ =
      (block : ℝ) / (10^places*(t-1)) := by
    have hden : t-1 ≠ 0 := sub_ne_zero.mpr ht.ne'
    have hden' : 1-t⁻¹ ≠ 0 := sub_ne_zero.mpr hi.ne'
    field_simp
  change HasSum _ ((block : ℝ) / (10^places*(t-1)))
  rw [hf, ← hs]
  exact hg

theorem exercise09 :
    repeatingDecimal 0 0 0 142857 6 = 1/7 ∧ repeatingDecimal 1 1 1 6 1 = 7/6 := by
  norm_num [repeatingDecimal]

theorem exercise10 :
    repeatingDecimal 1 0 0 2 1 = 11/9 ∧ repeatingDecimal 1 0 0 21 2 = 40/33 ∧
      repeatingDecimal 1 21 2 210 3 = 40363/33300 := by norm_num [repeatingDecimal]

/-! ## Exercises 11–13: sums and products of sets -/

theorem exercise11 {A B : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    BddAbove A ∧ BddBelow B ∧ sSup A ≤ sInf B := by
  obtain ⟨a, hA⟩ := ha
  obtain ⟨b, hB⟩ := hb
  have hua : BddAbove A := ⟨b, fun _ hx => (h _ hx b hB).le⟩
  have hlb : BddBelow B := ⟨a, fun _ hx => (h a hA _ hx).le⟩
  exact ⟨hua, hlb, le_csInf ⟨b,hB⟩ fun z hz => csSup_le ⟨a,hA⟩ fun y hy => (h y hy z hz).le⟩

theorem exercise11_equality_example :
    (∀ a ∈ Iio (0:ℝ), ∀ b ∈ Ioi (0:ℝ), a < b) ∧
      IsLUB (Iio (0:ℝ)) 0 ∧ IsGLB (Ioi (0:ℝ)) 0 :=
  ⟨fun _ ha _ hb => ha.trans hb, isLUB_Iio, isGLB_Ioi⟩

open scoped Pointwise in
theorem exercise12_sup {A B : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (ha' : BddAbove A) (hb' : BddAbove B) :
    BddAbove (A+B) ∧ sSup (A+B) = sSup A+sSup B := by
  have h := (isLUB_csSup ha ha').add (isLUB_csSup hb hb')
  exact ⟨⟨_, h.1⟩, h.csSup_eq (ha.add hb)⟩

open scoped Pointwise in
theorem exercise12_inf {A B : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (ha' : BddBelow A) (hb' : BddBelow B) :
    BddBelow (A+B) ∧ sInf (A+B) = sInf A+sInf B := by
  have h := (isGLB_csInf ha ha').add (isGLB_csInf hb hb')
  exact ⟨⟨_, h.1⟩, h.csInf_eq (ha.add hb)⟩

open scoped Pointwise in
theorem exercise13_sup {A B : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hnA : A ⊆ Ici 0) (hnB : B ⊆ Ici 0) (huA : BddAbove A) (huB : BddAbove B) :
    BddAbove (A*B) ∧ sSup (A*B) = sSup A*sSup B := by
  have sa : IsLUB A (sSup A) := isLUB_csSup ha huA
  have sb : IsLUB B (sSup B) := isLUB_csSup hb huB
  have sna : 0 ≤ sSup A := by
    obtain ⟨x, hx⟩ := ha
    exact (hnA hx : 0 ≤ x).trans (sa.1 hx)
  have h : IsLUB (A*B) (sSup A*sSup B) := by
    constructor
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_le_mul (sa.1 ha) (sb.1 hb) (hnB hb) sna
    · intro z hz
      apply (sb.mul_left sna).2
      rintro _ ⟨b, hb, rfl⟩
      apply (sa.mul_right (hnB hb)).2
      rintro _ ⟨a, ha, rfl⟩
      exact hz (Set.mul_mem_mul ha hb)
  exact ⟨⟨_, h.1⟩, h.csSup_eq (ha.mul hb)⟩

open scoped Pointwise in
theorem exercise13_inf {A B : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hnA : A ⊆ Ici 0) (hnB : B ⊆ Ici 0) :
    BddBelow (A*B) ∧ sInf (A*B) = sInf A*sInf B := by
  have sa : IsGLB A (sInf A) := isGLB_csInf ha ⟨0, hnA⟩
  have sb : IsGLB B (sInf B) := isGLB_csInf hb ⟨0, hnB⟩
  have sna : 0 ≤ sInf A := sa.2 hnA
  have snb : 0 ≤ sInf B := sb.2 hnB
  have h : IsGLB (A*B) (sInf A*sInf B) := by
    constructor
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_le_mul (sa.1 ha) (sb.1 hb) snb (hnA ha)
    · intro z hz
      apply (sb.mul_left sna).2
      rintro _ ⟨b, hb, rfl⟩
      apply (sa.mul_right (hnB hb)).2
      rintro _ ⟨a, ha, rfl⟩
      exact hz (Set.mul_mem_mul ha hb)
  exact ⟨⟨_, h.1⟩, h.csInf_eq (ha.mul hb)⟩

open scoped Pointwise in
theorem exercise13_signed_counterexample :
    sSup (({(-2:ℝ), 1} : Set ℝ) * {(-2:ℝ), 1}) ≠
      sSup ({(-2:ℝ), 1} : Set ℝ) * sSup ({(-2:ℝ), 1} : Set ℝ) := by
  let S : Set ℝ := {-2, 1}
  have hs : IsGreatest S 1 := by
    constructor
    · simp [S]
    · intro x hx
      simp [S] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hb : BddAbove (S*S) := ⟨4, by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    simp [S] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num⟩
  have h4 : (4:ℝ) ∈ S*S := by
    convert Set.mul_mem_mul (show (-2:ℝ) ∈ S by simp [S]) (show (-2:ℝ) ∈ S by simp [S]) using 1; norm_num
  change sSup (S*S) ≠ sSup S * sSup S
  rw [hs.isLUB.csSup_eq ⟨1,hs.1⟩]
  have := le_csSup hb h4
  intro h
  linarith

open scoped Pointwise in
theorem exercise13_signed_inf_counterexample :
    sInf (({(-2:ℝ), 1} : Set ℝ) * {(-2:ℝ), 1}) ≠
      sInf ({(-2:ℝ), 1} : Set ℝ) * sInf ({(-2:ℝ), 1} : Set ℝ) := by
  let S : Set ℝ := {-2, 1}
  have hs : IsLeast S (-2) := by
    constructor
    · simp [S]
    · intro x hx
      simp [S] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hb : BddBelow (S*S) := ⟨-2, by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    simp [S] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num⟩
  have hm : (-2:ℝ) ∈ S*S := by
    convert Set.mul_mem_mul (show (-2:ℝ) ∈ S by simp [S]) (show (1:ℝ) ∈ S by simp [S]) using 1
    norm_num
  change sInf (S*S) ≠ sInf S * sInf S
  rw [hs.isGLB.csInf_eq ⟨-2,hs.1⟩]
  have h := csInf_le hb hm
  intro he
  linarith

/-! ## Exercise 15: the field generated by √2 -/

private theorem sqrtTwo_norm_ne {a b : ℚ} (hx : (a:ℝ)+(b:ℝ)*√2 ≠ 0) :
    a^2-2*b^2 ≠ 0 := by
  intro hn
  have hn' : (a:ℝ)^2-2*(b:ℝ)^2 = 0 := by exact_mod_cast hn
  have hsq : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : ((a:ℝ)+(b:ℝ)*√2)*((a:ℝ)-(b:ℝ)*√2) = 0 := by
    linear_combination hn' - (b:ℝ)^2 * hsq
  have ha : (a:ℝ) = (b:ℝ)*√2 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hx)
  by_cases hb : b = 0
  · subst b
    simp at ha
    exact hx (by simp [ha])
  · have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    have h : ((a/b:ℚ):ℝ) = √2 := by
      push_cast
      apply (div_eq_iff hb').mpr
      simpa [mul_comm] using ha
    exact irrational_sqrt_two ⟨a/b,h⟩

/-- Exercise 15. The carrier is precisely the specified set of real numbers. -/
noncomputable def sqrtTwoSubfield : Subfield ℝ where
  carrier := {x | ∃ a b : ℚ, x = (a:ℝ)+(b:ℝ)*√2}
  zero_mem' := ⟨0,0,by norm_num⟩
  one_mem' := ⟨1,0,by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c+2*b*d,a*d+b*c,?_⟩
    push_cast
    have hsq : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (b:ℝ)*(d:ℝ)*hsq
  inv_mem' := by
    rintro _ ⟨a,b,rfl⟩
    by_cases hzero : (a:ℝ)+(b:ℝ)*√2 = 0
    · exact ⟨0,0,by simp [hzero]⟩
    · let n := a^2-2*b^2
      have hn : n ≠ 0 := sqrtTwo_norm_ne hzero
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      refine ⟨a/n,-b/n,?_⟩
      push_cast
      have he : ((a:ℝ)+(b:ℝ)*√2)*((a:ℝ)-(b:ℝ)*√2) = (n:ℝ) := by
        dsimp [n]
        push_cast
        have hsq : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
        linear_combination -(b:ℝ)^2 * hsq
      field_simp
      nlinarith only [he]

theorem exercise15 (x : ℝ) :
    x ∈ sqrtTwoSubfield ↔ ∃ a b : ℚ, x = (a:ℝ)+(b:ℝ)*√2 := Iff.rfl

/-! ## Exercises 16–20: equipotence and algebraic numbers -/

theorem exercise16 :
    Nonempty (Ioc (0:ℝ) 1 ≃ Icc (0:ℝ) 1) ∧ Nonempty (Ico (0:ℝ) 1 ≃ Icc (0:ℝ) 1) := by
  apply And.intro <;> apply Cardinal.eq.mp
  · rw [Cardinal.mk_Ioc_real (by norm_num), Cardinal.mk_Icc_real (by norm_num)]
  · rw [Cardinal.mk_Ico_real (by norm_num), Cardinal.mk_Icc_real (by norm_num)]

theorem exercise17 : Nonempty (Ioo (0:ℝ) 1 ≃ Icc (0:ℝ) 1) :=
  Cardinal.eq.mp ((Cardinal.mk_Ioo_real (by norm_num)).trans (Cardinal.mk_Icc_real (by norm_num)).symm)

theorem unitInterval_powerset : Nonempty (Ico (0:ℝ) 1 ≃ Set ℕ) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_Ico_real (by norm_num), Cardinal.mk_set, Cardinal.mk_nat, Cardinal.continuum]

theorem unitInterval_uncountable : ¬ (Icc (0:ℝ) 1).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real (by norm_num)]
  exact Cardinal.aleph0_lt_continuum.not_ge

/-- Exercise 18. The inverse is y / (1 + |y|). -/
noncomputable def stretch : Ioo (-1:ℝ) 1 ≃ ℝ where
  toFun x := x/(1-|x.val|)
  invFun y := ⟨y/(1+|y|), by
    have hd : (0:ℝ) < 1+|y| := by positivity
    have h : |y/(1+|y|)| < 1 := by rw [abs_div, abs_of_pos hd, div_lt_one hd]; linarith
    exact abs_lt.mp h⟩
  left_inv x := by
    apply Subtype.ext
    change (x.val/(1-|x.val|))/(1+|x.val/(1-|x.val|)|) = x.val
    have hd : 0 < 1-|x.val| := sub_pos.mpr (abs_lt.mpr x.property)
    have he : 1+|x.val/(1-|x.val|)| = 1/(1-|x.val|) := by
      rw [abs_div, abs_of_pos hd]
      field_simp
      ring
    rw [he]
    field_simp
  right_inv y := by
    change (y/(1+|y|))/(1-|y/(1+|y|)|) = y
    have hd : (0:ℝ) < 1+|y| := by positivity
    have he : 1-|y/(1+|y|)| = 1/(1+|y|) := by
      rw [abs_div, abs_of_pos hd]
      field_simp
      ring
    rw [he]
    field_simp

theorem exercise18 : Bijective (fun x : Ioo (-1:ℝ) 1 => x.val/(1-|x.val|)) :=
  stretch.bijective

private noncomputable def rescaleInterval {a b : ℝ} (h : a < b) :
    Ioo (-1:ℝ) 1 ≃ Ioo a b where
  toFun x := ⟨a+(b-a)*(x.val+1)/2, by
    have hp : 0 < b-a := sub_pos.mpr h
    exact ⟨by nlinarith [mul_pos hp (show 0 < x.val+1 from by have := x.2.1; linarith)],
      by nlinarith [mul_pos hp (sub_pos.mpr x.2.2)]⟩⟩
  invFun y := ⟨2*(y.val-a)/(b-a)-1, by
    have h₁ := y.property.1
    have h₂ := y.property.2
    have hpos : 0 < b - a := sub_pos.mpr h
    have hlo : 0 < 2*(y.val-a)/(b-a) :=
      div_pos (mul_pos (by norm_num) (sub_pos.mpr h₁)) hpos
    have hhi : 2*(y.val-a)/(b-a) < 2 := (div_lt_iff₀ hpos).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩⟩
  left_inv x := by
    apply Subtype.ext
    change 2*(a+(b-a)*(x.val+1)/2-a)/(b-a)-1 = x.val
    field_simp [sub_ne_zero.mpr h.ne']
    ring
  right_inv y := by
    apply Subtype.ext
    change a+(b-a)*(2*(y.val-a)/(b-a)-1+1)/2 = y.val
    field_simp [sub_ne_zero.mpr h.ne']
    ring

/-- Exercise 19. An explicit bijection onto any nonempty bounded open interval. -/
noncomputable def exercise19 {a b : ℝ} (h : a < b) : ℝ ≃ Ioo a b :=
  stretch.symm.trans (rescaleInterval h)

/-- Exercise 20. Algebraicity uses a nonzero polynomial with integer coefficients. -/
theorem exercise20a : Nonempty (ℕ ≃ {x : ℝ // IsAlgebraic ℤ x}) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_nat, Algebraic.cardinalMk_of_countable_of_charZero ℤ ℝ]

theorem exercise20b : ¬ {x : ℝ | ¬ IsAlgebraic ℤ x}.Countable := by
  intro h
  have hc := (Algebraic.countable ℤ ℝ).union h
  exact Cardinal.not_countable_real (by convert hc using 1; ext x; simp [em (IsAlgebraic ℤ x)])

/-! ## Further results from Sections 6.1–6.5 -/

theorem fractionValue_add (p q : Fraction) :
    fractionValue p + fractionValue q =
      fractionValue (p.1*q.2.val+q.1*p.2.val, ⟨p.2.val*q.2.val, mul_ne_zero p.2.2 q.2.2⟩) := by
  have hp : (p.2.val : ℚ) ≠ 0 := by exact_mod_cast p.2.2
  have hq : (q.2.val : ℚ) ≠ 0 := by exact_mod_cast q.2.2
  simp only [fractionValue, Int.cast_mul, Int.cast_add]
  field_simp

theorem fractionValue_mul (p q : Fraction) :
    fractionValue p * fractionValue q =
      fractionValue (p.1*q.1, ⟨p.2.val*q.2.val, mul_ne_zero p.2.2 q.2.2⟩) := by
  simp only [fractionValue, Int.cast_mul, div_mul_div_comm]

/-- Termination is tested on the reduced denominator. -/
theorem terminating_iff_den_dvd (q : ℚ) :
    Terminating q ↔ ∃ k : ℕ, q.den ∣ (10:ℕ)^k := by
  constructor
  · rintro ⟨z, k, h⟩
    have he : q = Rat.divInt z ((10:ℤ)^k) := by simpa [Rat.divInt_eq_div] using h
    refine ⟨k, ?_⟩
    have hd := Rat.den_dvd z ((10:ℤ)^k)
    rw [← he] at hd
    exact_mod_cast hd
  · rintro ⟨k, c, hc⟩
    refine ⟨q.num*(c:ℤ), k, ?_⟩
    have hc' : (10:ℚ)^k = (q.den:ℚ)*(c:ℚ) := by exact_mod_cast hc
    have hcn : (c:ℚ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hc'
      exact (by positivity : (10:ℚ)^k ≠ 0) hc'
    push_cast
    rw [hc', mul_div_mul_right _ _ hcn]
    exact (Rat.num_div_den q).symm

/-- A reduced fraction terminates exactly when its denominator has no primes other than 2 and 5. -/
theorem terminating_iff_two_five (q : ℚ) :
    Terminating q ↔ ∃ m n : ℕ, q.den = 2^m*5^n := by
  rw [terminating_iff_den_dvd]
  constructor
  · rintro ⟨k, hk⟩
    rw [show (10:ℕ) = 2*5 by decide, mul_pow] at hk
    obtain ⟨d,e,hd,he,hde⟩ := exists_dvd_and_dvd_of_dvd_mul hk
    obtain ⟨m,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    obtain ⟨n,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp he
    exact ⟨m,n,hde⟩
  · rintro ⟨m,n,h⟩
    refine ⟨m+n, 2^n*5^m, ?_⟩
    rw [h, show (10:ℕ) = 2*5 by decide, mul_pow, pow_add, pow_add]
    ac_rfl

theorem exercise01_subring_not_field : ¬ IsField decimalSubring := by
  intro h
  let x : decimalSubring := ⟨3, ⟨3,0,by norm_num⟩⟩
  have hx : x ≠ 0 := by
    intro he
    have := congrArg (fun y : decimalSubring => (y : ℚ)) he
    norm_num [x] at this
  obtain ⟨z, hz⟩ := h.mul_inv_cancel hx
  have he : (3:ℚ)*(z:ℚ) = 1 := congrArg (fun y : decimalSubring => (y : ℚ)) hz
  have he' : (z:ℚ) = (3:ℚ)⁻¹ := by
    rw [inv_eq_one_div]
    exact (eq_div_iff (by norm_num : (3:ℚ) ≠ 0)).mpr (by simpa [mul_comm] using he)
  exact exercise01_decimal_not_field (he' ▸ z.property)

/-- Long division for a positive denominator uses decimal remainders in a finite set. -/
def decimalRemainder (a b : ℕ) : ℕ → ℕ
  | 0 => a % b
  | n+1 => (10 * decimalRemainder a b n) % b

def decimalDigit (a b n : ℕ) : ℕ := 10 * decimalRemainder a b n / b

theorem rational_decimal_eventually_periodic (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ∃ i j : ℕ, i < j ∧ ∀ k, decimalDigit a b (i+k) = decimalDigit a b (j+k) := by
  have hr (n : ℕ) : decimalRemainder a b n < b := by
    cases n <;> exact Nat.mod_lt _ hb
  let f : ℕ → Fin b := fun n => ⟨decimalRemainder a b n, hr n⟩
  have h := not_injective_infinite_finite f
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i,j,hij,hne⟩ := h
  have digits {i j : ℕ} (hij : f i = f j) (k : ℕ) :
      decimalDigit a b (i+k) = decimalDigit a b (j+k) := by
    have equalRemainders (k : ℕ) : decimalRemainder a b (i+k) = decimalRemainder a b (j+k) := by
      induction k with
      | zero => exact congrArg Fin.val hij
      | succ k ih => exact congrArg (fun x : ℕ => (10*x)%b) ih
    simp only [decimalDigit, equalRemainders k]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i,j,h,digits hij⟩
  · exact ⟨j,i,h,digits hij.symm⟩

theorem irrational_dense_in_reals {a b : ℝ} (h : a < b) :
    ∃ r, Irrational r ∧ a < r ∧ r < b := exists_irrational_btwn h

/-- Bounded order-connected sets contain the open interval between their endpoints. -/
theorem interval_between_bounds {s : Set ℝ} (hs : s.Nonempty)
    (hc : s.OrdConnected) (hl : BddBelow s) (hu : BddAbove s) :
    Ioo (sInf s) (sSup s) ⊆ s ∧ s ⊆ Icc (sInf s) (sSup s) := by
  refine ⟨?_, fun x hx => ⟨csInf_le hl hx, le_csSup hu hx⟩⟩
  intro x hx
  obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hs hx.1
  obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup hs hx.2
  exact hc.out ha hb ⟨hax.le, hxb.le⟩

/-! ## Dedekind upper cuts -/

/-- Definition 6.23, using the book's upper-set convention. -/
structure DedekindUpperCut where
  carrier : Set ℚ
  nonempty : carrier.Nonempty
  proper : carrier ≠ Set.univ
  upward : ∀ ⦃a b : ℚ⦄, a ∈ carrier → a ≤ b → b ∈ carrier
  noMinimum : ∀ ⦃b : ℚ⦄, b ∈ carrier → ∃ a ∈ carrier, a < b

/-- The order on upper cuts is reverse inclusion. -/
def UpperCutLE (A B : DedekindUpperCut) : Prop := B.carrier ⊆ A.carrier

/-- A rational induces the open rational ray strictly above it. -/
def rationalUpperCut (x : ℚ) : DedekindUpperCut where
  carrier := Set.Ioi x
  nonempty := ⟨x + 1, by simp [Set.mem_Ioi]⟩
  proper := by
    intro h
    have hx : x ∈ Set.Ioi x := h.symm ▸ Set.mem_univ x
    exact (lt_irrefl x) hx
  upward := by
    intro a b ha hab
    exact (show x < a from ha).trans_le hab
  noMinimum := by
    intro b hb
    obtain ⟨a, hxa, hab⟩ := exists_between (show x < b from hb)
    exact ⟨a, hxa, hab⟩

theorem rationalUpperCut_le_iff {x y : ℚ} :
    UpperCutLE (rationalUpperCut x) (rationalUpperCut y) ↔ x ≤ y := by
  constructor
  · intro h
    by_contra! hyx
    obtain ⟨q, hyq, hqx⟩ := exists_between hyx
    exact (not_lt_of_ge hqx.le) (h hyq)
  · intro h q hq
    exact h.trans_lt hq

/-- The raw intersection in Exercise 6.24 can have a least element. The family
of rational cuts indexed by all negative rationals has intersection `[0, ∞)`. -/
theorem cutIntersection_counterexample :
    ∃ C : Set DedekindUpperCut,
      C.Nonempty ∧
      (∃ U, ∀ A ∈ C, UpperCutLE A U) ∧
      {q : ℚ | ∀ A ∈ C, q ∈ A.carrier} = Set.Ici 0 ∧
      ¬ ∃ A : DedekindUpperCut, A.carrier = {q : ℚ | ∀ B ∈ C, q ∈ B.carrier} := by
  let C : Set DedekindUpperCut := {A | ∃ x : ℚ, x < 0 ∧ A = rationalUpperCut x}
  have hIntersection : {q : ℚ | ∀ A ∈ C, q ∈ A.carrier} = Set.Ici 0 := by
    ext q
    change (∀ A ∈ C, q ∈ A.carrier) ↔ 0 ≤ q
    constructor
    · intro h
      by_contra! hq
      exact (lt_irrefl q) (h (rationalUpperCut q) ⟨q, hq, rfl⟩)
    · rintro hq A ⟨x, hx, rfl⟩
      exact hx.trans_le hq
  refine ⟨C, ⟨rationalUpperCut (-1), ⟨-1, by norm_num, rfl⟩⟩,
    ⟨rationalUpperCut 0, ?_⟩, hIntersection, ?_⟩
  · rintro A ⟨x, hx, rfl⟩
    exact rationalUpperCut_le_iff.mpr hx.le
  · rintro ⟨A, hA⟩
    rw [hIntersection] at hA
    have h0 : (0 : ℚ) ∈ A.carrier := by rw [hA]; exact Set.mem_Ici.mpr le_rfl
    obtain ⟨q, hq, hq0⟩ := A.noMinimum h0
    rw [hA] at hq
    exact (not_lt_of_ge hq) hq0

/-- Corrected Exercise 6.24. Keep a rational from the intersection only if the
intersection also contains a smaller rational. This deletes a minimum if one exists. -/
theorem cutSupremum (C : Set DedekindUpperCut) (hC : C.Nonempty)
    (hBound : ∃ U, ∀ A ∈ C, UpperCutLE A U) :
    ∃ S : DedekindUpperCut,
      S.carrier = {q | ∃ r : ℚ, r < q ∧ ∀ A ∈ C, r ∈ A.carrier} ∧
      (∀ A ∈ C, UpperCutLE A S) ∧
      (∀ U, (∀ A ∈ C, UpperCutLE A U) → UpperCutLE S U) := by
  let carrier : Set ℚ := {q | ∃ r : ℚ, r < q ∧ ∀ A ∈ C, r ∈ A.carrier}
  have hNonempty : carrier.Nonempty := by
    obtain ⟨U, hU⟩ := hBound
    obtain ⟨q, hq⟩ := U.nonempty
    obtain ⟨r, hrU, hrq⟩ := U.noMinimum hq
    exact ⟨q, ⟨r, hrq, fun A hA => hU A hA hrU⟩⟩
  have hProper : carrier ≠ Set.univ := by
    intro h
    obtain ⟨A, hA⟩ := hC
    apply A.proper
    apply Set.eq_univ_of_forall
    intro q
    have hq : q ∈ carrier := h.symm ▸ Set.mem_univ q
    obtain ⟨r, hrq, hr⟩ := hq
    exact A.upward (hr A hA) hrq.le
  let S : DedekindUpperCut := {
    carrier := carrier
    nonempty := hNonempty
    proper := hProper
    upward := by
      rintro a b ⟨r, hra, hr⟩ hab
      exact ⟨r, hra.trans_le hab, hr⟩
    noMinimum := by
      rintro q ⟨r, hrq, hr⟩
      obtain ⟨w, hrw, hwq⟩ := exists_between hrq
      exact ⟨w, ⟨r, hrw, hr⟩, hwq⟩ }
  refine ⟨S, rfl, ?_, ?_⟩
  · rintro A hA q ⟨r, hrq, hr⟩
    exact A.upward (hr A hA) hrq.le
  · intro U hU q hq
    obtain ⟨r, hr, hrq⟩ := U.noMinimum hq
    exact ⟨r, hrq, fun A hA => hU A hA hr⟩

theorem DedekindUpperCut.ext_carrier {A B : DedekindUpperCut}
    (h : A.carrier = B.carrier) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Each real number is represented by the strict rational upper cut it defines. -/
def realUpperCut (x : ℝ) : DedekindUpperCut where
  carrier := {q : ℚ | x < (q : ℝ)}
  nonempty := exists_rat_gt x
  proper := by
    intro h
    obtain ⟨q, hq⟩ := exists_rat_lt x
    have hq' : q ∈ {r : ℚ | x < (r : ℝ)} := h.symm ▸ Set.mem_univ q
    exact (not_lt_of_gt hq) hq'
  upward := by
    intro a b ha hab
    exact (show x < (a : ℝ) from ha).trans_le (Rat.cast_le.mpr hab)
  noMinimum := by
    intro b hb
    obtain ⟨a, hxa, hab⟩ := exists_rat_btwn (show x < (b : ℝ) from hb)
    exact ⟨a, hxa, Rat.cast_lt.mp hab⟩

theorem realUpperCut_le_iff {x y : ℝ} :
    UpperCutLE (realUpperCut x) (realUpperCut y) ↔ x ≤ y := by
  constructor
  · intro h
    by_contra! hyx
    obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hyx
    exact (not_lt_of_ge hqx.le) (h hyq)
  · intro h q hq
    exact h.trans_lt hq

theorem realUpperCut_injective : Function.Injective realUpperCut := by
  intro x y h
  have hxy : UpperCutLE (realUpperCut x) (realUpperCut y) := by rw [h]; exact Set.Subset.rfl
  have hyx : UpperCutLE (realUpperCut y) (realUpperCut x) := by rw [h]; exact Set.Subset.rfl
  exact le_antisymm (realUpperCut_le_iff.mp hxy) (realUpperCut_le_iff.mp hyx)

theorem realUpperCut_surjective : Function.Surjective realUpperCut := by
  intro A
  let values : Set ℝ := (Rat.cast : ℚ → ℝ) '' A.carrier
  have hne : values.Nonempty := A.nonempty.image _
  have hbdd : BddBelow values := by
    obtain ⟨r, hr⟩ : ∃ r : ℚ, r ∉ A.carrier := by
      by_contra! h
      exact A.proper (Set.eq_univ_of_forall h)
    refine ⟨(r : ℝ), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    apply Rat.cast_le.mpr
    by_contra! h
    exact hr (A.upward hq h.le)
  refine ⟨sInf values, DedekindUpperCut.ext_carrier ?_⟩
  ext q
  change sInf values < (q : ℝ) ↔ q ∈ A.carrier
  constructor
  · intro h
    by_contra hq
    have hbound : (q : ℝ) ≤ sInf values := by
      apply le_csInf hne
      rintro _ ⟨r, hr, rfl⟩
      apply Rat.cast_le.mpr
      by_contra! hlt
      exact hq (A.upward hr hlt.le)
    exact (not_lt_of_ge hbound) h
  · intro hq
    obtain ⟨r, hr, hrq⟩ := A.noMinimum hq
    exact (csInf_le hbdd ⟨r, hr, rfl⟩).trans_lt (Rat.cast_lt.mpr hrq)

noncomputable def realEquivDedekindUpperCut : ℝ ≃ DedekindUpperCut :=
  Equiv.ofBijective realUpperCut ⟨realUpperCut_injective, realUpperCut_surjective⟩

theorem realUpperCut_add (x y : ℝ) :
    (realUpperCut (x + y)).carrier =
      {q | ∃ a ∈ (realUpperCut x).carrier, ∃ b ∈ (realUpperCut y).carrier, a + b = q} := by
  ext q
  constructor
  · intro hq
    have h : x < (q : ℝ) - y := by
      have hq' : x + y < (q : ℝ) := hq
      linarith
    obtain ⟨a, hxa, haq⟩ := exists_rat_btwn h
    refine ⟨a, hxa, q - a, ?_, by ring⟩
    change y < ((q - a : ℚ) : ℝ)
    push_cast
    linarith
  · rintro ⟨a, ha, b, hb, rfl⟩
    change x + y < ((a + b : ℚ) : ℝ)
    push_cast
    exact add_lt_add ha hb

theorem realUpperCut_neg (x : ℝ) :
    (realUpperCut (-x)).carrier =
      {q | ∃ r : ℚ, q = -r ∧ ∃ t : ℚ, r < t ∧ t ∉ (realUpperCut x).carrier} := by
  ext q
  constructor
  · intro hq
    have hq' : -x < (q : ℝ) := hq
    have h : ((-q : ℚ) : ℝ) < x := by push_cast; linarith
    obtain ⟨t, hqt, htx⟩ := exists_rat_btwn h
    exact ⟨-q, by simp, t, Rat.cast_lt.mp hqt, not_lt_of_gt htx⟩
  · rintro ⟨r, rfl, t, hrt, ht⟩
    have htx : (t : ℝ) ≤ x := le_of_not_gt ht
    have hrx : (r : ℝ) < x := (Rat.cast_lt.mpr hrt).trans_le htx
    change -x < ((-r : ℚ) : ℝ)
    push_cast
    linarith

theorem realUpperCut_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (realUpperCut (x * y)).carrier =
      {q | ∃ a ∈ (realUpperCut x).carrier, ∃ b ∈ (realUpperCut y).carrier, a * b = q} := by
  ext q
  constructor
  · intro hq
    have h : x < (q : ℝ) / y := (lt_div_iff₀ hy).mpr hq
    obtain ⟨a, hxa, haq⟩ := exists_rat_btwn h
    have ha : 0 < (a : ℝ) := hx.trans hxa
    have haQ : 0 < a := by exact_mod_cast ha
    refine ⟨a, hxa, q / a, ?_, by field_simp [haQ.ne']⟩
    change y < (((q / a : ℚ)) : ℝ)
    push_cast
    exact (lt_div_iff₀ ha).mpr (by simpa [mul_comm] using (lt_div_iff₀ hy).mp haq)
  · rintro ⟨a, ha, b, hb, rfl⟩
    have ha' : x < (a : ℝ) := ha
    have hb' : y < (b : ℝ) := hb
    change x * y < ((a * b : ℚ) : ℝ)
    push_cast
    exact (mul_le_mul_of_nonneg_right ha'.le hy.le).trans_lt
      (mul_lt_mul_of_pos_left hb' (hx.trans ha'))

theorem realUpperCut_inv_pos {x : ℝ} (hx : 0 < x) :
    (realUpperCut x⁻¹).carrier =
      {q | ∃ r : ℚ, 0 < r ∧ q = r⁻¹ ∧
        ∃ t : ℚ, r < t ∧ t ∉ (realUpperCut x).carrier} := by
  ext q
  constructor
  · intro hq
    have hq' : x⁻¹ < (q : ℝ) := hq
    have hqpos : (0 : ℝ) < q := (inv_pos.mpr hx).trans hq'
    have hpos : (0 : ℚ) < q := by exact_mod_cast hqpos
    have h : ((q⁻¹ : ℚ) : ℝ) < x := by
      push_cast
      simpa using (inv_lt_inv₀ hqpos (inv_pos.mpr hx)).mpr hq'
    obtain ⟨t, hqt, htx⟩ := exists_rat_btwn h
    exact ⟨q⁻¹, inv_pos.mpr hpos, by simp, t, Rat.cast_lt.mp hqt, not_lt_of_gt htx⟩
  · rintro ⟨r, hr, rfl, t, hrt, ht⟩
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    have htx : (t : ℝ) ≤ x := le_of_not_gt ht
    have hrx : (r : ℝ) < x := (Rat.cast_lt.mpr hrt).trans_le htx
    change x⁻¹ < ((r⁻¹ : ℚ) : ℝ)
    push_cast
    exact (inv_lt_inv₀ hx hrpos).mpr hrx

end MathematicalLanguage.Chapter06
