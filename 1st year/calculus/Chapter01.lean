import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Pow

/-!
# Chapter 1. Basic Properties of Numbers

A Lean companion to Michael Spivak, *Calculus*, chapter 1, pp. 3–20.
The section and exercise numbers follow the attached chapter. The field and
order properties use Mathlib's structures, with no extra assumptions on ℝ.

Checked with Lean 4.28.0 and Mathlib v4.28.0. In a Mathlib v4.28.0 checkout,
run `lake exe cache get` and then `lake env lean /path/to/Chapter01.lean`.

Division exercises retain the source's nonzero-denominator conditions since
Lean defines division at zero. Problem 6(d) inherits the positive exponent
convention of 6(a). Problem 19 uses the one-sided inequality printed in the
chapter, so its equality case requires a nonnegative scalar.
-/

namespace Spivak.Calculus.Chapter01

open scoped BigOperators

section FieldLaws

variable {K : Type*} [Field K]

theorem p1 (a b c : K) : a + (b + c) = (a + b) + c := (add_assoc a b c).symm

theorem p2 (a : K) : a + 0 = a ∧ 0 + a = a := ⟨add_zero a, zero_add a⟩

theorem p3 (a : K) : a + -a = 0 ∧ -a + a = 0 := by simp

theorem p4 (a b : K) : a + b = b + a := add_comm a b

theorem p5 (a b c : K) : a * (b * c) = (a * b) * c := (mul_assoc a b c).symm

theorem p6 (a : K) : a * 1 = a ∧ 1 * a = a ∧ (1 : K) ≠ 0 := by simp

theorem p7 (a : K) (ha : a ≠ 0) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 := by simp [ha]

theorem p8 (a b : K) : a * b = b * a := mul_comm a b

theorem p9 (a b c : K) : a * (b + c) = a * b + a * c := mul_add a b c

theorem add_eq_self_iff (a x : K) : a + x = a ↔ x = 0 := by
  constructor
  · intro h
    calc
      x = -a + (a + x) := by simp [← add_assoc]
      _ = 0 := by rw [h, neg_add_cancel]
  · rintro rfl
    exact add_zero _

theorem mul_cancel (a b c : K) (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  calc
    b = a⁻¹ * (a * b) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = c := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]

theorem mul_zero_from_distributivity (a : K) : a * 0 = 0 := by
  apply (add_eq_self_iff (a * 0) (a * 0)).1
  rw [← p9, add_zero]

theorem neg_mul_from_distributivity (a b : K) : -a * b = -(a * b) := by
  have h : -a * b + a * b = 0 := by rw [← add_mul, neg_add_cancel, zero_mul]
  exact eq_neg_of_add_eq_zero_left h

theorem neg_mul_neg_from_distributivity (a b : K) : -a * -b = a * b := by
  rw [neg_mul_from_distributivity, mul_comm a (-b), neg_mul_from_distributivity,
    neg_neg, mul_comm]

end FieldLaws

section PositiveCone

variable {K : Type*} [Field K]

/-- The chapter's positivity assumptions, with all three cases disjoint. -/
structure PositiveCone (P : Set K) : Prop where
  trichotomy : ∀ a, a = 0 ∨ a ∈ P ∨ -a ∈ P
  zero_not_mem : (0 : K) ∉ P
  not_mem_neg : ∀ a, a ∈ P → -a ∉ P
  add_mem : ∀ {a b}, a ∈ P → b ∈ P → a + b ∈ P
  mul_mem : ∀ {a b}, a ∈ P → b ∈ P → a * b ∈ P

/-- Strict order defined by the positive difference. -/
def ConeLt (P : Set K) (a b : K) : Prop := b - a ∈ P

theorem coneLt_trichotomy {P : Set K} (h : PositiveCone P) (a b : K) :
    a = b ∨ ConeLt P a b ∨ ConeLt P b a := by
  rcases h.trichotomy (b - a) with hz | hp | hn
  · exact Or.inl (sub_eq_zero.mp hz).symm
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (by simpa [ConeLt, neg_sub] using hn))

theorem coneLt_irrefl {P : Set K} (h : PositiveCone P) (a : K) : ¬ ConeLt P a a := by
  simpa [ConeLt] using h.zero_not_mem

theorem coneLt_asymm {P : Set K} (h : PositiveCone P) {a b : K}
    (hab : ConeLt P a b) : ¬ ConeLt P b a := by
  simpa [ConeLt, neg_sub] using h.not_mem_neg (b - a) hab

theorem coneLt_add_right {P : Set K} {a b : K} (hab : ConeLt P a b) (c : K) :
    ConeLt P (a + c) (b + c) := by
  simpa [ConeLt, add_sub_add_right_eq_sub] using hab

theorem coneLt_trans {P : Set K} (h : PositiveCone P) {a b c : K}
    (hab : ConeLt P a b) (hbc : ConeLt P b c) : ConeLt P a c := by
  change c - a ∈ P
  rw [show c - a = (c - b) + (b - a) by ring]
  exact h.add_mem hbc hab

theorem cone_square_mem {P : Set K} (h : PositiveCone P) {a : K} (ha : a ≠ 0) :
    a ^ 2 ∈ P := by
  rcases h.trichotomy a with hz | hp | hn
  · exact (ha hz).elim
  · simpa [pow_two] using h.mul_mem hp hp
  · simpa [pow_two] using h.mul_mem hn hn

theorem cone_one_mem {P : Set K} (h : PositiveCone P) : (1 : K) ∈ P := by
  simpa using cone_square_mem h (one_ne_zero : (1 : K) ≠ 0)

theorem cone_two_ne_zero {P : Set K} (h : PositiveCone P) : (1 : K) + 1 ≠ 0 :=
  fun he => h.zero_not_mem (he ▸ h.add_mem (cone_one_mem h) (cone_one_mem h))

theorem cone_sub_eq_sub_reverse_iff {P : Set K} (hP : PositiveCone P) (a b : K) :
    a - b = b - a ↔ a = b := by
  constructor
  · intro h
    have hsum : a + a = b + b := by
      calc
        a + a = (a - b) + (a + b) := by ring
        _ = b + b := by rw [h]; ring
    apply mul_cancel (1 + 1) a b (cone_two_ne_zero hP)
    simpa only [add_mul, one_mul] using hsum
  · rintro rfl
    rfl

/-- Problem 8. Recover the positive cone from the four order laws. -/
theorem problem08 (lt : K → K → Prop)
    (tri : ∀ a b, a = b ∨ lt a b ∨ lt b a)
    (irrefl : ∀ a, ¬ lt a a)
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (translate : ∀ {a b}, lt a b → ∀ c, lt (a + c) (b + c))
    (scale : ∀ {a b c}, lt a b → lt 0 c → lt (a * c) (b * c)) :
    PositiveCone {a | lt 0 a} where
  trichotomy a := by
    rcases tri a 0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (by simpa using translate h (-a)))
    · exact Or.inr (Or.inl h)
  zero_not_mem := irrefl 0
  not_mem_neg a ha hn := by
    change lt 0 a at ha
    change lt 0 (-a) at hn
    have h : lt a 0 := by simpa using translate hn a
    exact irrefl 0 (trans ha h)
  add_mem := by
    intro a b ha hb
    change lt 0 a at ha
    change lt 0 b at hb
    change lt 0 (a + b)
    exact trans hb (by simpa using translate ha b)
  mul_mem := by
    intro a b ha hb
    change lt 0 a at ha
    change lt 0 b at hb
    change lt 0 (a * b)
    simpa using scale ha hb

end PositiveCone

theorem realPositiveCone : PositiveCone {x : ℝ | 0 < x} :=
  problem08 (· < ·) (fun a b => by rcases lt_trichotomy a b with h | h | h <;> tauto)
    lt_irrefl (fun h₁ h₂ => lt_trans h₁ h₂) (fun h c => add_lt_add_left h c)
    (fun h hc => mul_lt_mul_of_pos_right h hc)

theorem realConeLt (a b : ℝ) : ConeLt {x : ℝ | 0 < x} a b ↔ a < b := by
  change 0 < b - a ↔ a < b
  exact sub_pos

theorem sub_eq_sub_reverse_iff (a b : ℝ) : a - b = b - a ↔ a = b :=
  cone_sub_eq_sub_reverse_iff realPositiveCone a b

theorem quadratic_example (x : ℝ) : x ^ 2 - 3 * x + 2 = 0 ↔ x = 1 ∨ x = 2 := by
  rw [show x ^ 2 - 3 * x + 2 = (x - 1) * (x - 2) by ring, mul_eq_zero]
  simp [sub_eq_zero]

theorem abs_eq_by_sign (a : ℝ) : |a| = if 0 ≤ a then a else -a := by
  split_ifs with ha
  · exact abs_of_nonneg ha
  · exact abs_of_neg (lt_of_not_ge ha)

private theorem triangle_mixed (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) :
    |a + b| ≤ |a| + |b| := by
  rw [abs_of_nonneg ha, abs_of_nonpos hb]
  rcases le_total 0 (a + b) with hs | hs
  · rw [abs_of_nonneg hs]
    linarith
  · rw [abs_of_nonpos hs]
    linarith

/-- Theorem 1, following the chapter's proof by signs. -/
theorem theorem01_by_signs (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg (add_nonneg ha hb), abs_of_nonneg ha, abs_of_nonneg hb]
  · exact triangle_mixed a b ha hb
  · simpa only [add_comm] using triangle_mixed b a hb ha
  · rw [abs_of_nonpos (add_nonpos ha hb), abs_of_nonpos ha, abs_of_nonpos hb]
    linarith

/-- Theorem 1, following the chapter's proof by squaring. -/
theorem theorem01_by_squares (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  have hm : a * b ≤ |a| * |b| := by rw [← abs_mul]; exact le_abs_self _
  have hs : |a + b| ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [sq_abs]
    nlinarith only [hm, sq_abs a, sq_abs b]
  by_contra! h
  exact hs.not_gt
    (pow_lt_pow_left₀ h (add_nonneg (abs_nonneg a) (abs_nonneg b)) (by decide))

/-- Theorem 1, applying absolute-value bounds to both sides of the sum. -/
theorem theorem01 (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  apply abs_le.mpr
  constructor <;> linarith [neg_le_abs a, neg_le_abs b, le_abs_self a, le_abs_self b]

theorem theorem01_equality (a b : ℝ) :
    |a + b| = |a| + |b| ↔ (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  constructor
  · intro h
    rcases le_total 0 (a + b) with hs | hs
    · left
      rw [abs_of_nonneg hs] at h
      have ha : a = |a| := by linarith [le_abs_self a, le_abs_self b]
      have hb : b = |b| := by linarith [le_abs_self a, le_abs_self b]
      constructor <;> linarith [abs_nonneg a, abs_nonneg b]
    · right
      rw [abs_of_nonpos hs] at h
      have ha : -a = |a| := by linarith [neg_le_abs a, neg_le_abs b]
      have hb : -b = |b| := by linarith [neg_le_abs a, neg_le_abs b]
      constructor <;> linarith [abs_nonneg a, abs_nonneg b]
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · simp [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb)]
      ring

section Exercises

variable (a b c d x y z : ℝ)

theorem problem01_i (ha : a ≠ 0) (h : a * x = a) : x = 1 :=
  mul_cancel a x 1 ha (by simpa using h)

theorem problem01_ii : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring

theorem problem01_iii (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have h' : (x - y) * (x + y) = 0 := by rw [← problem01_ii, h, sub_self]
  rcases mul_eq_zero.mp h' with h' | h'
  · exact Or.inl (sub_eq_zero.mp h')
  · exact Or.inr (by linarith)

theorem problem01_iv : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring

theorem problem01_v (n : ℕ) :
    x ^ n - y ^ n = (x - y) * ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) := by
  rw [mul_comm]
  exact (geom_sum₂_mul x y n).symm

theorem problem01_vi : x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) := by ring

theorem problem01_vi_odd (n : ℕ) (hn : Odd n) :
    x ^ n + y ^ n = (x + y) * ∑ i ∈ Finset.range n, x ^ i * (-y) ^ (n - 1 - i) := by
  simpa [hn.neg_pow, sub_neg_eq_add] using problem01_v x (-y) n

/-- The cancelled factor vanishes even when the purported implication has a false conclusion. -/
theorem problem02 (h : x = y) :
    x - y = 0 ∧ (x + y) * (x - y) = y * (x - y) := by simp [h]

theorem problem02_counterexample :
    ∃ x y : ℝ, x = y ∧ (x + y) * (x - y) = y * (x - y) ∧ x + y ≠ y := by
  exact ⟨1, 1, rfl, by norm_num, by norm_num⟩

theorem problem03_i (hb : b ≠ 0) (hc : c ≠ 0) : a / b = (a * c) / (b * c) := by
  field_simp

theorem problem03_ii (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + b * c) / (b * d) := by
  field_simp

theorem problem03_iii (_ha : a ≠ 0) (_hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  simp [mul_inv_rev, mul_comm]

theorem problem03_iv (_hb : b ≠ 0) (_hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (d * b) := by rw [div_mul_div_comm, mul_comm b d]

theorem problem03_v (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  field_simp

theorem problem03_vi (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = b * c := by
  rw [div_eq_div_iff hb hd, mul_comm c b]

theorem problem03_vi_swap (ha : a ≠ 0) (hb : b ≠ 0) :
    a / b = b / a ↔ a = b ∨ a = -b := by
  rw [div_eq_div_iff hb ha]
  constructor
  · intro h
    apply problem01_iii
    simpa [pow_two] using h
  · rintro (rfl | h)
    · rfl
    · rw [h]
      ring

theorem problem04_i : 4 - x < 3 - 2 * x ↔ x < -1 := by constructor <;> intro h <;> linarith

theorem problem04_ii : 5 - x ^ 2 < 8 := by nlinarith [sq_nonneg x]

theorem problem04_iii : 5 - x ^ 2 < -2 ↔ x < -√7 ∨ √7 < x := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have hroot := Real.sqrt_nonneg (7 : ℝ)
  have h : 5 - x ^ 2 < -2 ↔ 0 < (x - √7) * (x + √7) := by
    constructor <;> intro h <;> nlinarith
  rw [h, mul_pos_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; constructor <;> linarith
    · left; constructor <;> linarith

private theorem outside_roots (l r : ℝ) (h : l ≤ r) :
    0 < (x - l) * (x - r) ↔ x < l ∨ r < x := by
  rw [mul_pos_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · right; linarith
    · left; linarith
  · rintro (h' | h')
    · right; constructor <;> linarith
    · left; constructor <;> linarith

theorem problem04_iv : 0 < (x - 1) * (x - 3) ↔ x < 1 ∨ 3 < x :=
  outside_roots x 1 3 (by norm_num)

theorem problem04_v : 0 < x ^ 2 - 2 * x + 2 := by nlinarith [sq_nonneg (x - 1)]

theorem problem04_vi :
    2 < x ^ 2 + x + 1 ↔ x < (-1 - √5) / 2 ∨ (-1 + √5) / 2 < x := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have he : x ^ 2 + x + 1 - 2 = (x - (-1 - √5) / 2) * (x - (-1 + √5) / 2) := by
    nlinarith
  rw [← sub_pos, he, outside_roots x _ _ (by linarith [Real.sqrt_nonneg (5 : ℝ)])]

theorem problem04_vii : 16 < x ^ 2 - x + 10 ↔ x < -2 ∨ 3 < x := by
  rw [← sub_pos, show x ^ 2 - x + 10 - 16 = (x - (-2)) * (x - 3) by ring]
  exact outside_roots x (-2) 3 (by norm_num)

theorem problem04_viii : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (x + 1 / 2)]

theorem problem04_ix :
    0 < (x - Real.pi) * (x + 5) * (x - 3) ↔ (-5 < x ∧ x < 3) ∨ Real.pi < x := by
  have hp := Real.pi_gt_three
  rw [mul_pos_iff, mul_pos_iff, mul_neg_iff]
  constructor
  · rintro (⟨(⟨h₁, h₂⟩ | ⟨h₁, h₂⟩), h₃⟩ | ⟨(⟨h₁, h₂⟩ | ⟨h₁, h₂⟩), h₃⟩)
    · right; linarith
    · exfalso; linarith
    · exfalso; linarith
    · left; constructor <;> linarith
  · rintro (⟨h₁, h₂⟩ | h₁)
    · exact Or.inr ⟨Or.inr ⟨by linarith, by linarith⟩, by linarith⟩
    · exact Or.inl ⟨Or.inl ⟨by linarith, by linarith⟩, by linarith⟩

theorem problem04_x :
    0 < (x - (2 : ℝ) ^ (1 / 3 : ℝ)) * (x - √2) ↔
      x < (2 : ℝ) ^ (1 / 3 : ℝ) ∨ √2 < x := by
  apply outside_roots
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)).le

theorem problem04_xi : (2 : ℝ) ^ x < 8 ↔ x < 3 := by
  have h : StrictMono (fun t : ℝ => (2 : ℝ) ^ t) :=
    fun _ _ ht => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ht
  have h₈ : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  exact h₈ ▸ h.lt_iff_lt (a := x) (b := 3)

theorem problem04_xii : x + (3 : ℝ) ^ x < 4 ↔ x < 1 := by
  have h : StrictMono (fun t : ℝ => t + (3 : ℝ) ^ t) :=
    fun _ _ ht => add_lt_add ht (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ht)
  have h₄ : (1 : ℝ) + (3 : ℝ) ^ (1 : ℝ) = 4 := by norm_num
  have hh := h.lt_iff_lt (a := x) (b := 1)
  change x + (3 : ℝ) ^ x < 1 + (3 : ℝ) ^ (1 : ℝ) ↔ x < 1 at hh
  rwa [h₄] at hh

theorem problem04_xiii (hx : x ≠ 0) (hx₁ : x ≠ 1) :
    0 < 1 / x + 1 / (1 - x) ↔ 0 < x ∧ x < 1 := by
  have hn : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx₁)
  rw [show 1 / x + 1 / (1 - x) = 1 / (x * (1 - x)) by field_simp; ring,
    div_pos_iff, mul_pos_iff]
  constructor
  · rintro (⟨_, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)⟩ | ⟨h, _⟩)
    · exact ⟨h₁, by linarith⟩
    · exfalso; linarith
    · norm_num at h
  · rintro ⟨h₁, h₂⟩
    exact Or.inl ⟨by norm_num, Or.inl ⟨h₁, by linarith⟩⟩

theorem problem04_xiv (_hx : x ≠ -1) :
    0 < (x - 1) / (x + 1) ↔ x < -1 ∨ 1 < x := by
  rw [div_pos_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; constructor <;> linarith
    · left; constructor <;> linarith

theorem problem05_i (h : a < b) (h' : c < d) : a + c < b + d := add_lt_add h h'

theorem problem05_ii (h : a < b) : -b < -a := neg_lt_neg h

theorem problem05_iii (h : a < b) (h' : d < c) : a - c < b - d := sub_lt_sub h h'

theorem problem05_iv (h : a < b) (hc : 0 < c) : a * c < b * c :=
  mul_lt_mul_of_pos_right h hc

theorem problem05_v (h : a < b) (hc : c < 0) : b * c < a * c :=
  mul_lt_mul_of_neg_right h hc

theorem problem05_vi (h : 1 < a) : a < a ^ 2 := by
  simpa [pow_two] using mul_lt_mul_of_pos_right h (by linarith : 0 < a)

theorem problem05_vii (ha : 0 < a) (h : a < 1) : a ^ 2 < a := by
  simpa [pow_two] using mul_lt_mul_of_pos_right h ha

theorem problem05_viii (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (hcd : c < d) :
    a * c < b * d := by
  calc
    a * c ≤ a * d := mul_le_mul_of_nonneg_left hcd.le ha
    _ < b * d := mul_lt_mul_of_pos_right hab (hc.trans_lt hcd)

theorem problem05_ix (ha : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by
  simpa [pow_two] using problem05_viii a b a b ha h ha h

theorem problem05_x (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra! h'
  rcases h'.eq_or_lt with he | hlt
  · exact h.ne (congrArg (fun t : ℝ => t ^ 2) he.symm)
  · exact h.asymm (problem05_ix b a hb hlt)

theorem problem06_a {n : ℕ} (hn : 0 < n) (hx : 0 ≤ x) (h : x < y) : x ^ n < y ^ n :=
  pow_lt_pow_left₀ h hx hn.ne'

theorem problem06_b {n : ℕ} (hn : Odd n) (h : x < y) : x ^ n < y ^ n :=
  hn.strictMono_pow h

theorem problem06_c {n : ℕ} (hn : Odd n) (h : x ^ n = y ^ n) : x = y :=
  hn.strictMono_pow.injective h

theorem problem06_d {n : ℕ} (hn : 0 < n) (he : Even n) :
    x ^ n = y ^ n ↔ x = y ∨ x = -y := by
  rw [pow_eq_pow_iff_of_ne_zero hn.ne']
  simp [he]

theorem problem07 (ha : 0 < a) (hab : a < b) :
    a < √(a * b) ∧ √(a * b) < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have hs := Real.sq_sqrt (mul_nonneg ha.le (ha.trans hab).le)
  have hr := Real.sqrt_nonneg (a * b)
  have hm : 0 < (a + b) / 2 := by linarith
  have hpos := mul_pos ha (sub_pos.mpr hab)
  have hdiff := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne)
  exact ⟨problem05_x a _ ha.le hr (by nlinarith),
    problem05_x _ _ hr hm.le (by nlinarith), by linarith⟩

theorem problem07_nonstrict (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ (a + b) / 2 := by
  have hs := Real.sq_sqrt (mul_nonneg ha hb)
  have hr := Real.sqrt_nonneg (a * b)
  have hm : 0 ≤ (a + b) / 2 := by linarith
  by_contra! h
  have := problem05_ix _ _ hm h
  nlinarith [sq_nonneg (a - b)]

theorem problem09_i : |√2 + √3 - √5 + √7| = √2 + √3 - √5 + √7 := by
  have h : √(5 : ℝ) ≤ √7 := Real.sqrt_le_sqrt (by norm_num)
  exact abs_of_nonneg (by linarith [Real.sqrt_nonneg (2 : ℝ), Real.sqrt_nonneg (3 : ℝ)])

theorem problem09_ii : |(|a + b| - |a| - |b|)| = |a| + |b| - |a + b| := by
  rw [abs_of_nonpos (by linarith [theorem01 a b])]
  ring

theorem problem09_iii : |(|a + b| + |c| - |a + b + c|)| = |a + b| + |c| - |a + b + c| :=
  abs_of_nonneg (sub_nonneg.mpr (theorem01 (a + b) c))

theorem problem09_iv : |x ^ 2 - 2 * x * y + y ^ 2| = (x - y) ^ 2 := by
  rw [show x ^ 2 - 2 * x * y + y ^ 2 = (x - y) ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]

theorem problem09_v : |(|√2 + √3| - |√5 - √7|)| = √2 + √3 + √5 - √7 := by
  have h₁ : √(5 : ℝ) ≤ √7 := Real.sqrt_le_sqrt (by norm_num)
  have h₂ : √(7 : ℝ) < 3 := by
    calc
      √(7 : ℝ) < √9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 3 := by norm_num
  have h₃ : (1 : ℝ) ≤ √2 := by simp
  have h₄ : (1 : ℝ) ≤ √5 := by simp
  have h₅ : (1 : ℝ) ≤ √3 := by simp
  rw [abs_of_nonneg (by linarith : 0 ≤ √(2 : ℝ) + √3),
    abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonneg (by linarith)]
  ring

theorem problem10_i :
    |a + b| - |b| =
      if 0 ≤ a + b then (if 0 ≤ b then a else a + 2 * b)
      else (if 0 ≤ b then -a - 2 * b else -a) := by
  by_cases h : 0 ≤ a + b <;> by_cases hb : 0 ≤ b <;>
    simp [h, hb, abs_of_nonneg, abs_of_neg, lt_of_not_ge] <;> ring

theorem problem10_ii :
    |(|x| - 1)| =
      if x < -1 then -x - 1 else if x < 0 then 1 + x else if x ≤ 1 then 1 - x else x - 1 := by
  by_cases h₁ : x < -1
  · rw [if_pos h₁, abs_of_neg (show x < 0 by linarith), abs_of_nonneg (by linarith)]
  · rw [if_neg h₁]
    by_cases h₂ : x < 0
    · rw [if_pos h₂, abs_of_neg h₂, abs_of_nonpos (by linarith)]
      ring
    · rw [if_neg h₂, abs_of_nonneg (le_of_not_gt h₂)]
      by_cases h₃ : x ≤ 1
      · rw [if_pos h₃, abs_of_nonpos (sub_nonpos.mpr h₃)]
        ring
      · rw [if_neg h₃, abs_of_nonneg (by linarith)]

theorem problem10_iii : |x| - |x ^ 2| = if 0 ≤ x then x - x ^ 2 else -x - x ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg x)]
  by_cases h : 0 ≤ x
  · rw [if_pos h, abs_of_nonneg h]
  · rw [if_neg h, abs_of_neg (lt_of_not_ge h)]

theorem problem10_iv : a - |(a - |a|)| = if 0 ≤ a then a else 3 * a := by
  by_cases h : 0 ≤ a
  · simp [h, abs_of_nonneg h]
  · rw [if_neg h, abs_of_neg (lt_of_not_ge h), abs_of_nonpos (by linarith)]
    ring

theorem problem11_i : |x - 3| = 8 ↔ x = -5 ∨ x = 11 := by
  constructor
  · intro h
    rcases le_total 0 (x - 3) with hs | hs
    · right; rw [abs_of_nonneg hs] at h; linarith
    · left; rw [abs_of_nonpos hs] at h; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem problem11_ii : |x - 3| < 8 ↔ -5 < x ∧ x < 11 := by
  rw [abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem problem11_iii : |x + 4| < 2 ↔ -6 < x ∧ x < -2 := by
  rw [abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem problem11_iv : 1 < |x - 1| + |x - 2| ↔ x < 1 ∨ 2 < x := by
  constructor
  · intro h
    by_contra! hn
    rw [abs_of_nonneg (sub_nonneg.mpr hn.1), abs_of_nonpos (sub_nonpos.mpr hn.2)] at h
    linarith
  · rintro (h | h)
    · linarith [neg_le_abs (x - 1), neg_le_abs (x - 2)]
    · linarith [le_abs_self (x - 1), le_abs_self (x - 2)]

theorem problem11_v_bound : 2 ≤ |x - 1| + |x + 1| := by
  linarith [neg_le_abs (x - 1), le_abs_self (x + 1)]

theorem problem11_v : ¬ |x - 1| + |x + 1| < 2 := not_lt_of_ge (problem11_v_bound x)

theorem problem11_vi : ¬ |x - 1| + |x + 1| < 1 := by
  linarith [problem11_v_bound x]

theorem problem11_vii : |x - 1| * |x + 1| = 0 ↔ x = 1 ∨ x = -1 := by
  rw [mul_eq_zero]
  simp only [abs_eq_zero, sub_eq_zero, eq_neg_iff_add_eq_zero]

theorem problem11_viii :
    |x - 1| * |x + 2| = 3 ↔ x = (-1 - √21) / 2 ∨ x = (-1 + √21) / 2 := by
  rw [← abs_mul]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num)
  have he : (x - 1) * (x + 2) - 3 = (x - (-1 - √21) / 2) * (x - (-1 + √21) / 2) := by
    nlinarith
  have hneg : -3 < (x - 1) * (x + 2) := by nlinarith [sq_nonneg (x + 1 / 2)]
  have hiff : |(x - 1) * (x + 2)| = 3 ↔ (x - 1) * (x + 2) - 3 = 0 := by
    constructor
    · intro h
      rcases le_total 0 ((x - 1) * (x + 2)) with hh | hh
      · rw [abs_of_nonneg hh] at h
        linarith
      · rw [abs_of_nonpos hh] at h
        linarith
    · intro h
      rw [show (x - 1) * (x + 2) = 3 by linarith, abs_of_pos (by norm_num)]
  rw [hiff, he, mul_eq_zero]
  simp only [sub_eq_zero]

theorem problem12_i : |x * y| = |x| * |y| := abs_mul x y

theorem problem12_ii (_hx : x ≠ 0) : |1 / x| = 1 / |x| := by simp

theorem problem12_iii (_hy : y ≠ 0) : |x| / |y| = |x / y| := (abs_div x y).symm

theorem problem12_iv : |x - y| ≤ |x| + |y| := by simpa [sub_eq_add_neg] using theorem01 x (-y)

theorem problem12_v : |x| - |y| ≤ |x - y| := by
  have h := theorem01 (x - y) y
  rw [sub_add_cancel] at h
  linarith

theorem problem12_vi : |(|x| - |y|)| ≤ |x - y| := by
  rw [abs_le]
  have h := problem12_v y x
  rw [abs_sub_comm y x] at h
  exact ⟨by linarith, problem12_v x y⟩

theorem problem12_vii : |x + y + z| ≤ |x| + |y| + |z| := by
  linarith [theorem01 (x + y) z, theorem01 x y]

theorem problem12_vii_equality :
    |x + y + z| = |x| + |y| + |z| ↔
      (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0) := by
  constructor
  · intro h
    rcases le_total 0 (x + y + z) with hs | hs
    · left
      rw [abs_of_nonneg hs] at h
      refine ⟨?_, ?_, ?_⟩ <;>
        linarith [le_abs_self x, le_abs_self y, le_abs_self z,
          abs_nonneg x, abs_nonneg y, abs_nonneg z]
    · right
      rw [abs_of_nonpos hs] at h
      refine ⟨?_, ?_, ?_⟩ <;>
        linarith [neg_le_abs x, neg_le_abs y, neg_le_abs z,
          abs_nonneg x, abs_nonneg y, abs_nonneg z]
  · rintro (⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩)
    · simp [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz,
        abs_of_nonneg (add_nonneg (add_nonneg hx hy) hz)]
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos hz,
        abs_of_nonpos (add_nonpos (add_nonpos hx hy) hz)]
      ring

theorem problem13_max : max x y = (x + y + |y - x|) / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

theorem problem13_min : min x y = (x + y - |y - x|) / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

theorem problem13_max_three :
    max x (max y z) =
      (x + (y + z + |z - y|) / 2 + |(y + z + |z - y|) / 2 - x|) / 2 := by
  rw [problem13_max x (max y z), problem13_max y z]

theorem problem13_min_three :
    min x (min y z) =
      (x + (y + z - |z - y|) / 2 - |(y + z - |z - y|) / 2 - x|) / 2 := by
  rw [problem13_min x (min y z), problem13_min y z]

theorem problem14_a : |a| = |-a| := (abs_neg a).symm

theorem problem14_b : (-b ≤ a ∧ a ≤ b) ↔ |a| ≤ b := abs_le.symm

theorem problem14_b_bounds : -|a| ≤ a ∧ a ≤ |a| := (problem14_b a |a|).mpr le_rfl

theorem problem14_c : |a + b| ≤ |a| + |b| := by
  obtain ⟨ha, ha'⟩ := problem14_b_bounds a
  obtain ⟨hb, hb'⟩ := problem14_b_bounds b
  exact (problem14_b _ _).mp ⟨by linarith, by linarith⟩

private theorem quadratic_positive (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + x * y + y ^ 2 := by
  rcases h with hx | hy
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y, sq_nonneg (x + y)]
  · nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy, sq_nonneg (x + y)]

theorem problem15_quadratic (h : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 + x * y + y ^ 2 :=
  quadratic_positive x y h

theorem problem15_quartic (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4 := by
  have h₁ := mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg (x + y))
  have h₂ : 0 < x ^ 4 + y ^ 4 := by
    rcases h with hx | hy
    · nlinarith [sq_pos_of_ne_zero (pow_ne_zero 2 hx), sq_nonneg (y ^ 2)]
    · nlinarith [sq_nonneg (x ^ 2), sq_pos_of_ne_zero (pow_ne_zero 2 hy)]
  nlinarith only [h₁, h₂]


theorem problem16_a_square : (x + y) ^ 2 = x ^ 2 + y ^ 2 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    exact mul_eq_zero.mp (by nlinarith : x * y = 0)
  · rintro (rfl | rfl) <;> simp

theorem problem16_a_cube : (x + y) ^ 3 = x ^ 3 + y ^ 3 ↔ x = 0 ∨ y = 0 ∨ x = -y := by
  constructor
  · intro h
    have hp : x * y * (x + y) = 0 := by nlinarith
    simpa [mul_eq_zero, eq_neg_iff_add_eq_zero, or_assoc] using hp
  · rintro (rfl | rfl | h)
    · simp
    · simp
    · rw [h]
      ring

theorem problem16_b (h : x ≠ 0 ∨ y ≠ 0) : 0 < 4 * x ^ 2 + 6 * x * y + 4 * y ^ 2 := by
  rcases h with hx | hy
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y, sq_nonneg (x + y)]
  · nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy, sq_nonneg (x + y)]

theorem problem16_c : (x + y) ^ 4 = x ^ 4 + y ^ 4 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_contra! hn
    have hf : x * y * (4 * x ^ 2 + 6 * x * y + 4 * y ^ 2) = 0 := by linarith only [h]
    exact (mul_ne_zero (mul_ne_zero hn.1 hn.2) (problem16_b x y (Or.inl hn.1)).ne') hf
  · rintro (rfl | rfl) <;> simp

theorem problem16_d : (x + y) ^ 5 = x ^ 5 + y ^ 5 ↔ x = 0 ∨ y = 0 ∨ x = -y := by
  constructor
  · intro h
    by_contra! hn
    have hf : x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linarith only [h]
    have hs : x + y ≠ 0 := by
      intro hs
      exact hn.2.2 (by linarith)
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hn.1 hn.2.1) hs)
      (quadratic_positive x y (Or.inl hn.1)).ne') hf
  · rintro (rfl | rfl | h)
    · simp
    · simp
    · rw [h]
      ring

theorem problem17_a :
    (∀ x : ℝ, 23 / 8 ≤ 2 * x ^ 2 - 3 * x + 4) ∧
      2 * (3 / 4 : ℝ) ^ 2 - 3 * (3 / 4) + 4 = 23 / 8 := by
  refine ⟨fun x => ?_, by norm_num⟩
  nlinarith [sq_nonneg (x - 3 / 4)]

theorem problem17_b :
    (∀ x y : ℝ, -9 / 4 ≤ x ^ 2 - 3 * x + 2 * y ^ 2 + 4 * y + 2) ∧
    (3 / 2 : ℝ) ^ 2 - 3 * (3 / 2) + 2 * (-1 : ℝ) ^ 2 + 4 * (-1) + 2 = -9 / 4 := by
  refine ⟨fun x y => ?_, by norm_num⟩
  nlinarith [sq_nonneg (x - 3 / 2), sq_nonneg (y + 1)]

theorem problem17_c :
    (∀ x y : ℝ, 2 ≤ x ^ 2 + 4 * x * y + 5 * y ^ 2 - 4 * x - 6 * y + 7) ∧
    (4 : ℝ) ^ 2 + 4 * 4 * (-1) + 5 * (-1 : ℝ) ^ 2 - 4 * 4 - 6 * (-1) + 7 = 2 := by
  refine ⟨fun x y => ?_, by norm_num⟩
  nlinarith [sq_nonneg (x + 2 * y - 2), sq_nonneg (y + 1)]

theorem problem18_a (h : 0 ≤ b ^ 2 - 4 * c) :
    let u := (-b + √(b ^ 2 - 4 * c)) / 2
    let v := (-b - √(b ^ 2 - 4 * c)) / 2
    u ^ 2 + b * u + c = 0 ∧ v ^ 2 + b * v + c = 0 := by
  dsimp
  have hs := Real.sq_sqrt h
  constructor <;> nlinarith only [hs]

theorem problem18_b (h : b ^ 2 - 4 * c < 0) : 0 < x ^ 2 + b * x + c := by
  nlinarith [sq_nonneg (x + b / 2)]

theorem problem18_c (h : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 + x * y + y ^ 2 := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := h.resolve_right (fun hn => hn hy)
    simpa [hy] using sq_pos_of_ne_zero hx
  · have hp := problem18_b 1 1 (x / y) (by norm_num)
    have hm := mul_pos (sq_pos_of_ne_zero hy) hp
    convert hm using 1
    field_simp

theorem problem18_d (α : ℝ) :
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x ^ 2 + α * x * y + y ^ 2) ↔ -2 < α ∧ α < 2 := by
  constructor
  · intro h
    have hl := h 1 1 (Or.inl (by norm_num))
    have hr := h 1 (-1) (Or.inl (by norm_num))
    constructor <;> linarith
  · rintro ⟨hl, hr⟩ x y h
    by_cases hy : y = 0
    · simpa [hy] using sq_pos_of_ne_zero (h.resolve_right (fun hn => hn hy))
    have hdisc : α ^ 2 - 4 * 1 < 0 := by nlinarith [mul_pos (by linarith : 0 < α + 2) (by linarith : 0 < 2 - α)]
    have hm := mul_pos (sq_pos_of_ne_zero hy) (problem18_b α 1 (x / y) hdisc)
    convert hm using 1
    field_simp

theorem problem18_e (ha : 0 < a) :
    (∀ x : ℝ, c - b ^ 2 / (4 * a) ≤ a * x ^ 2 + b * x + c) ∧
    (let x := -b / (2 * a); a * x ^ 2 + b * x + c = c - b ^ 2 / (4 * a)) := by
  have complete (t : ℝ) :
      a * t ^ 2 + b * t + c = a * (t + b / (2 * a)) ^ 2 + (c - b ^ 2 / (4 * a)) := by
    field_simp [ha.ne']
    ring
  constructor
  · intro x
    rw [complete]
    linarith [mul_nonneg ha.le (sq_nonneg (x + b / (2 * a)))]
  · dsimp
    rw [complete, neg_div]
    simp

theorem problem18_e_monic :
    (∀ x : ℝ, c - b ^ 2 / 4 ≤ x ^ 2 + b * x + c) ∧
    (let x := -b / 2; x ^ 2 + b * x + c = c - b ^ 2 / 4) := by
  simpa using problem18_e 1 b c (by norm_num)

/-! ### Problem 19. The two-dimensional Schwarz inequality -/

/-- The printed unrestricted equality statement fails for a negative scalar. -/
theorem problem19_a_printed_counterexample :
    ∃ (x₁ x₂ y₁ y₂ k : ℝ), x₁ = k * y₁ ∧ x₂ = k * y₂ ∧
      x₁ * y₁ + x₂ * y₂ ≠ √(x₁ ^ 2 + x₂ ^ 2) * √(y₁ ^ 2 + y₂ ^ 2) := by
  exact ⟨-1, 0, 1, 0, -1, by norm_num⟩

theorem problem19_c_identity (x₁ x₂ y₁ y₂ : ℝ) :
    (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) =
      (x₁ * y₁ + x₂ * y₂) ^ 2 + (x₁ * y₂ - x₂ * y₁) ^ 2 := by ring

private theorem dot_le_of_squares (u v t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : t ^ 2 ≤ u * v) : t ≤ √u * √v := by
  have hr := mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
  have hs : (√u * √v) ^ 2 = u * v := by rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  by_contra! ht
  have hh := problem05_ix _ _ hr ht
  linarith

private theorem coords_eq_zero {x₁ x₂ : ℝ} (h : x₁ ^ 2 + x₂ ^ 2 ≤ 0) :
    x₁ = 0 ∧ x₂ = 0 := by
  constructor
  · by_contra hn
    linarith [sq_pos_of_ne_zero hn, sq_nonneg x₂]
  · by_contra hn
    linarith [sq_nonneg x₁, sq_pos_of_ne_zero hn]

/-- Problem 19(a), using the quadratic at its minimum. -/
theorem problem19_a (x₁ x₂ y₁ y₂ : ℝ) :
    x₁ * y₁ + x₂ * y₂ ≤ √(x₁ ^ 2 + x₂ ^ 2) * √(y₁ ^ 2 + y₂ ^ 2) := by
  let u := x₁ ^ 2 + x₂ ^ 2
  let v := y₁ ^ 2 + y₂ ^ 2
  let t := x₁ * y₁ + x₂ * y₂
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  apply dot_le_of_squares u v t hu hv
  rcases hv.eq_or_lt with he | hv
  · obtain ⟨hy₁, hy₂⟩ := coords_eq_zero (show y₁ ^ 2 + y₂ ^ 2 ≤ 0 from he.ge)
    simp [t, v, hy₁, hy₂]
  · let k := t / v
    have hk : k * v = t := div_mul_cancel₀ t hv.ne'
    have hq : 0 ≤ k ^ 2 * v - 2 * k * t + u := by
      dsimp [u, v, t]
      nlinarith only [sq_nonneg (k * y₁ - x₁), sq_nonneg (k * y₂ - x₂)]
    have he : (k ^ 2 * v - 2 * k * t + u) * v = u * v - t ^ 2 := by
      calc
        _ = u * v + (k * v) ^ 2 - 2 * (k * v) * t := by ring
        _ = _ := by rw [hk]; ring
    exact sub_nonneg.mp (he ▸ mul_nonneg hq hv.le)

/-- Problem 19(b), summing the squared differences of normalized coordinates. -/
theorem problem19_b (x₁ x₂ y₁ y₂ : ℝ) :
    x₁ * y₁ + x₂ * y₂ ≤ √(x₁ ^ 2 + x₂ ^ 2) * √(y₁ ^ 2 + y₂ ^ 2) := by
  let U := √(x₁ ^ 2 + x₂ ^ 2)
  let V := √(y₁ ^ 2 + y₂ ^ 2)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hUs : U ^ 2 = x₁ ^ 2 + x₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hVs : V ^ 2 = y₁ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  change x₁ * y₁ + x₂ * y₂ ≤ U * V
  by_cases hu : U = 0
  · rw [hu, zero_pow (by decide)] at hUs
    obtain ⟨hx₁, hx₂⟩ := coords_eq_zero hUs.ge
    simp [hu, hx₁, hx₂]
  by_cases hv : V = 0
  · rw [hv, zero_pow (by decide)] at hVs
    obtain ⟨hy₁, hy₂⟩ := coords_eq_zero hVs.ge
    simp [hv, hy₁, hy₂]
  have hx : (x₁ / U) ^ 2 + (x₂ / U) ^ 2 = 1 := by
    field_simp
    exact hUs.symm
  have hy : (y₁ / V) ^ 2 + (y₂ / V) ^ 2 = 1 := by
    field_simp
    exact hVs.symm
  have h : x₁ / U * (y₁ / V) + x₂ / U * (y₂ / V) ≤ 1 := by
    nlinarith only [hx, hy, sq_nonneg (x₁ / U - y₁ / V), sq_nonneg (x₂ / U - y₂ / V)]
  have hUV : 0 < U * V := mul_pos (lt_of_le_of_ne hU (Ne.symm hu)) (lt_of_le_of_ne hV (Ne.symm hv))
  have he : (x₁ * y₁ + x₂ * y₂) / (U * V) =
      x₁ / U * (y₁ / V) + x₂ / U * (y₂ / V) := by
    field_simp
  rw [← he] at h
  simpa only [one_mul] using (div_le_iff₀ hUV).mp h

/-- Problem 19(c), using the determinant identity. -/
theorem problem19_c (x₁ x₂ y₁ y₂ : ℝ) :
    x₁ * y₁ + x₂ * y₂ ≤ √(x₁ ^ 2 + x₂ ^ 2) * √(y₁ ^ 2 + y₂ ^ 2) := by
  apply dot_le_of_squares _ _ _ (by positivity) (by positivity)
  rw [problem19_c_identity]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Problem 19(d), using the quadratic argument from Problem 19(a). -/
theorem problem19_d_quadratic (x₁ x₂ y₁ y₂ : ℝ)
    (h : x₁ * y₁ + x₂ * y₂ = √(x₁ ^ 2 + x₂ ^ 2) * √(y₁ ^ 2 + y₂ ^ 2)) :
    (y₁ = 0 ∧ y₂ = 0) ∨ ∃ k : ℝ, 0 ≤ k ∧ x₁ = k * y₁ ∧ x₂ = k * y₂ := by
  let U := √(x₁ ^ 2 + x₂ ^ 2)
  let V := √(y₁ ^ 2 + y₂ ^ 2)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hUs : U ^ 2 = x₁ ^ 2 + x₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hVs : V ^ 2 = y₁ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  change x₁ * y₁ + x₂ * y₂ = U * V at h
  by_cases hv : V = 0
  · rw [hv, zero_pow (by decide)] at hVs
    exact Or.inl (coords_eq_zero hVs.ge)
  let k := U / V
  have hk : k * V = U := div_mul_cancel₀ U hv
  have hq : (k * y₁ - x₁) ^ 2 + (k * y₂ - x₂) ^ 2 = 0 := by
    calc
      _ = k ^ 2 * (y₁ ^ 2 + y₂ ^ 2) - 2 * k * (x₁ * y₁ + x₂ * y₂) +
          (x₁ ^ 2 + x₂ ^ 2) := by ring
      _ = (k * V) ^ 2 - 2 * (k * V) * U + U ^ 2 := by
        rw [← hVs, ← hUs, h]
        ring
      _ = 0 := by rw [hk]; ring
  obtain ⟨h₁, h₂⟩ := coords_eq_zero hq.le
  exact Or.inr ⟨k, div_nonneg hU hV, by linarith, by linarith⟩

/-- Problem 19(d), using the normalized-coordinate argument from Problem 19(b). -/
theorem problem19_d_normalized (x₁ x₂ y₁ y₂ : ℝ)
    (h : x₁ * y₁ + x₂ * y₂ = √(x₁ ^ 2 + x₂ ^ 2) * √(y₁ ^ 2 + y₂ ^ 2)) :
    (y₁ = 0 ∧ y₂ = 0) ∨ ∃ k : ℝ, 0 ≤ k ∧ x₁ = k * y₁ ∧ x₂ = k * y₂ := by
  let U := √(x₁ ^ 2 + x₂ ^ 2)
  let V := √(y₁ ^ 2 + y₂ ^ 2)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hUs : U ^ 2 = x₁ ^ 2 + x₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hVs : V ^ 2 = y₁ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  change x₁ * y₁ + x₂ * y₂ = U * V at h
  by_cases hv : V = 0
  · rw [hv, zero_pow (by decide)] at hVs
    exact Or.inl (coords_eq_zero hVs.ge)
  by_cases hu : U = 0
  · rw [hu, zero_pow (by decide)] at hUs
    obtain ⟨hx₁, hx₂⟩ := coords_eq_zero hUs.ge
    exact Or.inr ⟨0, le_rfl, by simp [hx₁], by simp [hx₂]⟩
  have hx : (x₁ / U) ^ 2 + (x₂ / U) ^ 2 = 1 := by
    field_simp
    exact hUs.symm
  have hy : (y₁ / V) ^ 2 + (y₂ / V) ^ 2 = 1 := by
    field_simp
    exact hVs.symm
  have hdot : x₁ / U * (y₁ / V) + x₂ / U * (y₂ / V) = 1 := by
    field_simp
    exact h
  have he : (x₁ / U - y₁ / V) ^ 2 + (x₂ / U - y₂ / V) ^ 2 = 0 := by
    nlinarith only [hx, hy, hdot]
  obtain ⟨h₁, h₂⟩ := coords_eq_zero he.le
  have hscale {r s : ℝ} (hh : r / U - s / V = 0) : r = U / V * s := by
    have he' := (div_eq_div_iff hu hv).mp (sub_eq_zero.mp hh)
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hv).mpr
    simpa only [mul_comm U s] using he'
  exact Or.inr ⟨U / V, div_nonneg hU hV, hscale h₁, hscale h₂⟩

/-- Problem 19(d), with the sign of the proportionality factor made explicit. -/
theorem problem19_d (x₁ x₂ y₁ y₂ : ℝ) :
    x₁ * y₁ + x₂ * y₂ = √(x₁ ^ 2 + x₂ ^ 2) * √(y₁ ^ 2 + y₂ ^ 2) ↔
      (y₁ = 0 ∧ y₂ = 0) ∨ ∃ k : ℝ, 0 ≤ k ∧ x₁ = k * y₁ ∧ x₂ = k * y₂ := by
  let v := y₁ ^ 2 + y₂ ^ 2
  let t := x₁ * y₁ + x₂ * y₂
  constructor
  · intro h
    by_cases hy : y₁ = 0 ∧ y₂ = 0
    · exact Or.inl hy
    have hv : 0 < v := lt_of_not_ge (fun hn => hy (coords_eq_zero hn))
    have hnonneg : 0 ≤ t := by
      change 0 ≤ x₁ * y₁ + x₂ * y₂
      rw [h]
      positivity
    have hs := congrArg (fun r : ℝ => r ^ 2) h
    dsimp only at hs
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ x₁ ^ 2 + x₂ ^ 2),
      Real.sq_sqrt hv.le] at hs
    have hd : x₁ * y₂ - x₂ * y₁ = 0 := by
      have hh := problem19_c_identity x₁ x₂ y₁ y₂
      by_contra hn
      nlinarith only [hs, hh, sq_pos_of_ne_zero hn]
    refine Or.inr ⟨t / v, div_nonneg hnonneg hv.le, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hv.ne']
      dsimp [v, t]
      nlinarith only [congrArg (fun r : ℝ => r * y₂) hd]
    · rw [div_mul_eq_mul_div, eq_div_iff hv.ne']
      dsimp [v, t]
      nlinarith only [congrArg (fun r : ℝ => r * y₁) hd]
  · rintro (⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
    · simp
    · have hsq : (k * y₁) ^ 2 + (k * y₂) ^ 2 = k ^ 2 * v := by dsimp [v]; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
      change k * y₁ * y₁ + k * y₂ * y₂ = k * √v * √v
      rw [mul_assoc k (√v) (√v), Real.mul_self_sqrt (show 0 ≤ v by dsimp [v]; positivity)]
      dsimp [v]
      ring

/-! ### Problems 20–23. Quantitative estimates -/

theorem problem20 (ε x₀ y₀ : ℝ) (hx : |x - x₀| < ε / 2) (hy : |y - y₀| < ε / 2) :
    |(x + y) - (x₀ + y₀)| < ε ∧ |(x - y) - (x₀ - y₀)| < ε := by
  constructor
  · rw [show x + y - (x₀ + y₀) = (x - x₀) + (y - y₀) by ring]
    linarith [theorem01 (x - x₀) (y - y₀)]
  · rw [show x - y - (x₀ - y₀) = (x - x₀) - (y - y₀) by ring]
    linarith [problem12_iv (x - x₀) (y - y₀)]

theorem problem21 (ε x₀ y₀ : ℝ)
    (hx : |x - x₀| < min (ε / (2 * (|y₀| + 1))) 1)
    (hy : |y - y₀| < ε / (2 * (|x₀| + 1))) :
    |x * y - x₀ * y₀| < ε := by
  have hx₁ := hx.trans_le (min_le_right _ _)
  have hxε := hx.trans_le (min_le_left _ _)
  have hxb : |x| ≤ |x₀| + 1 := by linarith [problem12_v x x₀]
  have hyε := (lt_div_iff₀ (by positivity : 0 < 2 * (|x₀| + 1))).mp hy
  have hxε' := (lt_div_iff₀ (by positivity : 0 < 2 * (|y₀| + 1))).mp hxε
  have h₁ := mul_le_mul_of_nonneg_right hxb (abs_nonneg (y - y₀))
  have h₂ := mul_le_mul_of_nonneg_left
    (show |y₀| ≤ |y₀| + 1 by linarith) (abs_nonneg (x - x₀))
  have ht := theorem01 (x * (y - y₀)) ((x - x₀) * y₀)
  rw [abs_mul, abs_mul] at ht
  rw [show x * y - x₀ * y₀ = x * (y - y₀) + (x - x₀) * y₀ by ring]
  nlinarith only [ht, h₁, h₂, hyε, hxε']

theorem problem22 (ε y₀ : ℝ) (hy₀ : y₀ ≠ 0)
    (hy : |y - y₀| < min (|y₀| / 2) (ε * |y₀| ^ 2 / 2)) :
    y ≠ 0 ∧ |1 / y - 1 / y₀| < ε := by
  have hclose := hy.trans_le (min_le_left _ _)
  have hε := hy.trans_le (min_le_right _ _)
  have hy₀pos := abs_pos.mpr hy₀
  have hypos : |y₀| / 2 < |y| := by linarith [problem12_v y₀ y, abs_sub_comm y₀ y]
  have hyn : y ≠ 0 := abs_pos.mp (by linarith)
  have hεpos : 0 < ε := by
    have h : 0 < ε * |y₀| ^ 2 := by linarith [abs_nonneg (y - y₀)]
    exact pos_of_mul_pos_left h (sq_nonneg _)
  refine ⟨hyn, ?_⟩
  rw [show 1 / y - 1 / y₀ = (y₀ - y) / (y * y₀) by field_simp,
    abs_div, abs_mul, abs_sub_comm y₀ y]
  apply (div_lt_iff₀ (mul_pos (abs_pos.mpr hyn) hy₀pos)).mpr
  have hprod := mul_lt_mul_of_pos_right hypos hy₀pos
  have hscale := mul_lt_mul_of_pos_left hprod hεpos
  nlinarith only [hε, hscale]

/-- Explicit tolerances obtained by applying Problem 21 to the reciprocal and numerator. -/
theorem problem23 (ε x₀ y₀ : ℝ) (hy₀ : y₀ ≠ 0)
    (hy : |y - y₀| < min (|y₀| / 2) ((ε / (2 * (|x₀| + 1))) * |y₀| ^ 2 / 2))
    (hx : |x - x₀| < min (ε / (2 * (|1 / y₀| + 1))) 1) :
    y ≠ 0 ∧ |x / y - x₀ / y₀| < ε := by
  obtain ⟨hyne, hrec⟩ := problem22 y (ε / (2 * (|x₀| + 1))) y₀ hy₀ hy
  exact ⟨hyne, by simpa [div_eq_mul_inv] using problem21 x (1 / y) ε x₀ (1 / y₀) hx hrec⟩

end Exercises

section Parenthesization

variable {A : Type*} [AddMonoid A]

/-- Problem 24(a). A singleton can be appended to a right-associated list sum. -/
theorem problem24_a (xs : List A) (a : A) : xs.sum + a = (xs ++ [a]).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.sum_cons, List.sum_cons, add_assoc, ih]

/-- Problem 24(b). Summing two consecutive blocks gives the sum of their concatenation. -/
theorem problem24_b (xs ys : List A) : xs.sum + ys.sum = (xs ++ ys).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.sum_cons, List.sum_cons, add_assoc, ih]

/-- A binary parenthesization of a nonempty sequence of summands. -/
inductive SumTree (A : Type*) where
  | leaf (a : A)
  | branch (left right : SumTree A)

def SumTree.leaves : SumTree A → List A
  | .leaf a => [a]
  | .branch l r => l.leaves ++ r.leaves

def SumTree.eval : SumTree A → A
  | .leaf a => a
  | .branch l r => l.eval + r.eval

/-- Problem 24(c). Evaluation is determined by the ordered list of summands. -/
theorem problem24_c (t : SumTree A) : t.eval = t.leaves.sum := by
  induction t with
  | leaf a => simp [SumTree.eval, SumTree.leaves]
  | branch l r ihl ihr => simp only [SumTree.eval, SumTree.leaves, ihl, ihr, problem24_b]

theorem problem24_c_invariant (t u : SumTree A) (h : t.leaves = u.leaves) : t.eval = u.eval := by
  rw [problem24_c t, problem24_c u, h]

end Parenthesization

/-- The two tables from Problem 25, with rows and columns ordered as 0 and 1. -/
theorem problem25_tables :
    ((0 : ZMod 2) + 0 = 0 ∧ (0 : ZMod 2) + 1 = 1 ∧
      (1 : ZMod 2) + 0 = 1 ∧ (1 : ZMod 2) + 1 = 0) ∧
    ((0 : ZMod 2) * 0 = 0 ∧ (0 : ZMod 2) * 1 = 0 ∧
      (1 : ZMod 2) * 0 = 0 ∧ (1 : ZMod 2) * 1 = 1) := by decide

/-- Problem 25. The two-element field satisfies P1–P9 and has characteristic two. -/
theorem problem25 :
    (∀ a b c : ZMod 2, a + (b + c) = (a + b) + c) ∧
    (∀ a : ZMod 2, a + 0 = a ∧ 0 + a = a) ∧
    (∀ a : ZMod 2, a + -a = 0 ∧ -a + a = 0) ∧
    (∀ a b : ZMod 2, a + b = b + a) ∧
    (∀ a b c : ZMod 2, a * (b * c) = (a * b) * c) ∧
    (∀ a : ZMod 2, a * 1 = a ∧ 1 * a = a ∧ (1 : ZMod 2) ≠ 0) ∧
    (∀ a : ZMod 2, a ≠ 0 → a * a⁻¹ = 1 ∧ a⁻¹ * a = 1) ∧
    (∀ a b : ZMod 2, a * b = b * a) ∧
    (∀ a b c : ZMod 2, a * (b + c) = a * b + a * c) ∧
    (1 : ZMod 2) + 1 = 0 :=
  ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, by decide⟩

theorem problem25_subtraction_counterexample :
    ∃ a b : ZMod 2, a - b = b - a ∧ a ≠ b := by
  exact ⟨1, 0, by decide, by decide⟩

end Spivak.Calculus.Chapter01
