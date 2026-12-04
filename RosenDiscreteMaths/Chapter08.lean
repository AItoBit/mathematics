import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Lattice

/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Chapter 8: Advanced Counting Techniques

Recurrence relations, divide-and-conquer, generating functions,
and inclusion–exclusion, including counts of surjections and derangements.
This module formalizes selected results and examples from Sections 8.1–8.6.
-/

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter08

section LinearRecurrences

/-- Section 8.2 uses (a_{n+2}=c_1a_{n+1}+c_2a_n), indexed from zero. -/
def SecondOrder (c₁ c₂ : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, a (n + 2) = c₁ * a (n + 1) + c₂ * a n

theorem secondOrder_unique {c₁ c₂ : ℝ} {a b : ℕ → ℝ}
    (ha : SecondOrder c₁ c₂ a) (hb : SecondOrder c₁ c₂ b)
    (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) : a = b := by
  have h (n : ℕ) : a n = b n ∧ a (n + 1) = b (n + 1) := by
    induction n with
    | zero => exact ⟨h₀,h₁⟩
    | succ n ih => exact ⟨ih.2, by rw [ha n, hb n, ih.1, ih.2]⟩
  exact funext fun n => (h n).1

/-- Each characteristic root supplies a geometric solution. -/
theorem secondOrder_geometric {c₁ c₂ r : ℝ} (hr : r ^ 2 = c₁ * r + c₂) :
    SecondOrder c₁ c₂ (fun n => r ^ n) := by
  intro n
  simp only
  rw [pow_add r n 2, hr, pow_succ r n]
  ring

theorem secondOrder_linear_combination {c₁ c₂ : ℝ} {a b : ℕ → ℝ}
    (ha : SecondOrder c₁ c₂ a) (hb : SecondOrder c₁ c₂ b) (u v : ℝ) :
    SecondOrder c₁ c₂ (fun n => u * a n + v * b n) := by
  intro n
  dsimp
  rw [ha n, hb n]
  ring

/-- Theorem 1: distinct characteristic roots give the complete solution. -/
theorem secondOrder_distinct_roots {c₁ c₂ r s : ℝ} (hr : r ^ 2 = c₁ * r + c₂)
    (hs : s ^ 2 = c₁ * s + c₂) (hrs : r ≠ s) (a : ℕ → ℝ) :
    SecondOrder c₁ c₂ a ↔ ∃ u v : ℝ, ∀ n, a n = u * r ^ n + v * s ^ n := by
  constructor
  · intro ha
    let u := (a 1 - s * a 0) / (r - s)
    let v := a 0 - u
    let b (n : ℕ) := u * r ^ n + v * s ^ n
    have hb : SecondOrder c₁ c₂ b :=
      secondOrder_linear_combination (secondOrder_geometric hr) (secondOrder_geometric hs) u v
    have h₀ : a 0 = b 0 := by simp [b, v]
    have h₁ : a 1 = b 1 := by
      have hd : r - s ≠ 0 := sub_ne_zero.mpr hrs
      simp only [b, pow_one, v, u]
      field_simp [hd]; ring
    exact ⟨u, v, fun n => congrFun (secondOrder_unique ha hb h₀ h₁) n⟩
  · rintro ⟨u, v, h⟩
    rw [funext h]
    exact secondOrder_linear_combination (secondOrder_geometric hr) (secondOrder_geometric hs) u v

/-- Theorem 2: a nonzero double root gives a basis consisting of the geometric
sequence and its index-weighted version. -/
theorem secondOrder_double_root {r : ℝ} (hr : r ≠ 0) (a : ℕ → ℝ) :
    SecondOrder (2 * r) (-r ^ 2) a ↔
      ∃ u v : ℝ, ∀ n, a n = u * r ^ n + v * (n : ℝ) * r ^ n := by
  have base (u v : ℝ) :
      SecondOrder (2 * r) (-r ^ 2) (fun n => u * r ^ n + v * (n : ℝ) * r ^ n) := by
    intro n
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [pow_add r n 2, pow_succ r n]
    ring
  constructor
  · intro ha
    let v := a 1 / r - a 0
    let b (n : ℕ) := a 0 * r ^ n + v * (n : ℝ) * r ^ n
    have h₀ : a 0 = b 0 := by simp [b]
    have h₁ : a 1 = b 1 := by
      simp only [b, Nat.cast_one, pow_one, mul_one, v]
      field_simp [hr]; ring
    exact ⟨a 0, v, fun n => congrFun (secondOrder_unique ha (base _ _) h₀ h₁) n⟩
  · rintro ⟨u, v, h⟩
    rw [funext h]
    exact base u v

/-- The unique-root hypothesis in Theorem 2 forces the displayed double-root coefficients. -/
theorem secondOrder_unique_root {c₁ c₂ r : ℝ} (h₂ : c₂ ≠ 0)
    (hr : r ^ 2 = c₁ * r + c₂) (hu : ∀ s : ℝ, s ^ 2 = c₁ * s + c₂ → s = r)
    (a : ℕ → ℝ) :
    SecondOrder c₁ c₂ a ↔ ∃ u v : ℝ, ∀ n, a n = u * r ^ n + v * (n : ℝ) * r ^ n := by
  have hother : (c₁ - r) ^ 2 = c₁ * (c₁ - r) + c₂ := by nlinarith
  have hc : c₁ = 2 * r := by linarith [hu _ hother]
  have hd : c₂ = -r ^ 2 := by rw [hc] at hr; nlinarith
  have hn : r ≠ 0 := by
    intro h
    rw [h] at hd
    simp at hd
    exact h₂ hd
  rw [hc, hd]
  exact secondOrder_double_root hn a

/-- A general finite-order recurrence, with the forcing term indexed by the
first of the arguments on the right. -/
def ForcedRecurrence {k : ℕ} (c : Fin k → ℝ) (forcing a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, a (n + k) = (∑ i : Fin k, c i * a (n + i.val)) + forcing n

/-- Theorem 5: the solution set is a translate of the homogeneous solution set. -/
theorem forced_recurrence_particular_plus_homogeneous {k : ℕ} {c : Fin k → ℝ}
    {forcing p a : ℕ → ℝ} (hp : ForcedRecurrence c forcing p) :
    ForcedRecurrence c forcing a ↔
      ∃ h : ℕ → ℝ, ForcedRecurrence c (fun _ => 0) h ∧ ∀ n, a n = p n + h n := by
  constructor
  · intro ha
    refine ⟨fun n => a n - p n, ?_, fun n => by ring⟩
    intro n
    dsimp
    simp only [mul_sub, Finset.sum_sub_distrib, ha n, hp n]
    ring
  · rintro ⟨h, hh, he⟩ n
    simp only [he, mul_add, Finset.sum_add_distrib, hp n, hh n]
    ring

end LinearRecurrences

section RecurrenceApplications

/-- The recurrence for the number of moves in the recursive Hanoi solution.
This counts the moves of the construction and does not encode legality or optimality. -/
def hanoiMoveCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * hanoiMoveCount n + 1

theorem hanoi_moves_closed_form (n : ℕ) : hanoiMoveCount n = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    rw [hanoiMoveCount, ih, pow_succ]
    omega

/-- A generator for the strings in Example 3. The first block prefixes a
one; the second prefixes zero followed by one. -/
def noAdjacentZeroWords : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false], [true]]
  | n + 2 => (noAdjacentZeroWords (n + 1)).map (true :: ·) ++
      (noAdjacentZeroWords n).map (false :: true :: ·)

theorem noAdjacentZeroWords_count (n : ℕ) :
    (noAdjacentZeroWords n).length = Nat.fib (n + 2) := by
  induction n using noAdjacentZeroWords.induct with
  | case1 => decide
  | case2 => decide
  | case3 n ih₁ ih₂ =>
    simp only [noAdjacentZeroWords, List.length_append, List.length_map, ih₁, ih₂]
    rw [Nat.fib_add_two (n := n + 2), Nat.add_comm]

theorem noAdjacentZeroWords_length_five : (noAdjacentZeroWords 5).length = 13 := by decide

/-- The affine recurrence for the even-zero codeword count in Example 4. -/
def evenZeroCodewordRecurrence : ℕ → ℕ
  | 0 => 1
  | n + 1 => 8 * evenZeroCodewordRecurrence n + 10 ^ n

theorem evenZeroCodeword_closed_form (n : ℕ) :
    2 * evenZeroCodewordRecurrence n = 10 ^ n + 8 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evenZeroCodewordRecurrence, pow_succ, pow_succ]
    omega

end RecurrenceApplications

end Rosen.DiscreteMaths.Chapter08

end

section

namespace Rosen.DiscreteMaths.Chapter08

open scoped BigOperators

/-- A root of the characteristic equation gives a geometric solution for any
order. For `ForcedRecurrence` the coefficients are indexed from the oldest term. -/
theorem characteristic_root_solution {k : ℕ} (c : Fin k → ℝ) (r : ℝ)
    (hr : r ^ k = ∑ i : Fin k, c i * r ^ i.val) :
    ForcedRecurrence c (fun _ => 0) (fun n => r ^ n) := by
  intro n
  simp only [add_zero, pow_add]
  rw [hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Finite linear combinations of characteristic-root solutions remain solutions. -/
theorem characteristic_root_linear_combination {k : ℕ} (c : Fin k → ℝ)
    {ι : Type*} [Fintype ι] (r w : ι → ℝ)
    (hr : ∀ j, r j ^ k = ∑ i : Fin k, c i * r j ^ i.val) :
    ForcedRecurrence c (fun _ => 0) (fun n => ∑ j, w j * r j ^ n) := by
  intro n
  simp only [add_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h := characteristic_root_solution c (r j) (hr j) n
  simp only [add_zero] at h
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Rosen.DiscreteMaths.Chapter08

end

section

open Filter Asymptotics
open scoped Topology

namespace Rosen.DiscreteMaths.Chapter08

/-- The recurrence on powers of the split factor, with work per level
represented by a power of the toll multiplier. -/
def DivideAtPowers (f : ℕ → ℝ) (b : ℕ) (a c s : ℝ) : Prop :=
  ∀ k : ℕ, f (b ^ (k + 1)) = a * f (b ^ k) + c * s ^ (k + 1)

/-- The linear recurrence has this closed form when the two multipliers differ. -/
theorem divideAtPowers_closed {f : ℕ → ℝ} {b : ℕ} {a c s : ℝ}
    (h : DivideAtPowers f b a c s) (hne : a ≠ s) (k : ℕ) :
    f (b ^ k) = a ^ k * (f 1 + c * s / (a - s)) - (c * s / (a - s)) * s ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    simp only [pow_succ]
    field_simp [sub_ne_zero.mpr hne]
    ring

theorem divideAtPowers_equal_closed {f : ℕ → ℝ} {b : ℕ} {a c : ℝ}
    (h : DivideAtPowers f b a c a) (k : ℕ) :
    f (b ^ k) = a ^ k * (f 1 + c * (k : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h k, ih]
    push_cast
    simp only [pow_succ]
    ring

/-- Rosen's constant-toll closed form, expressed on the powers themselves. -/
theorem constantToll_closed {f : ℕ → ℝ} {b : ℕ} {a c : ℝ}
    (h : ∀ k : ℕ, f (b ^ (k + 1)) = a * f (b ^ k) + c)
    (ha : a ≠ 1) (k : ℕ) :
    f (b ^ k) = a ^ k * (f 1 + c / (a - 1)) - c / (a - 1) := by
  have h' : DivideAtPowers f b a c 1 := by simpa [DivideAtPowers]
  simpa using divideAtPowers_closed h' ha k

/-- Constant work at each level gives a linear function of the recursion depth. -/
theorem constantToll_one_closed {f : ℕ → ℝ} {b : ℕ} {c : ℝ}
    (h : ∀ k : ℕ, f (b ^ (k + 1)) = f (b ^ k) + c) (k : ℕ) :
    f (b ^ k) = f 1 + c * (k : ℝ) := by
  have h' : DivideAtPowers f b 1 c 1 := by simpa [DivideAtPowers]
  simpa using divideAtPowers_equal_closed h' k

theorem divideAndConquer_example {f : ℕ → ℝ}
    (h : ∀ k : ℕ, f (2 ^ (k + 1)) = 5 * f (2 ^ k) + 3) (h₁ : f 1 = 7) (k : ℕ) :
    f (2 ^ k) = (5 : ℝ) ^ k * (31 / 4) - 3 / 4 := by
  rw [constantToll_closed h (by norm_num), h₁]
  norm_num

private theorem divide_power_bound_ne {f : ℕ → ℝ} {b : ℕ} {a c s : ℝ}
    (h : DivideAtPowers f b a c s) (ha : 0 ≤ a) (hs : 0 ≤ s) (hne : a ≠ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |f (b ^ k)| ≤ C * (max a s) ^ k := by
  let q := c * s / (a - s)
  refine ⟨|f 1 + q| + |q|, add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  intro k
  rw [divideAtPowers_closed h hne]
  change |a ^ k * (f 1 + q) - q * s ^ k| ≤ _
  calc
    _ ≤ |a ^ k * (f 1 + q)| + |q * s ^ k| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a ^ k * (f 1 + q)) (-(q * s ^ k))
    _ = a ^ k * |f 1 + q| + |q| * s ^ k := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha k), abs_of_nonneg (pow_nonneg hs k)]
    _ ≤ (max a s) ^ k * |f 1 + q| + |q| * (max a s) ^ k :=
      add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (le_max_left _ _) _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (le_max_right _ _) _) (abs_nonneg _))
    _ = _ := by ring

private theorem divide_power_bound_eq {f : ℕ → ℝ} {b : ℕ} {a c : ℝ}
    (h : DivideAtPowers f b a c a) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |f (b ^ k)| ≤ C * a ^ k * ((k : ℝ) + 1) := by
  refine ⟨|f 1| + |c|, add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  intro k
  rw [divideAtPowers_equal_closed h, abs_mul, abs_of_nonneg (pow_nonneg ha k)]
  have hcast : 0 ≤ (k : ℝ) := by positivity
  have hinner : |f 1 + c * (k : ℝ)| ≤ (|f 1| + |c|) * ((k : ℝ) + 1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hcast]
    nlinarith [mul_nonneg (abs_nonneg (f 1)) hcast, abs_nonneg c]
  calc
    a ^ k * |f 1 + c * (k : ℝ)| ≤ a ^ k * ((|f 1| + |c|) * ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hinner (pow_nonneg ha k)
    _ = _ := by ring

private theorem rpow_nat_power_eq (b : ℕ) (p : ℝ) (k : ℕ) :
    ((b ^ k : ℕ) : ℝ) ^ p = ((b : ℝ) ^ p) ^ k := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
    Real.rpow_mul (by positivity), Real.rpow_natCast]

private theorem abs_le_from_monotone {f : ℕ → ℝ} (hf : Monotone f) {a b n : ℕ}
    (ha : a ≤ n) (hb : n ≤ b) {D : ℝ} (hlo : |f a| ≤ D) (hhi : |f b| ≤ D) :
    |f n| ≤ D :=
  abs_le.mpr ⟨((abs_le.mp hlo).1).trans (hf ha), (hf hb).trans (abs_le.mp hhi).2⟩

/-- Extend a polynomial growth bound on powers of the split factor by monotonicity. -/
private theorem divide_lift_polynomial {f : ℕ → ℝ} {b : ℕ} {p C : ℝ}
    (hb : 1 < b) (hp : 0 ≤ p) (hC : 0 ≤ C) (hf : Monotone f)
    (h : ∀ k : ℕ, |f (b ^ k)| ≤ C * ((b : ℝ) ^ p) ^ k) :
    f =O[atTop] (fun n : ℕ => (n : ℝ) ^ p) := by
  refine Asymptotics.isBigO_iff.mpr ⟨C * (b : ℝ) ^ p, Filter.eventually_atTop.mpr ⟨1, ?_⟩⟩
  intro n hn
  let k := Nat.log b n
  have hbk : b ^ k ≤ n := Nat.pow_log_le_self b (by omega)
  have hn' : n ≤ b ^ (k + 1) := (Nat.lt_pow_succ_log_self hb n).le
  have hr : 1 ≤ (b : ℝ) ^ p := Real.one_le_rpow (by exact_mod_cast hb.le) hp
  have hk : ((b : ℝ) ^ p) ^ k ≤ (n : ℝ) ^ p := by
    rw [← rpow_nat_power_eq]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hbk) hp
  have hhi := h (k + 1)
  rw [pow_succ ((b : ℝ) ^ p) k] at hhi
  have hhi' : |f (b ^ (k + 1))| ≤ C * (b : ℝ) ^ p * (n : ℝ) ^ p := by
    refine hhi.trans ?_
    calc
      _ = C * (b : ℝ) ^ p * ((b : ℝ) ^ p) ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  have hlo : |f 1| ≤ C * (b : ℝ) ^ p * (n : ℝ) ^ p := by
    have h₀ : |f 1| ≤ C := by simpa using h 0
    have hnP : 1 ≤ (n : ℝ) ^ p := Real.one_le_rpow (by exact_mod_cast hn) hp
    calc
      _ ≤ C := h₀
      _ ≤ C * (b : ℝ) ^ p := le_mul_of_one_le_right hC hr
      _ ≤ C * (b : ℝ) ^ p * (n : ℝ) ^ p := le_mul_of_one_le_right (by positivity) hnP
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact abs_le_from_monotone hf hn hn' hlo hhi'

/-- Extend the equal-multiplier bound on powers to all input sizes. -/
private theorem divide_lift_polynomial_log {f : ℕ → ℝ} {b : ℕ} {p C : ℝ}
    (hb : 1 < b) (hp : 0 ≤ p) (hC : 0 ≤ C) (hf : Monotone f)
    (h : ∀ k : ℕ, |f (b ^ k)| ≤ C * ((b : ℝ) ^ p) ^ k * ((k : ℝ) + 1)) :
    f =O[atTop] (fun n : ℕ => (n : ℝ) ^ p * Real.log (n : ℝ)) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hlb := Real.log_pos hbR
  refine Asymptotics.isBigO_iff.mpr
    ⟨C * (b : ℝ) ^ p * (3 / Real.log (b : ℝ)), Filter.eventually_atTop.mpr ⟨b, ?_⟩⟩
  intro n hn
  have hn₀ : 0 < n := by omega
  have h1n : 1 ≤ n := by omega
  let k := Nat.log b n
  have hbk : b ^ k ≤ n := Nat.pow_log_le_self b hn₀.ne'
  have hn' : n ≤ b ^ (k + 1) := (Nat.lt_pow_succ_log_self hb n).le
  have hr : 1 ≤ (b : ℝ) ^ p := Real.one_le_rpow hbR.le hp
  have hnP : 1 ≤ (n : ℝ) ^ p := Real.one_le_rpow (by exact_mod_cast h1n) hp
  have hk : ((b : ℝ) ^ p) ^ k ≤ (n : ℝ) ^ p := by
    rw [← rpow_nat_power_eq]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hbk) hp
  have hlog := Real.log_le_log
    (show 0 < ((b : ℝ) ^ k) by positivity)
    (show ((b : ℝ) ^ k) ≤ (n : ℝ) by exact_mod_cast hbk)
  rw [Real.log_pow] at hlog
  have hlogb := Real.log_le_log (show 0 < (b : ℝ) by positivity)
    (show (b : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  have hln : 0 ≤ Real.log (n : ℝ) := hlb.le.trans hlogb
  have hscale : (k : ℝ) + 2 ≤ (3 / Real.log (b : ℝ)) * Real.log (n : ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hlb).2
    nlinarith
  have hscale₁ : 1 ≤ (3 / Real.log (b : ℝ)) * Real.log (n : ℝ) := by
    have hk₀ : (0 : ℝ) ≤ k := by positivity
    exact (show (1 : ℝ) ≤ (k : ℝ) + 2 by linarith).trans hscale
  let D := C * (b : ℝ) ^ p * (3 / Real.log (b : ℝ)) * ((n : ℝ) ^ p * Real.log (n : ℝ))
  have hhi' : |f (b ^ (k + 1))| ≤ D := by
    refine (h (k + 1)).trans ?_
    rw [pow_succ ((b : ℝ) ^ p) k, Nat.cast_succ]
    calc
      _ = C * (b : ℝ) ^ p * (((b : ℝ) ^ p) ^ k) * ((k : ℝ) + 2) := by ring
      _ ≤ C * (b : ℝ) ^ p * (n : ℝ) ^ p * ((3 / Real.log (b : ℝ)) * Real.log (n : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity)) hscale (by positivity) (by positivity)
      _ = D := by dsimp [D]; ring
  have hlo : |f 1| ≤ D := by
    have h₀ : |f 1| ≤ C := by simpa using h 0
    calc
      _ ≤ C := h₀
      _ ≤ C * (b : ℝ) ^ p := le_mul_of_one_le_right hC hr
      _ ≤ C * (b : ℝ) ^ p * (n : ℝ) ^ p := le_mul_of_one_le_right (by positivity) hnP
      _ ≤ C * (b : ℝ) ^ p * (n : ℝ) ^ p * ((3 / Real.log (b : ℝ)) * Real.log (n : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hscale₁
      _ = D := by dsimp [D]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hln)]
  exact abs_le_from_monotone hf h1n hn' hlo hhi'

/-- The master theorem, case 1: the toll has the greater multiplier. -/
theorem divide_master_toll_dominates {f : ℕ → ℝ} {b : ℕ} {a c d : ℝ}
    (hb : 1 < b) (ha : 1 ≤ a) (hd : 0 ≤ d) (hf : Monotone f)
    (h : DivideAtPowers f b a c ((b : ℝ) ^ d)) (hlt : a < (b : ℝ) ^ d) :
    f =O[atTop] (fun n : ℕ => (n : ℝ) ^ d) := by
  obtain ⟨C, hC, hC'⟩ := divide_power_bound_ne h (zero_le_one.trans ha) (by positivity) hlt.ne
  apply divide_lift_polynomial hb hd hC hf
  simpa only [max_eq_right hlt.le] using hC'

/-- The master theorem, case 2: equal multipliers introduce one logarithm. -/
theorem divide_master_equal {f : ℕ → ℝ} {b : ℕ} {a c d : ℝ}
    (hb : 1 < b) (ha : a = (b : ℝ) ^ d) (hd : 0 ≤ d) (hf : Monotone f)
    (h : DivideAtPowers f b a c ((b : ℝ) ^ d)) :
    f =O[atTop] (fun n : ℕ => (n : ℝ) ^ d * Real.log (n : ℝ)) := by
  subst a
  obtain ⟨C, hC, hC'⟩ := divide_power_bound_eq h (by positivity)
  exact divide_lift_polynomial_log hb hd hC hf hC'

/-- The master theorem, case 3: the recursion has the greater multiplier. -/
theorem divide_master_recursion_dominates {f : ℕ → ℝ} {b : ℕ} {a c d : ℝ}
    (hb : 1 < b) (ha : 1 ≤ a) (hf : Monotone f)
    (h : DivideAtPowers f b a c ((b : ℝ) ^ d)) (hlt : (b : ℝ) ^ d < a) :
    f =O[atTop] (fun n : ℕ => (n : ℝ) ^ (Real.log a / Real.log (b : ℝ))) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hlb := Real.log_pos hbR
  have heq : (b : ℝ) ^ (Real.log a / Real.log (b : ℝ)) = a := by
    rw [Real.rpow_def_of_pos (by positivity), ← mul_div_assoc, mul_comm (Real.log (b : ℝ)),
      mul_div_cancel_right₀ _ hlb.ne', Real.exp_log (by positivity)]
  obtain ⟨C, hC, hC'⟩ := divide_power_bound_ne h (zero_le_one.trans ha) (by positivity) hlt.ne'
  apply divide_lift_polynomial hb (div_nonneg (Real.log_nonneg ha) hlb.le) hC hf
  simpa only [heq, max_eq_left hlt.le] using hC'

/-- In the textbook recurrence the toll at size n is `c * n ^ d`.
Rewriting real powers at powers of b gives the multiplier used above. -/
theorem divideAtPowers_of_powerToll {f : ℕ → ℝ} {b : ℕ} {a c d : ℝ}
    (h : ∀ k : ℕ, f (b ^ (k + 1)) =
      a * f (b ^ k) + c * ((b ^ (k + 1) : ℕ) : ℝ) ^ d) :
    DivideAtPowers f b a c ((b : ℝ) ^ d) := by
  intro k
  simpa only [rpow_nat_power_eq] using h k

/-- The logarithmic bound of Theorem 1 for one recursive call. -/
theorem constantToll_one_isBigO_log {f : ℕ → ℝ} {b : ℕ} {c : ℝ}
    (hb : 1 < b) (hf : Monotone f)
    (h : ∀ k : ℕ, f (b ^ (k + 1)) = f (b ^ k) + c) :
    f =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
  have h' : DivideAtPowers f b 1 c ((b : ℝ) ^ (0 : ℝ)) := by
    simpa [DivideAtPowers] using h
  simpa using divide_master_equal hb (by simp : (1 : ℝ) = (b : ℝ) ^ (0 : ℝ))
    (le_refl (0 : ℝ)) hf h'

/-- The polynomial bound of Theorem 1 for more than one recursive call. -/
theorem constantToll_many_isBigO {f : ℕ → ℝ} {b : ℕ} {a c : ℝ}
    (hb : 1 < b) (ha : 1 < a) (hf : Monotone f)
    (h : ∀ k : ℕ, f (b ^ (k + 1)) = a * f (b ^ k) + c) :
    f =O[atTop] (fun n : ℕ => (n : ℝ) ^ (Real.log a / Real.log (b : ℝ))) := by
  have h' : DivideAtPowers f b a c ((b : ℝ) ^ (0 : ℝ)) := by
    simpa [DivideAtPowers] using h
  exact divide_master_recursion_dominates hb ha.le hf h' (by simpa using ha)

end Rosen.DiscreteMaths.Chapter08

end

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter08

section GeneratingFunctions

variable {R : Type*} [Semiring R]

/-- The ordinary generating series whose coefficient of degree `n` is `a n`. -/
def generatingSeries (a : ℕ → R) : PowerSeries R := PowerSeries.mk a

theorem generatingSeries_coefficient (a : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (generatingSeries a) = a n :=
  PowerSeries.coeff_mk n a

/-- The formal sum rule from §8.4, Theorem 1. -/
theorem generatingSeries_add (a b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (generatingSeries a + generatingSeries b) = a n + b n := by
  simp [generatingSeries]

/-- The formal product rule, with the same indices as the textbook. -/
theorem generatingSeries_mul (a b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (generatingSeries a * generatingSeries b) =
      ∑ j ∈ Finset.range (n + 1), a j * b (n - j) := by
  rw [PowerSeries.coeff_mul]
  simp only [generatingSeries_coefficient]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Example 6: the coefficient of the square of the ordinary generating series
with all coefficients equal to one is `n + 1`. -/
theorem generatingSeries_geometric_square_coeff (n : ℕ) :
    PowerSeries.coeff n
      (generatingSeries (fun _ => (1 : ℕ)) * generatingSeries (fun _ => (1 : ℕ))) = n + 1 := by
  rw [generatingSeries_mul]
  simp

end GeneratingFunctions

section Convergence

/-- The textbook's addition identity at a point of convergence. -/
theorem generatingSeries_hasSum_add (a b : ℕ → ℝ) (x A B : ℝ)
    (ha : HasSum (fun n => a n * x ^ n) A) (hb : HasSum (fun n => b n * x ^ n) B) :
    HasSum (fun n => (a n + b n) * x ^ n) (A + B) := by
  simpa only [add_mul] using ha.add hb

/-- The textbook's product identity at a point of absolute convergence. -/
theorem generatingSeries_hasSum_mul (a b : ℕ → ℝ) (x : ℝ)
    (ha : Summable (fun n => ‖a n * x ^ n‖)) (hb : Summable (fun n => ‖b n * x ^ n‖)) :
    HasSum (fun n => (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * x ^ n)
      ((∑' n, a n * x ^ n) * (∑' n, b n * x ^ n)) := by
  have h := hasSum_sum_range_mul_of_summable_norm
    (f := fun n => a n * x ^ n) (g := fun n => b n * x ^ n) ha hb
  convert h using 1
  funext n
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hp : x ^ j * x ^ (n - j) = x ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hj']
  rw [← hp]
  ring

/-- The descending real binomial coefficient from §8.4. -/
noncomputable def realBinomialCoefficient (u : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (u - (j : ℝ))) / (k.factorial : ℝ)

theorem realBinomialCoefficient_eq_choose (u : ℝ) (k : ℕ) :
    realBinomialCoefficient u k = Ring.choose u k := by
  rw [realBinomialCoefficient, Ring.choose_eq_smul, ← Polynomial.aeval_eq_smeval,
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, descPochhammer_map,
    descPochhammer_eval_eq_prod_range, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The extended binomial theorem for every real exponent and `|x| < 1`. -/
theorem extended_binomial_theorem (x u : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ => realBinomialCoefficient u k * x ^ k) ((1 + x) ^ u) := by
  have hx' : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs]
    exact hx
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := u)).hasSum hx'
  simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, realBinomialCoefficient_eq_choose, smul_eq_mul, mul_comm] using h

/-- Example 9, the series for `(1 - x) ^ (-(k + 1))`. -/
theorem negative_integer_binomial_sub (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => ((n + k).choose k : ℝ) * x ^ n)
      (1 / (1 - x) ^ (k + 1)) :=
  hasSum_choose_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_eq_abs] using hx)

/-- Example 9, the series for `(1 + x) ^ (-(k + 1))`. -/
theorem negative_integer_binomial_add (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * ((n + k).choose k : ℝ) * x ^ n)
      (1 / (1 + x) ^ (k + 1)) := by
  have h := negative_integer_binomial_sub k (x := -x) (by simpa using hx)
  rw [sub_neg_eq_add] at h
  convert h using 1
  funext n
  rw [← neg_one_mul x, mul_pow]
  ring

end Convergence

end Rosen.DiscreteMaths.Chapter08

end

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter08

section InclusionExclusion

variable {α ι : Type*} [DecidableEq α]

/-- Section 8.5: inclusion–exclusion for a finite indexed family. Each term
takes the intersection over a nonempty subset of indices. -/
theorem inclusion_exclusion_union (s : Finset ι) (A : ι → Finset α) :
    ((s.biUnion A).card : ℤ) =
      ∑ t : s.powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (t.1.card + 1) * (t.1.inf' (Finset.mem_filter.mp t.2).2 A).card :=
  Finset.inclusion_exclusion_card_biUnion s A

/-- Section 8.6: count elements in the universe satisfying none of the listed properties. -/
theorem inclusion_exclusion_none [Fintype α] (s : Finset ι) (A : ι → Finset α) :
    ((s.inf (fun i => (A i)ᶜ)).card : ℤ) =
      ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * (t.inf A).card :=
  Finset.inclusion_exclusion_card_inf_compl s A

/-- Section 8.5, Example 1. -/
theorem majors_example (cs math : Finset α) (hc : cs.card = 25)
    (hm : math.card = 13) (hi : (cs ∩ math).card = 8) :
    (cs ∪ math).card = 30 := by
  have h := Finset.card_union_add_card_inter cs math
  omega

/-- For coprime divisors, the common multiples are the multiples of their product. -/
theorem count_divisible_by_either (N d e : ℕ) (h : d.Coprime e) :
    ((Finset.range (N + 1)).filter (fun x => x ≠ 0 ∧ (d ∣ x ∨ e ∣ x))).card =
      N / d + N / e - N / (d * e) := by
  let A := (Finset.range (N + 1)).filter (fun x => x ≠ 0 ∧ d ∣ x)
  let B := (Finset.range (N + 1)).filter (fun x => x ≠ 0 ∧ e ∣ x)
  have hu : A ∪ B = (Finset.range (N + 1)).filter (fun x => x ≠ 0 ∧ (d ∣ x ∨ e ∣ x)) := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  have hi : A ∩ B = (Finset.range (N + 1)).filter (fun x => x ≠ 0 ∧ d * e ∣ x) := by
    ext x
    simp only [A, B, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, hz, hd⟩, ⟨_, _, he⟩⟩
      exact ⟨hx, hz, h.mul_dvd_of_dvd_of_dvd hd he⟩
    · rintro ⟨hx, hz, hd⟩
      exact ⟨⟨hx, hz, (dvd_mul_right d e).trans hd⟩, ⟨hx, hz, (dvd_mul_left e d).trans hd⟩⟩
  have hcard := Finset.card_union_add_card_inter A B
  rw [hu, hi, Nat.card_multiples', show A.card = N / d from Nat.card_multiples' N d,
    show B.card = N / e from Nat.card_multiples' N e] at hcard
  omega

theorem divisible_by_seven_or_eleven_example :
    ((Finset.range 1001).filter (fun x => x ≠ 0 ∧ (7 ∣ x ∨ 11 ∣ x))).card = 220 := by
  rw [count_divisible_by_either 1000 7 11 (by decide)]

/-- The bounded-solution example in Section 8.6, using coordinates 0 through
the respective upper bounds. -/
theorem bounded_solutions_example :
    Fintype.card {x : Fin 4 × Fin 5 × Fin 7 // x.1.val + x.2.1.val + x.2.2.val = 11} = 6 := by
  decide

/-- Section 8.6, Theorem 2, in the factorial-weighted form of the text. -/
theorem derangement_count (n : ℕ) :
    (Fintype.card (derangements (Fin n)) : ℚ) =
      (n.factorial : ℚ) * ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k / (k.factorial : ℚ) := by
  rw [card_derangements_eq_numDerangements, Fintype.card_fin, Finset.mul_sum]
  have hz := numDerangements_sum n
  have hq := congrArg (fun x : ℤ => (x : ℚ)) hz
  push_cast at hq
  rw [hq]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hfact : (k.factorial : ℚ) * ((k + 1).ascFactorial (n - k) : ℚ) = n.factorial := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial k (n - k)).trans
      (congrArg Nat.factorial (Nat.add_sub_of_le hkn))
  rw [← hfact]
  have hnz : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

theorem five_element_derangements :
    Fintype.card (derangements (Fin 5)) = 44 := by
  rw [card_derangements_fin_eq_numDerangements]
  decide

end InclusionExclusion

end Rosen.DiscreteMaths.Chapter08

end

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter08

section Surjections

open Finset

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def misses (b : B) : Finset (A → B) :=
  univ.filter fun f => ∀ a, f a ≠ b

/-- A function avoiding a prescribed subset of the codomain is a function into
the complement of that subset. -/
private theorem card_misses_inf (s : Finset B) :
    (s.inf (misses (A := A))).card = (Fintype.card B - s.card) ^ Fintype.card A := by
  classical
  have h (f : A → B) : f ∈ s.inf (misses (A := A)) ↔ ∀ a, f a ∈ sᶜ := by
    simp only [Finset.mem_inf, misses, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl]
    constructor
    · intro h a ha
      exact h (f a) ha a rfl
    · intro h b hb a hab
      exact h a (hab ▸ hb)
  let e : (↥(s.inf (misses (A := A)))) ≃ (A → ↥sᶜ) :=
    { toFun := fun f a => ⟨f.1 a, (h f.1).mp f.2 a⟩
      invFun := fun f => ⟨fun a => (f a).1, (h _).mpr fun a => (f a).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe, Fintype.card_fun, Finset.card_compl] using Fintype.card_congr e

/-- Theorem 1 of §8.6, with terms grouped by the number of excluded target
elements. The endpoint also handles empty source or target types. -/
theorem surjection_count (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    ((Fintype.card {f : A → B // Function.Surjective f}) : ℤ) =
      ∑ k ∈ Finset.range (Fintype.card B + 1),
        (-1 : ℤ) ^ k * (Fintype.card B).choose k *
          (((Fintype.card B - k : ℕ) : ℤ) ^ Fintype.card A) := by
  classical
  have h : (univ.inf fun b : B => (misses (A := A) b)ᶜ) =
      (univ.filter fun f : A → B => Function.Surjective f) := by
    ext f
    simp [Finset.mem_inf, misses, Function.Surjective]
  rw [Fintype.card_subtype, ← h, inclusion_exclusion_card_inf_compl]
  simp only [card_misses_inf, Nat.cast_pow]
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (∑ s ∈ (Finset.univ : Finset B).powersetCard k,
      (-1 : ℤ) ^ s.card * ((Fintype.card B - s.card : ℕ) : ℤ) ^ Fintype.card A) =
      (Fintype.card B).choose k •
        ((-1 : ℤ) ^ k * ((Fintype.card B - k : ℕ) : ℤ) ^ Fintype.card A) from
      Finset.sum_powersetCard k Finset.univ
        (fun j => (-1 : ℤ) ^ j * ((Fintype.card B - j : ℕ) : ℤ) ^ Fintype.card A)]
  rw [nsmul_eq_mul, mul_left_comm, mul_assoc]

end Surjections

end Rosen.DiscreteMaths.Chapter08

end

section

namespace Rosen.DiscreteMaths.Chapter08

/-- Section 8.6, Example 2: surjections from six elements to three. -/
theorem surjections_six_to_three :
    Fintype.card {f : Fin 6 → Fin 3 // Function.Surjective f} = 540 := by
  have h := surjection_count (Fin 6) (Fin 3)
  norm_num [Finset.sum_range_succ] at h
  exact Int.ofNat_inj.mp h

/-- Section 8.6, Example 3: assign five jobs to four employees with no one idle. -/
theorem surjections_five_to_four :
    Fintype.card {f : Fin 5 → Fin 4 // Function.Surjective f} = 240 := by
  have h := surjection_count (Fin 5) (Fin 4)
  norm_num [Finset.sum_range_succ] at h
  exact Int.ofNat_inj.mp h

end Rosen.DiscreteMaths.Chapter08

end
