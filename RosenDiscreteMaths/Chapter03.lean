import Mathlib.Data.List.Sort
import Mathlib.Tactic
import Mathlib.Computability.Halting
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order

/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Chapter 3: Algorithms

Search, sorting and greedy algorithms, asymptotic growth of functions,
and operation counts. This module formalizes core results and selected
examples from Sections 3.1–3.3.
-/

section

namespace Rosen.DiscreteMaths.Chapter03

section Algorithms

/-- Algorithm 1, with the initial element supplied separately. -/
def scanMaximum (first : ℤ) (remaining : List ℤ) : ℤ :=
  remaining.foldl max first

theorem scanMaximum_spec (first : ℤ) (remaining : List ℤ) :
    scanMaximum first remaining ∈ first :: remaining ∧
      ∀ x ∈ first :: remaining, x ≤ scanMaximum first remaining := by
  induction remaining generalizing first with
  | nil => simp [scanMaximum]
  | cons a rest ih =>
    change scanMaximum (max first a) rest ∈ first :: a :: rest ∧
      ∀ x ∈ first :: a :: rest, x ≤ scanMaximum (max first a) rest
    obtain ⟨hm, hu⟩ := ih (max first a)
    constructor
    · rcases List.mem_cons.mp hm with hm | hm
      · rw [hm]
        rcases le_total first a with h | h
        · simp [max_eq_right h]
        · simp [max_eq_left h]
      · simp [hm]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (le_max_left x a).trans (hu (max x a) (by simp))
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (le_max_right first x).trans (hu (max first x) (by simp))
      · exact hu _ (by simp [hx])

/-- Algorithm 2 uses a one-based position, with zero as the failure result. -/
def linearSearch (x : ℤ) (input : List ℤ) : ℕ :=
  ((input.findIdx? (· == x)).map (· + 1)).getD 0

theorem linearSearch_not_found (x : ℤ) (input : List ℤ) :
    linearSearch x input = 0 ↔ x ∉ input := by
  unfold linearSearch
  cases h : input.findIdx? (· == x) with
  | none =>
    have hh := List.findIdx?_eq_none_iff.mp h
    constructor
    · intro _ hx
      simpa using hh x hx
    · simp
  | some n =>
    obtain ⟨hn, he, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    have hm : x ∈ input := by
      have he' : input[n] = x := by simpa using he
      rw [← he']
      exact List.getElem_mem ..
    simp [hm]

theorem linearSearch_first_position {x : ℤ} {input : List ℤ} {i : ℕ} :
    linearSearch x input = i + 1 ↔
      ∃ hi : i < input.length, input[i] = x ∧
        ∀ j (hj : j < i), input[j]'(Nat.lt_trans hj hi) ≠ x := by
  unfold linearSearch
  have h : ((input.findIdx? (· == x)).map (· + 1)).getD 0 = i + 1 ↔
      input.findIdx? (· == x) = some i := by
    cases input.findIdx? (· == x) <;> simp
  rw [h, List.findIdx?_eq_some_iff_getElem]
  simp

/-- Algorithm 3, using inclusive endpoints. The width of the initial interval
provides fuel for its midpoint updates. -/
def binarySearchAux (a : ℕ → ℤ) (x : ℤ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, lo, _ => if a lo = x then some lo else none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if a mid < x then binarySearchAux a x fuel (mid + 1) hi
      else binarySearchAux a x fuel lo mid
    else if a lo = x then some lo else none

/-- Positive positions are indices, with zero reserved for a failed search. -/
def binarySearch (a : ℕ → ℤ) (x : ℤ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else (binarySearchAux a x n 1 n).getD 0

theorem binarySearchAux_sound (a : ℕ → ℤ) (x : ℤ) (fuel lo hi i : ℕ)
    (hbound : lo ≤ hi) (h : binarySearchAux a x fuel lo hi = some i) :
    lo ≤ i ∧ i ≤ hi ∧ a i = x := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [binarySearchAux] at h
    split at h
    · simp_all
    · contradiction
  | succ f ih =>
    simp only [binarySearchAux] at h
    split at h
    · split at h
      · obtain ⟨hl, hu, he⟩ := ih _ _ (by omega) h
        exact ⟨by omega, hu, he⟩
      · obtain ⟨hl, hu, he⟩ := ih _ _ (by omega) h
        exact ⟨hl, by omega, he⟩
    · split at h
      · simp_all
      · contradiction

theorem binarySearchAux_complete {a : ℕ → ℤ} {x : ℤ} (ha : StrictMono a)
    (fuel lo hi j : ℕ) (hf : hi - lo ≤ fuel) (hl : lo ≤ j) (hu : j ≤ hi)
    (hj : a j = x) : ∃ i, binarySearchAux a x fuel lo hi = some i := by
  induction fuel generalizing lo hi with
  | zero =>
    have he : lo = j := by omega
    subst j
    simp [binarySearchAux, hj]
  | succ f ih =>
    by_cases hh : lo < hi
    · let m := (lo + hi) / 2
      have h₁ : lo ≤ m := by dsimp [m]; omega
      have h₂ : m < hi := by dsimp [m]; omega
      by_cases hm : a m < x
      · have hjm : m + 1 ≤ j := by
          by_contra! hk
          have hle := ha.monotone (show j ≤ m by omega)
          omega
        simpa only [binarySearchAux, hh, if_true, show a ((lo + hi) / 2) < x from hm] using
          ih (m + 1) hi (by omega) hjm hu
      · have hjm : j ≤ m := by
          by_contra! hk
          have hlt := ha hk
          omega
        simpa only [binarySearchAux, hh, if_true, show ¬ a ((lo + hi) / 2) < x from hm,
          if_false] using ih lo m (by omega) hl hjm
    · have he : lo = j := by omega
      subst j
      simp [binarySearchAux, hh, hj]

theorem binarySearch_found_iff {a : ℕ → ℤ} {x : ℤ} (ha : StrictMono a) (n : ℕ) :
    binarySearch a x n ≠ 0 ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  by_cases hn : n = 0
  · subst n
    simp [binarySearch]
  rw [binarySearch, if_neg hn]
  cases h : binarySearchAux a x n 1 n with
  | none =>
    constructor
    · simp
    · rintro ⟨i, hl, hu, he⟩
      obtain ⟨j, hj⟩ := binarySearchAux_complete ha n 1 n i (by omega) hl hu he
      rw [h] at hj
      contradiction
  | some i =>
    obtain ⟨hl, hu, he⟩ := binarySearchAux_sound a x n 1 n i (by omega) h
    exact iff_of_true (by simp; omega) ⟨i, hl, hu, he⟩

/-- Insertion sort scans the input in order, inserting into the sorted prefix. -/
def prefixInsertionSort (xs : List ℤ) : List ℤ :=
  xs.foldl (fun sorted x => sorted.orderedInsert (· ≤ ·) x) []

theorem prefixInsertionSort_sorted (xs : List ℤ) :
    (prefixInsertionSort xs).Pairwise (· ≤ ·) := by
  have aux (ys acc : List ℤ) (ha : acc.Pairwise (· ≤ ·)) :
      (ys.foldl (fun sorted x => sorted.orderedInsert (· ≤ ·) x) acc).Pairwise (· ≤ ·) := by
    induction ys generalizing acc with
    | nil => exact ha
    | cons x ys ih => exact ih _ (ha.orderedInsert x _)
  exact aux xs [] List.Pairwise.nil

theorem prefixInsertionSort_perm (xs : List ℤ) : (prefixInsertionSort xs).Perm xs := by
  have aux (ys acc : List ℤ) :
      (ys.foldl (fun sorted x => sorted.orderedInsert (· ≤ ·) x) acc).Perm (acc ++ ys) := by
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons]
      exact (ih _).trans
        ((((List.perm_orderedInsert (· ≤ ·) y acc).append_right ys)).trans List.perm_middle.symm)
  simpa [prefixInsertionSort] using aux xs []

/-- One left-to-right pass moves the larger of each adjacent pair to the right. -/
def bubblePassFrom (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y :: tail => if x > y then y :: bubblePassFrom x tail else x :: bubblePassFrom y tail

def bubblePass : List ℤ → List ℤ
  | [] => []
  | x :: xs => bubblePassFrom x xs

theorem bubblePassFrom_perm (x : ℤ) (xs : List ℤ) :
    (bubblePassFrom x xs).Perm (x :: xs) := by
  induction xs generalizing x with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [bubblePassFrom]
    split
    · exact ((ih x).cons y).trans (.swap _ _ _)
    · exact (ih y).cons x

theorem bubblePass_perm (xs : List ℤ) : (bubblePass xs).Perm xs := by
  cases xs with
  | nil => exact .refl _
  | cons x xs => exact bubblePassFrom_perm x xs

/-- Further passes leave each completed suffix entry unchanged by stopping
one position earlier each round. -/
def bubbleSortAux : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | n + 1, xs => bubbleSortAux n (bubblePass (xs.take (n + 2)) ++ xs.drop (n + 2))

def bubbleSort (xs : List ℤ) : List ℤ := bubbleSortAux (xs.length - 1) xs

theorem bubbleSort_perm (xs : List ℤ) : (bubbleSort xs).Perm xs := by
  have aux (n : ℕ) (l : List ℤ) : (bubbleSortAux n l).Perm l := by
    induction n generalizing l with
    | zero => exact .refl _
    | succ n ih =>
      rw [bubbleSortAux]
      refine (ih _).trans ?_
      simpa using (bubblePass_perm (l.take (n + 2))).append_right (l.drop (n + 2))
  exact aux _ xs

theorem sorting_example :
    bubbleSort [3, 2, 4, 1, 5] = [1, 2, 3, 4, 5] ∧
      prefixInsertionSort [3, 2, 4, 1, 5] = [1, 2, 3, 4, 5] := by decide

/-- Algorithm 6 tests each admissible shift. If the pattern is longer than
the text there are no legal shifts. -/
def naiveStringMatches {α : Type*} [DecidableEq α] (text pattern : List α) : List ℕ :=
  (List.range (text.length + 1 - pattern.length)).filter
    (fun shift => decide ((text.drop shift).take pattern.length = pattern))

theorem naiveStringMatches_spec {α : Type*} [DecidableEq α] (text pattern : List α) (shift : ℕ) :
    shift ∈ naiveStringMatches text pattern ↔
      shift + pattern.length ≤ text.length ∧ (text.drop shift).take pattern.length = pattern := by
  simp only [naiveStringMatches, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact and_congr_left' (by omega)

/-- The interval of a talk is considered half-open: a talk may start when
the previous one finishes. -/
structure Talk where
  start : ℕ
  finish : ℕ
  deriving DecidableEq, Repr

/-- Scan the talks in increasing finish-time order, selecting the next talk
whose start is at or after the last selected finish. -/
def scheduleFrom (available : ℕ) : List Talk → List Talk
  | [] => []
  | t :: ts =>
    if available ≤ t.start then t :: scheduleFrom t.finish ts else scheduleFrom available ts

def scheduleTalks (talks : List Talk) : List Talk :=
  scheduleFrom 0 (talks.mergeSort fun a b => a.finish ≤ b.finish)

theorem scheduleFrom_sublist (available : ℕ) (talks : List Talk) :
    List.Sublist (scheduleFrom available talks) talks := by
  induction talks generalizing available with
  | nil => simp [scheduleFrom]
  | cons a rest ih =>
    simp only [scheduleFrom]
    split
    · exact (ih a.finish).cons₂ a
    · exact (ih available).cons a

theorem scheduleFrom_compatible (available : ℕ) (talks : List Talk)
    (h : ∀ t ∈ talks, t.start ≤ t.finish) :
    (∀ t ∈ scheduleFrom available talks, available ≤ t.start) ∧
      (scheduleFrom available talks).Pairwise (fun s t => s.finish ≤ t.start) := by
  induction talks generalizing available with
  | nil => simp [scheduleFrom]
  | cons a rest ih =>
    have ht : ∀ t ∈ rest, t.start ≤ t.finish := fun t ht => h t (by simp [ht])
    by_cases ha : available ≤ a.start
    · obtain ⟨hb, hs⟩ := ih a.finish ht
      rw [scheduleFrom, if_pos ha]
      refine ⟨?_, List.pairwise_cons.mpr ⟨hb, hs⟩⟩
      intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ha
      · exact ha.trans ((h a (by simp)).trans (hb t hm))
    · rw [scheduleFrom, if_neg ha]
      exact ih available ht

theorem scheduleTalks_compatible (talks : List Talk) (h : ∀ t ∈ talks, t.start ≤ t.finish) :
    (scheduleTalks talks).Pairwise (fun s t => s.finish ≤ t.start) := by
  apply (scheduleFrom_compatible 0 _ ?_).2
  intro t ht
  exact h t (List.mem_mergeSort.mp ht)

/-- Among chronological compatible sublists of the finish-time ordered input,
earliest-finish scheduling selects at least as many talks. At a feasible head,
replace the first chosen talk by that head and retain the same feasible tail. -/
theorem scheduleFrom_optimal (available : ℕ) (talks chosen : List Talk)
    (hsorted : talks.Pairwise (fun s t => s.finish ≤ t.finish))
    (hsub : chosen.Sublist talks)
    (havailable : ∀ t ∈ chosen, available ≤ t.start)
    (hcompatible : chosen.Pairwise (fun s t => s.finish ≤ t.start)) :
    chosen.length ≤ (scheduleFrom available talks).length := by
  induction talks generalizing available chosen with
  | nil =>
    have hnil := List.sublist_nil.mp hsub
    subst chosen
    simp [scheduleFrom]
  | cons a rest ih =>
    rw [scheduleFrom]
    by_cases ha : available ≤ a.start
    · rw [if_pos ha]
      cases chosen with
      | nil => simp
      | cons c cs =>
        have hle : a.finish ≤ c.finish := by
          rcases List.mem_cons.mp (hsub.subset (List.mem_cons_self)) with rfl | hc
          · exact le_rfl
          · exact (List.pairwise_cons.mp hsorted).1 _ hc
        have hcsub : cs.Sublist rest := hsub.of_cons_cons
        have hcavailable : ∀ t ∈ cs, a.finish ≤ t.start :=
          fun t ht => hle.trans ((List.pairwise_cons.mp hcompatible).1 t ht)
        have hlen := ih a.finish cs hsorted.of_cons hcsub hcavailable hcompatible.of_cons
        simpa only [List.length_cons, Nat.add_le_add_iff_right] using hlen
    · rw [if_neg ha]
      cases hsub with
      | cons _ hsub => exact ih available _ hsorted.of_cons hsub havailable hcompatible
      | cons₂ _ _ => exact (ha (havailable _ (List.mem_cons_self))).elim

end Algorithms

end Rosen.DiscreteMaths.Chapter03

end

section

namespace Rosen.DiscreteMaths.Chapter03

section CoinChange

/-- Algorithm 7 with an arbitrary denomination list in descending order.
Each output pair records a denomination and its count. The remaining value
is returned separately, since some denomination systems cannot make exact change. -/
def cashierWithRemainder : List ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | [], n => ([], n)
  | c :: cs, n =>
    let rest := cashierWithRemainder cs (n % c)
    ((c, n / c) :: rest.1, rest.2)

theorem cashierWithRemainder_preserves_value (coins : List ℕ) (n : ℕ) :
    let result := cashierWithRemainder coins n
    (result.1.map (fun (coin, count) => coin * count)).sum + result.2 = n := by
  induction coins generalizing n with
  | nil => simp [cashierWithRemainder]
  | cons c cs ih =>
    simp only [cashierWithRemainder, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc]
    change c * (n / c) +
      (((cashierWithRemainder cs (n % c)).1.map
        (fun (coin, count) => coin * count)).sum +
        (cashierWithRemainder cs (n % c)).2) = n
    rw [ih (n % c), Nat.div_add_mod]

/-- A payment using the four denominations from the chapter. -/
structure CoinChange where
  quarters : ℕ
  dimes : ℕ
  nickels : ℕ
  pennies : ℕ
  deriving DecidableEq, Repr

def CoinChange.value (c : CoinChange) : ℕ :=
  25 * c.quarters + 10 * c.dimes + 5 * c.nickels + c.pennies

def CoinChange.count (c : CoinChange) : ℕ :=
  c.quarters + c.dimes + c.nickels + c.pennies

/-- Algorithm 7, using quotient and remainder in place of repeated subtraction. -/
def cashier (n : ℕ) : CoinChange :=
  ⟨n / 25, n % 25 / 10, n % 25 % 10 / 5, n % 25 % 10 % 5⟩

/-- The optimized fixed-denomination cashier agrees with the general algorithm. -/
theorem cashier_agrees_with_general (n : ℕ) :
    cashierWithRemainder [25, 10, 5, 1] n =
      ([(25, (cashier n).quarters), (10, (cashier n).dimes),
        (5, (cashier n).nickels), (1, (cashier n).pennies)], 0) := by
  simp [cashierWithRemainder, cashier]
  omega

theorem cashier_value (n : ℕ) : (cashier n).value = n := by
  simp only [cashier, CoinChange.value]
  omega

theorem cashier_example : cashier 67 = ⟨2, 1, 1, 2⟩ := by decide

/-- The four exchanges in Lemma 1 forbid these patterns in any minimum-count payment. -/
theorem minimal_change_bounds (c : CoinChange)
    (h : ∀ b : CoinChange, b.value = c.value → c.count ≤ b.count) :
    c.dimes ≤ 2 ∧ c.nickels ≤ 1 ∧ c.pennies ≤ 4 ∧
    ¬ (c.dimes = 2 ∧ c.nickels = 1) := by
  have hd : c.dimes ≤ 2 := by
    by_contra! hd
    let b := {c with quarters := c.quarters + 1, dimes := c.dimes - 3, nickels := c.nickels + 1}
    have hb := h b (by simp only [b, CoinChange.value]; omega)
    simp only [b, CoinChange.count] at hb
    omega
  have hn : c.nickels ≤ 1 := by
    by_contra! hn
    let b := {c with dimes := c.dimes + 1, nickels := c.nickels - 2}
    have hb := h b (by simp only [b, CoinChange.value]; omega)
    simp only [b, CoinChange.count] at hb
    omega
  have hp : c.pennies ≤ 4 := by
    by_contra! hp
    let b := {c with nickels := c.nickels + 1, pennies := c.pennies - 5}
    have hb := h b (by simp only [b, CoinChange.value]; omega)
    simp only [b, CoinChange.count] at hb
    omega
  refine ⟨hd, hn, hp, ?_⟩
  rintro ⟨hd', hn'⟩
  let b := {c with quarters := c.quarters + 1, dimes := 0, nickels := 0}
  have hb := h b (by simp only [b, CoinChange.value]; omega)
  simp only [b, CoinChange.count] at hb
  omega

theorem minimal_change_value_without_quarters (c : CoinChange)
    (h : ∀ b : CoinChange, b.value = c.value → c.count ≤ b.count) :
    10 * c.dimes + 5 * c.nickels + c.pennies ≤ 24 := by
  obtain ⟨hd, hn, hp, hdn⟩ := minimal_change_bounds c h
  omega

/-- The bounds force a minimal payment to be exactly the one produced by the cashier. -/
theorem minimal_change_eq_cashier (c : CoinChange)
    (h : ∀ b : CoinChange, b.value = c.value → c.count ≤ b.count) :
    c = cashier c.value := by
  obtain ⟨hd, hn, hp, _⟩ := minimal_change_bounds c h
  have hr := minimal_change_value_without_quarters c h
  rcases c with ⟨q, d, k, p⟩
  simp only [cashier, CoinChange.value, CoinChange.mk.injEq] at *
  have hq : (25 * q + 10 * d + 5 * k + p) / 25 = q := by omega
  have hm : (25 * q + 10 * d + 5 * k + p) % 25 = 10 * d + 5 * k + p := by omega
  rw [hq, hm]
  omega

/-- Section 3.1, Theorem 1. The cashier always uses a minimum number of US coins. -/
theorem cashier_optimal (n : ℕ) (payment : CoinChange) (hp : payment.value = n) :
    (cashier n).count ≤ payment.count := by
  classical
  let P (k : ℕ) : Prop := ∃ c : CoinChange, c.value = n ∧ c.count = k
  have hP : ∃ k, P k := ⟨payment.count, payment, hp, rfl⟩
  obtain ⟨c, hc, hcount⟩ := Nat.find_spec hP
  have hm (b : CoinChange) (hb : b.value = c.value) : c.count ≤ b.count := by
    rw [hcount]
    exact Nat.find_min' hP ⟨b, hb.trans hc, rfl⟩
  rw [← hc, ← minimal_change_eq_cashier c hm]
  exact hm payment (hp.trans hc.symm)

/-- With nickels removed the same greedy rule can fail at 30 cents. -/
theorem cashier_without_nickels_counterexample :
    let n := 30
    let q := n / 25
    let d := n % 25 / 10
    let p := n % 25 % 10
    25 * q + 10 * d + p = n ∧ q + d + p = 6 ∧ 10 * 3 = n ∧ 3 < q + d + p := by
  decide

end CoinChange

end Rosen.DiscreteMaths.Chapter03

end

section

namespace Rosen.DiscreteMaths.Chapter03

open Nat.Partrec.Code

/-- Section 3.1: there is no computable decision procedure for whether a
partial-recursive program halts, even when its input is fixed in advance. -/
theorem no_halting_algorithm_at (n : ℕ) :
    ¬ ComputablePred (fun c : Nat.Partrec.Code => (eval c n).Dom) :=
  ComputablePred.halting_problem n

/-- Specializing a purported two-input decider to input zero gives a contradiction. -/
theorem no_halting_algorithm :
    ¬ ComputablePred (fun p : Nat.Partrec.Code × ℕ => (eval p.1 p.2).Dom) := by
  intro h
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp h
  apply no_halting_algorithm_at 0
  refine ComputablePred.computable_iff.mpr
    ⟨fun c => f (c, 0), hf.comp (Computable.id.pair (Computable.const 0)), ?_⟩
  exact funext fun c => congrFun he (c, 0)

end Rosen.DiscreteMaths.Chapter03

end

section

open Asymptotics Filter Polynomial
open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter03

section Growth

/-- Rosen's big-O definition as a positive multiplicative constant and a strict threshold. -/
def GrowthBound {α : Type*} [LT α] (f g : α → ℝ) : Prop :=
  ∃ (C : ℝ) (k : α), 0 < C ∧ ∀ x > k, |f x| ≤ C * |g x|

theorem growthBound_iff_isBigO (f g : ℝ → ℝ) :
    GrowthBound f g ↔ f =O[atTop] g := by
  rw [isBigO_iff]
  constructor
  · rintro ⟨C, k, _, h⟩
    exact ⟨C, eventually_atTop.2 ⟨k + 1, fun x hx => by
      simpa only [Real.norm_eq_abs] using h x (by linarith)⟩⟩
  · rintro ⟨C, h⟩
    obtain ⟨k, hk⟩ := eventually_atTop.1 h
    refine ⟨max C 1, k, zero_lt_one.trans_le (le_max_right _ _), fun x hx => ?_⟩
    exact (by simpa only [Real.norm_eq_abs] using hk x hx.le :
      |f x| ≤ C * |g x|).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- Theorem 1 of §3.2. The zero polynomial is allowed. -/
theorem polynomial_growth_upper (p : ℝ[X]) (n : ℕ) (h : p.degree ≤ n) :
    GrowthBound p.eval (fun x => x ^ n) := by
  apply (growthBound_iff_isBigO _ _).mpr
  have hd : p.degree ≤ ((X : ℝ[X]) ^ n).degree := by simpa using h
  simpa using p.isBigO_atTop_of_degree_le ((X : ℝ[X]) ^ n) hd

/-- Theorem 2 of §3.2. The magnitudes in the maximum permit both signs. -/
theorem growthBound_add_max {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (h₁ : GrowthBound f₁ g₁) (h₂ : GrowthBound f₂ g₂) :
    GrowthBound (fun x => f₁ x + f₂ x) (fun x => max |g₁ x| |g₂ x|) := by
  obtain ⟨C₁, k₁, hC₁, hg₁⟩ := h₁
  obtain ⟨C₂, k₂, hC₂, hg₂⟩ := h₂
  refine ⟨C₁ + C₂, max k₁ k₂, add_pos hC₁ hC₂, fun x hx => ?_⟩
  let m := max |g₁ x| |g₂ x|
  have hm : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  have h₁ := (hg₁ x ((le_max_left _ _).trans_lt hx)).trans
    (mul_le_mul_of_nonneg_left (show |g₁ x| ≤ m from le_max_left _ _) hC₁.le)
  have h₂ := (hg₂ x ((le_max_right _ _).trans_lt hx)).trans
    (mul_le_mul_of_nonneg_left (show |g₂ x| ≤ m from le_max_right _ _) hC₂.le)
  change |f₁ x + f₂ x| ≤ (C₁ + C₂) * |m|
  rw [abs_of_nonneg hm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- Corollary 1 of §3.2. -/
theorem growthBound_add {f₁ f₂ g : ℝ → ℝ} (h₁ : GrowthBound f₁ g) (h₂ : GrowthBound f₂ g) :
    GrowthBound (fun x => f₁ x + f₂ x) g := by
  apply (growthBound_iff_isBigO _ _).mpr
  exact ((growthBound_iff_isBigO _ _).mp h₁).add ((growthBound_iff_isBigO _ _).mp h₂)

/-- Theorem 3 of §3.2. -/
theorem growthBound_mul {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (h₁ : GrowthBound f₁ g₁) (h₂ : GrowthBound f₂ g₂) :
    GrowthBound (fun x => f₁ x * f₂ x) (fun x => g₁ x * g₂ x) := by
  apply (growthBound_iff_isBigO _ _).mpr
  exact ((growthBound_iff_isBigO _ _).mp h₁).mul ((growthBound_iff_isBigO _ _).mp h₂)

/-- The positive-constant lower bound defining Rosen's big-Omega relation. -/
def GrowthLowerBound (f g : ℝ → ℝ) : Prop :=
  ∃ C k : ℝ, 0 < C ∧ ∀ x > k, C * |g x| ≤ |f x|

theorem growthLowerBound_iff_reverse_bigO (f g : ℝ → ℝ) :
    GrowthLowerBound f g ↔ GrowthBound g f := by
  constructor
  · rintro ⟨C, k, hC, h⟩
    refine ⟨C⁻¹, k, inv_pos.mpr hC, fun x hx => ?_⟩
    rw [← div_eq_inv_mul, le_div_iff₀ hC, mul_comm]
    exact h x hx
  · rintro ⟨C, k, hC, h⟩
    refine ⟨C⁻¹, k, inv_pos.mpr hC, fun x hx => ?_⟩
    rw [← div_eq_inv_mul, div_le_iff₀ hC, mul_comm]
    exact h x hx

/-- Mutual big-O bounds express Rosen's big-Theta relation. -/
def GrowthOrder (f g : ℝ → ℝ) : Prop := GrowthBound f g ∧ GrowthBound g f

theorem growthOrder_iff_isTheta (f g : ℝ → ℝ) :
    GrowthOrder f g ↔ f =Θ[atTop] g := by
  exact and_congr (growthBound_iff_isBigO _ _) (growthBound_iff_isBigO _ _)

/-- Theorem 4 of §3.2. Exact degree records that the leading coefficient is nonzero. -/
theorem polynomial_growth_order (p : ℝ[X]) (n : ℕ) (h : p.degree = n) :
    GrowthOrder p.eval (fun x => x ^ n) := by
  refine ⟨polynomial_growth_upper p n h.le, (growthBound_iff_isBigO _ _).mpr ?_⟩
  have hd : ((X : ℝ[X]) ^ n).degree ≤ p.degree := by simp [h]
  simpa using Polynomial.isBigO_atTop_of_degree_le ((X : ℝ[X]) ^ n) p hd

/-- Example 2 of §3.2, with explicit witnesses. -/
theorem seven_square_is_bigO_cube :
    GrowthBound (fun x => 7 * x ^ 2) (fun x => x ^ 3) := by
  refine ⟨7, 1, by norm_num, fun x hx => ?_⟩
  have hx₀ : 0 ≤ x := by linarith
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x - 1 by linarith)]) (by norm_num)

/-- The real-variable counterpart of Example 3. -/
theorem square_is_not_bigO_linear :
    ¬ GrowthBound (fun x => x ^ 2) (fun x => x) := by
  rintro ⟨C, k, hC, h⟩
  let x := max C k + 1
  have hCx : C < x := (le_max_left C k).trans_lt (by dsimp [x]; linarith)
  have hkx : k < x := (le_max_right C k).trans_lt (by dsimp [x]; linarith)
  have hx : 0 < x := hC.trans hCx
  have hb := h x hkx
  rw [abs_of_nonneg (sq_nonneg x), abs_of_pos hx, pow_two] at hb
  exact (mul_lt_mul_of_pos_right hCx hx).not_ge hb

/-- Example 3 of §3.2, for positive-integer inputs beyond the threshold. -/
theorem nat_square_is_not_bigO_linear :
    ¬ GrowthBound (fun n : ℕ => (n : ℝ) ^ 2) (fun n => (n : ℝ)) := by
  rintro ⟨C, k, hC, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C (k : ℝ))
  have hCn : C < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hkn : k < n := by
    exact_mod_cast (le_max_right C (k : ℝ)).trans_lt hn
  have hp := hC.trans hCn
  have hb := h n hkn
  rw [abs_of_nonneg (sq_nonneg (n : ℝ)), abs_of_pos hp, pow_two] at hb
  exact (mul_lt_mul_of_pos_right hCn hp).not_ge hb

end Growth

end Rosen.DiscreteMaths.Chapter03

end

section

open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter03

section ComparisonCosts

/-- The maximum scan has one loop test and one key comparison per
remaining element, followed by a final failing loop test. -/
def maximumScanComparisonCost : ℕ → ℕ
  | 0 => 1
  | remaining + 1 => maximumScanComparisonCost remaining + 2

theorem maximumScanComparisonCost_exact (remaining : ℕ) :
    maximumScanComparisonCost remaining = 2 * remaining + 1 := by
  induction remaining with
  | zero => rfl
  | succ n ih =>
    rw [maximumScanComparisonCost, ih]
    omega

theorem maximumComparisonCost_exact {n : ℕ} (hn : 0 < n) :
    maximumScanComparisonCost (n - 1) = 2 * n - 1 := by
  rw [maximumScanComparisonCost_exact]
  omega

/-- Comparison cost of linear search, counting both loop tests and the
final index test as in §3.3. On a hit there is no additional loop test. -/
def linearSearchComparisonCost [DecidableEq α] (key : α) : List α → ℕ
  | [] => 2
  | a :: as => if a = key then 3 else linearSearchComparisonCost key as + 2

theorem linearSearchComparisonCost_le [DecidableEq α] (key : α) (as : List α) :
    linearSearchComparisonCost key as ≤ 2 * as.length + 2 := by
  induction as with
  | nil => simp [linearSearchComparisonCost]
  | cons a as ih =>
    simp only [linearSearchComparisonCost, List.length_cons]
    split <;> omega

theorem linearSearchComparisonCost_of_not_mem [DecidableEq α] (key : α)
    (as : List α) (h : key ∉ as) :
    linearSearchComparisonCost key as = 2 * as.length + 2 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ha : a ≠ key := fun e => h (e ▸ List.mem_cons_self)
    have hs : key ∉ as := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [linearSearchComparisonCost, ha, ih hs]
    omega

/-- With a first hit at the end of a prefix, each preceding key costs
two comparisons and the hit costs three. -/
theorem linearSearchComparisonCost_first_hit [DecidableEq α] (key : α)
    (before after : List α) (h : key ∉ before) :
    linearSearchComparisonCost key (before ++ key :: after) = 2 * before.length + 3 := by
  induction before with
  | nil => simp [linearSearchComparisonCost]
  | cons a as ih =>
    have ha : a ≠ key := fun e => h (e ▸ List.mem_cons_self)
    have hs : key ∉ as := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [linearSearchComparisonCost, ha, ih hs]
    omega

/-- When the first hit is uniformly distributed across the (n) positions,
the mean of the costs (3,5,ldots,2n+1) is (n+2). -/
theorem linearSearchComparisonCost_mean {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range n, (2 * (i : ℚ) + 3)) / (n : ℚ) = (n : ℚ) + 2 := by
  have hsum : (∑ i ∈ Finset.range n, (i : ℚ)) * 2 =
      (n : ℚ) * ((n : ℚ) - 1) := by
    have ht := congrArg (fun m : ℕ => (m : ℚ)) (Finset.sum_range_id_mul_two n)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at ht
    exact ht
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply (div_eq_iff hq).2
  linarith

/-- The worst branch leaves at most the ceiling of half the candidates.
The two comparisons for the final candidate are included. -/
def binarySearchComparisonBound (n : ℕ) : ℕ :=
  if h : 1 < n then 2 + binarySearchComparisonBound ((n + 1) / 2) else 2
termination_by n
decreasing_by omega

theorem binarySearchComparisonBound_le_pow (k n : ℕ) (h : n ≤ 2 ^ k) :
    binarySearchComparisonBound n ≤ 2 * k + 2 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [binarySearchComparisonBound, dif_neg (by omega)]
  | succ k ih =>
    rw [binarySearchComparisonBound]
    split
    · rw [pow_succ] at h
      have hhalf : (n + 1) / 2 ≤ 2 ^ k := by omega
      have hc := ih _ hhalf
      omega
    · omega

theorem binarySearchComparisonBound_exact_pow (k : ℕ) :
    binarySearchComparisonBound (2 ^ k) = 2 * k + 2 := by
  induction k with
  | zero =>
    rw [pow_zero, binarySearchComparisonBound]
    rfl
  | succ k ih =>
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    rw [pow_succ, binarySearchComparisonBound, dif_pos (by omega)]
    have hhalf : (2 ^ k * 2 + 1) / 2 = 2 ^ k := by omega
    rw [hhalf, ih]
    omega

theorem binarySearchComparisonBound_logarithmic (n : ℕ) :
    binarySearchComparisonBound n ≤ 2 * Nat.clog 2 n + 2 :=
  binarySearchComparisonBound_le_pow _ _ (Nat.le_pow_clog (by decide) n)

/-- Each pass of the fixed bubble sort schedule compares adjacent keys. -/
def bubblePassComparisonCost (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, i

theorem bubblePassComparisonCost_exact (n : ℕ) :
    bubblePassComparisonCost n = n * (n - 1) / 2 :=
  Finset.sum_range_id n

/-- Insertion sort's worst-case schedule includes the comparison with
the key itself at the end of an unsuccessful scan of its sorted prefix. -/
def insertionPassComparisonCost (n : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (n + 1), i) - 1

theorem insertionPassComparisonCost_exact (n : ℕ) :
    insertionPassComparisonCost n = n * (n + 1) / 2 - 1 := by
  unfold insertionPassComparisonCost
  rw [Finset.sum_range_id]
  simp [Nat.mul_comm]

/-- The brute-force closest-pair loop visits each earlier index once. -/
theorem closestPairComparisonCost_exact (n : ℕ) :
    (∑ i ∈ Finset.range n, (Finset.range i).card) = n * (n - 1) / 2 := by
  simp only [Finset.card_range, Finset.sum_range_id]

end ComparisonCosts

section MatrixCosts

/-- The direct matrix product takes (k) scalar products per entry. -/
def matrixScalarMultiplications (m k n : ℕ) : ℕ :=
  ∑ _i ∈ Finset.range m, ∑ _j ∈ Finset.range n, k

theorem matrixScalarMultiplications_exact (m k n : ℕ) :
    matrixScalarMultiplications m k n = m * k * n := by
  simp [matrixScalarMultiplications, Nat.mul_left_comm, Nat.mul_comm]

/-- Summing the (k) products needs only (k-1) additions when the
first product initializes a nonempty dot product. The literal zero-initialized
pseudocode instead uses (k) additions per entry. -/
def matrixScalarAdditions (m k n : ℕ) : ℕ :=
  ∑ _i ∈ Finset.range m, ∑ _j ∈ Finset.range n, (k - 1)

theorem matrixScalarAdditions_exact (m k n : ℕ) :
    matrixScalarAdditions m k n = m * n * (k - 1) := by
  simp [matrixScalarAdditions, Nat.mul_assoc]

/-- Each pass through the innermost Boolean product loop computes one
AND and one OR. -/
def booleanMatrixBitOperations (m k n : ℕ) : ℕ :=
  ∑ _i ∈ Finset.range m, ∑ _j ∈ Finset.range n, 2 * k

theorem booleanMatrixBitOperations_square (n : ℕ) :
    booleanMatrixBitOperations n n n = 2 * n ^ 3 := by
  simp [booleanMatrixBitOperations]
  ring

/-- In §3.3 Example 9, multiplying the second and third matrices first
costs fewer integer multiplications. -/
theorem matrixChain_order_example :
    matrixScalarMultiplications 20 40 10 + matrixScalarMultiplications 30 20 10 = 14000 ∧
    matrixScalarMultiplications 30 20 40 + matrixScalarMultiplications 30 40 10 = 36000 ∧
    (14000 : ℕ) < 36000 := by
  norm_num [matrixScalarMultiplications_exact]

end MatrixCosts

end Rosen.DiscreteMaths.Chapter03

end
