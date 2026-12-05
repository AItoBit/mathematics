import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chapter 2. Numbers of Various Sorts

A Lean companion to Michael Spivak, *Calculus*, chapter 2, pp. 21–35.
With Lean and Mathlib v4.28.0, run
`lake env lean /path/to/SpivakChapter02.lean` from a Mathlib checkout.

Spivak's natural numbers start at one. Where Lean's ℕ also contributes zero,
the matter is made explicit by positive hypotheses or by starting a sum at one.
-/

namespace Spivak.Calculus.Chapter02

open Finset
open scoped BigOperators

section Induction

/-- Induction on the positive natural numbers. -/
theorem positiveInduction {P : ℕ → Prop} (h₁ : P 1)
    (hs : ∀ k, 0 < k → P k → P (k + 1)) (n : ℕ) (hn : 0 < n) : P n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => exact h₁
    | succ n ih => exact hs (n + 1) (by omega) (ih (by omega))

/-- A nonempty set of positive integers has a least element, by ordinary induction. -/
theorem positiveWellOrdering (S : Set ℕ) (hpos : ∀ n ∈ S, 0 < n)
    (hne : S.Nonempty) : ∃ m ∈ S, ∀ n ∈ S, m ≤ n := by
  by_contra h
  have hd : ∀ k, ∀ n ∈ S, n ≤ k → False := by
    intro k
    induction k with
    | zero => exact fun n hn hk => by have := hpos n hn; omega
    | succ k ih =>
      intro n hn hk
      rcases lt_or_eq_of_le hk with hk | rfl
      · exact ih n hn (by omega)
      · apply h
        exact ⟨k + 1, hn, fun m hm => by
          by_contra! hmn
          exact ih m hm (by omega)⟩
  obtain ⟨n, hn⟩ := hne
  exact hd n n hn le_rfl

theorem problem09 (S : Set ℕ) {n₀ : ℕ} (h₀ : n₀ ∈ S)
    (hs : ∀ k ∈ S, k + 1 ∈ S) (n : ℕ) (hn : n₀ ≤ n) : n ∈ S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => simpa using h₀
  | succ m ih => exact hs _ ih

/-- Problem 10. Induction from well-ordering of the positive natural numbers. -/
theorem problem10
    (well : ∀ S : Set ℕ, (∀ n ∈ S, 0 < n) → S.Nonempty →
      ∃ m ∈ S, ∀ n ∈ S, m ≤ n)
    {P : ℕ → Prop} (h₁ : P 1) (hs : ∀ k, 0 < k → P k → P (k + 1))
    {n : ℕ} (hn : 0 < n) : P n := by
  by_contra hnP
  obtain ⟨m, ⟨hm, hmP⟩, hmin⟩ :=
    well {k | 0 < k ∧ ¬P k} (fun _ hk => hk.1) ⟨n, hn, hnP⟩
  have hm₁ : m ≠ 1 := fun h => hmP (h ▸ h₁)
  have hpred : P (m - 1) := by
    by_contra hf
    have := hmin (m - 1) ⟨by omega, hf⟩
    omega
  apply hmP
  simpa [show m - 1 + 1 = m by omega] using hs (m - 1) (by omega) hpred

/-- Problem 11. Strengthen the induction invariant to cover every smaller positive integer. -/
theorem problem11 {P : ℕ → Prop} (h₁ : P 1)
    (hs : ∀ k, 0 < k → (∀ j, 0 < j → j ≤ k → P j) → P (k + 1))
    {n : ℕ} (hn : 0 < n) : P n := by
  have h : ∀ k, 0 < k → ∀ j, 0 < j → j ≤ k → P j := by
    apply positiveInduction
    · intro j hj hj'
      rwa [show j = 1 by omega]
    · intro k hk ih j hj hj'
      by_cases he : j = k + 1
      · exact he ▸ hs k hk ih
      · exact ih j hj (by omega)
  exact h n hn n hn le_rfl

theorem factorialRecursion (n : ℕ) :
    (1 : ℕ).factorial = 1 ∧ (n + 1).factorial = (n + 1) * n.factorial :=
  ⟨rfl, Nat.factorial_succ n⟩

theorem sumRecursion {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ k ∈ range (n + 1), f (k + 1)) = (∑ k ∈ range n, f (k + 1)) + f (n + 1) :=
  sum_range_succ _ _

theorem noIntInverseOfTwo : ¬∃ n : ℤ, 2 * n = 1 := by omega

end Induction

section FiniteSums

theorem sumFirstNaturals (n : ℕ) :
    (∑ i ∈ range n, ((i : ℚ) + 1)) = (n : ℚ) * (n + 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem problem01_i (n : ℕ) :
    (∑ i ∈ range n, ((i : ℚ) + 1)^2) = (n : ℚ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem problem01_ii (n : ℕ) :
    (∑ i ∈ range n, ((i : ℚ) + 1)^3) = (∑ i ∈ range n, ((i : ℚ) + 1))^2 := by
  rw [sumFirstNaturals]
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem problem02_i (n : ℕ) : (∑ i ∈ range n, (2 * (i : ℚ) + 1)) = (n : ℚ)^2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem problem02_ii (n : ℕ) :
    (∑ i ∈ range n, (2 * (i : ℚ) + 1)^2) = (n : ℚ) * (4 * (n : ℚ)^2 - 1) / 3 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem problem03_factorial {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℚ) = n.factorial / (k.factorial * (n - k).factorial) := by
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast (mul_assoc (n.choose k) k.factorial (n - k).factorial).symm.trans
    (Nat.choose_mul_factorial_mul_factorial hk)

theorem problem03_a (n k : ℕ) :
    (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
  Nat.choose_succ_succ _ _

theorem problem03_b {n k : ℕ} (hk : k ≤ n) :
    ∃ a : ℕ, (a : ℚ) = n.factorial / (k.factorial * (n - k).factorial) ∧ 0 < a :=
  ⟨n.choose k, problem03_factorial hk, Nat.choose_pos hk⟩

theorem problem03_c (n k : ℕ) :
    ((Icc 1 n).powersetCard k).card = n.choose k := by
  rw [card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

theorem problem03_d {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) :
    (a + b)^n = ∑ j ∈ range (n + 1), a^(n-j) * b^j * (n.choose j : R) := by
  simpa [add_comm, mul_comm, mul_left_comm] using (add_pow b a n)

theorem problem03_e_i (n : ℕ) : (∑ j ∈ range (n + 1), n.choose j) = 2^n :=
  Nat.sum_range_choose n

theorem problem03_e_ii {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range (n + 1), (-1 : ℤ)^j * (n.choose j : ℤ)) = 0 := by
  have h := problem03_d (1 : ℤ) (-1) n
  simpa [zero_pow hn.ne'] using h.symm

theorem problem03_e_parity {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ (range (n + 1)).filter (fun j => Even j), n.choose j) = 2^(n-1) ∧
    (∑ j ∈ (range (n + 1)).filter (fun j => ¬Even j), n.choose j) = 2^(n-1) := by
  classical
  let s := range (n + 1)
  let E := s.filter (fun j => Even j)
  let O := s.filter (fun j => ¬Even j)
  have htotal : (∑ j ∈ E, n.choose j) + (∑ j ∈ O, n.choose j) = 2^n := by
    change (∑ j ∈ s.filter (fun j => Even j), n.choose j) +
      (∑ j ∈ s.filter (fun j => ¬Even j), n.choose j) = 2^n
    rw [sum_filter_add_sum_filter_not]
    exact problem03_e_i n
  have hdiff : (∑ j ∈ E, (n.choose j : ℤ)) - (∑ j ∈ O, (n.choose j : ℤ)) = 0 := by
    change (∑ j ∈ s.filter (fun j => Even j), (n.choose j : ℤ)) -
      (∑ j ∈ s.filter (fun j => ¬Even j), (n.choose j : ℤ)) = 0
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    convert problem03_e_ii hn using 1
    apply sum_congr rfl
    intro j _
    by_cases hh : Even j
    · simp [hh, hh.neg_one_pow]
    · have ho : Odd j := Nat.not_even_iff_odd.mp hh
      simp [hh, ho.neg_one_pow]
  rw [← Nat.cast_sum, ← Nat.cast_sum, sub_eq_zero] at hdiff
  have heq : (∑ j ∈ E, n.choose j) = ∑ j ∈ O, n.choose j := by exact_mod_cast hdiff
  have hpow : (2 : ℕ)^n = 2^(n-1) * 2 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
  change (∑ j ∈ E, n.choose j) = 2^(n-1) ∧ (∑ j ∈ O, n.choose j) = 2^(n-1)
  omega

theorem problem03_e_iii {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ (range (n + 1)).filter (fun j => Odd j), n.choose j) = 2^(n-1) := by
  simpa only [Nat.not_even_iff_odd] using (problem03_e_parity hn).2

theorem problem03_e_iv {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ (range (n + 1)).filter (fun j => Even j), n.choose j) = 2^(n-1) :=
  (problem03_e_parity hn).1

theorem problem04_a (n m k : ℕ) :
    (∑ i ∈ range (k + 1), n.choose i * m.choose (k - i)) = (n + m).choose k := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem problem04_b (n : ℕ) :
    (∑ k ∈ range (n + 1), (n.choose k)^2) = (2*n).choose n := Nat.sum_range_choose_sq n

theorem problem05_a (n : ℕ) (r : ℝ) (hr : r ≠ 1) :
    (∑ k ∈ range (n + 1), r^k) = (1 - r^(n + 1)) / (1-r) := by
  have hd : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  induction n with
  | zero => simp [hd]
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ r (n + 1)]
    field_simp
    ring

theorem problem05_b (n : ℕ) (r : ℝ) (hr : r ≠ 1) :
    (∑ k ∈ range (n + 1), r^k) = (1 - r^(n + 1)) / (1-r) := by
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hr))).2
  have h := geom_sum_mul r (n+1)
  linarith only [show (∑ k ∈ range (n + 1), r^k) * (1-r) =
    -((∑ k ∈ range (n + 1), r^k) * (r-1)) by ring, h]

theorem problem05_at_one (n : ℕ) :
    (∑ k ∈ range (n+1), (1 : ℝ)^k) = (n : ℝ)+1 := by simp

/-- Cancelling consecutive terms in a sum indexed by 1 through n. -/
private theorem telescope {R : Type*} [AddCommGroup R] (f : ℕ → R) (n : ℕ) :
    (∑ k ∈ range n, (f (k+2) - f (k+1))) = f (n+1) - f 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; abel

private theorem sumDifferencePow (p n : ℕ) :
    (∑ k ∈ range n, (((k : ℚ)+2)^p - ((k : ℚ)+1)^p)) = ((n : ℚ)+1)^p - 1 := by
  simpa [Nat.cast_add] using telescope (fun k => (k : ℚ)^p) n

theorem problem06_i (n : ℕ) :
    (∑ k ∈ range n, ((k : ℚ)+1)^3) = ((n : ℚ)*(n+1)/2)^2 := by
  have h := sumDifferencePow 4 n
  have he : (∑ k ∈ range n, (((k : ℚ)+2)^4 - ((k : ℚ)+1)^4)) =
      4*(∑ k ∈ range n, ((k : ℚ)+1)^3) + 6*(∑ k ∈ range n, ((k : ℚ)+1)^2) +
        4*(∑ k ∈ range n, ((k : ℚ)+1)) + n := by
    have hconst : (∑ _ ∈ range n, (1 : ℚ)) = n := by simp
    rw [← hconst, mul_sum, mul_sum, mul_sum]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [he, problem01_i, sumFirstNaturals] at h
  linarith only [h]

theorem problem06_ii (n : ℕ) :
    (∑ k ∈ range n, ((k : ℚ)+1)^4) =
      (n : ℚ)*(n+1)*(2*n+1)*(3*(n : ℚ)^2+3*n-1)/30 := by
  have h := sumDifferencePow 5 n
  have he : (∑ k ∈ range n, (((k : ℚ)+2)^5 - ((k : ℚ)+1)^5)) =
      5*(∑ k ∈ range n, ((k : ℚ)+1)^4) + 10*(∑ k ∈ range n, ((k : ℚ)+1)^3) +
      10*(∑ k ∈ range n, ((k : ℚ)+1)^2) + 5*(∑ k ∈ range n, ((k : ℚ)+1)) + n := by
    have hconst : (∑ _ ∈ range n, (1 : ℚ)) = n := by simp
    rw [← hconst, mul_sum, mul_sum, mul_sum, mul_sum]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [he, problem06_i, problem01_i, sumFirstNaturals] at h
  linarith only [h]

theorem problem06_iii (n : ℕ) :
    (∑ k ∈ range n, (1 : ℚ) / ((k+1)*(k+2))) = 1 - 1/(n+1) := by
  calc
    _ = ∑ k ∈ range n, ((1 : ℚ)/(k+1) - 1/(k+2)) := by
      apply sum_congr rfl
      intro k _
      field_simp
      ring
    _ = _ := by
      have h := telescope (fun k => -(1 : ℚ)/(k : ℚ)) n
      simpa [Nat.cast_add, sub_eq_add_neg, neg_div, one_div, add_comm, add_left_comm, add_assoc] using h

theorem problem06_iv (n : ℕ) :
    (∑ k ∈ range n, (2*(k : ℚ)+3)/(((k:ℚ)+1)^2*((k:ℚ)+2)^2)) = 1 - 1/((n:ℚ)+1)^2 := by
  calc
    _ = ∑ k ∈ range n, ((1 : ℚ)/(k+1)^2 - 1/(k+2)^2) := by
      apply sum_congr rfl
      intro k _
      field_simp
      ring
    _ = _ := by
      have h := telescope (fun k => -(1 : ℚ)/(k : ℚ)^2) n
      simpa [Nat.cast_add, sub_eq_add_neg, neg_div, one_div, add_comm, add_left_comm, add_assoc] using h

/-- The binomial expansion of a consecutive power difference produces a
recurrence for power sums, with every earlier sum having smaller exponent. -/
theorem problem07_telescoping (p n : ℕ) :
    ((p : ℚ)+1)*(∑ k ∈ range n, ((k : ℚ)+1)^p) =
      ((n : ℚ)+1)^(p+1)-1 -
        ∑ j ∈ range p, ((p+1).choose j : ℚ)*(∑ k ∈ range n, ((k : ℚ)+1)^j) := by
  have hstep (k : ℕ) :
      ((k : ℚ)+2)^(p+1)-((k : ℚ)+1)^(p+1) =
        ∑ j ∈ range (p+1), ((p+1).choose j : ℚ)*((k : ℚ)+1)^j := by
    have h := problem03_d (1 : ℚ) ((k : ℚ)+1) (p+1)
    rw [sum_range_succ] at h
    simp only [one_pow, one_mul, Nat.choose_self, Nat.cast_one, mul_one] at h
    rw [show (k : ℚ)+2 = 1+((k : ℚ)+1) by ring, h, add_sub_cancel_right]
    exact sum_congr rfl (fun j _ => mul_comm _ _)
  have h := sumDifferencePow (p+1) n
  simp_rw [hstep] at h
  rw [sum_comm] at h
  simp_rw [← mul_sum] at h
  rw [sum_range_succ, Nat.choose_succ_self_right, Nat.cast_succ] at h
  linarith only [h]

open Polynomial in
/-- Problem 7 by complete induction on the exponent, using the telescoping recurrence. -/
theorem problem07_polynomial (p : ℕ) :
    ∃ q : ℚ[X], q.natDegree ≤ p ∧ ∀ n : ℕ,
      (∑ k ∈ range n, ((k : ℚ)+1)^p) = (n : ℚ)^(p+1)/(p+1) + q.eval (n : ℚ) := by
  classical
  induction p using Nat.strong_induction_on with
  | h p ih =>
    let lower (j : ℕ) : ℚ[X] := if hj : j < p then (ih j hj).choose else 0
    let previous (j : ℕ) : ℚ[X] := C (1/((j : ℚ)+1))*X^(j+1) + lower j
    let leadingRemainder : ℚ[X] := (∑ j ∈ range (p+1), C ((p+1).choose j : ℚ)*X^j)-1
    let correction : ℚ[X] := ∑ j ∈ range p, C ((p+1).choose j : ℚ)*previous j
    have hprev (j : ℕ) (hj : j < p) : (previous j).natDegree ≤ p := by
      apply natDegree_add_le_of_degree_le
      · refine (natDegree_C_mul_le _ _).trans ?_
        simpa using Nat.succ_le_of_lt hj
      · have hd := (ih j hj).choose_spec.1
        simpa [lower, hj] using hd.trans hj.le
    have hleading : leadingRemainder.natDegree ≤ p := by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply natDegree_sum_le_of_forall_le
        intro j hj
        refine (natDegree_C_mul_le _ _).trans ?_
        have hjp : j ≤ p := Nat.le_of_lt_succ (mem_range.mp hj)
        simpa using hjp
      · simp
    have hcor : correction.natDegree ≤ p := by
      apply natDegree_sum_le_of_forall_le
      intro j hj
      exact (natDegree_C_mul_le _ _).trans (hprev j (mem_range.mp hj))
    refine ⟨C (1/((p : ℚ)+1))*(leadingRemainder-correction), ?_, ?_⟩
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hleading hcor))
    · intro n
      have hleval : leadingRemainder.eval (n : ℚ) = ((n : ℚ)+1)^(p+1) - (n : ℚ)^(p+1) - 1 := by
        have he := problem03_d (1 : ℚ) (n : ℚ) (p+1)
        rw [sum_range_succ] at he
        simp only [one_pow, one_mul, Nat.choose_self, Nat.cast_one, mul_one] at he
        simp only [leadingRemainder, eval_sub, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_one]
        rw [add_comm (n : ℚ) 1, he, add_sub_cancel_right]
        congr 1
        exact sum_congr rfl (fun j _ => mul_comm _ _)
      have hceval : correction.eval (n : ℚ) =
          ∑ j ∈ range p, ((p+1).choose j : ℚ)*(∑ k ∈ range n, ((k : ℚ)+1)^j) := by
        simp only [correction, eval_finset_sum, eval_mul, eval_C]
        apply sum_congr rfl
        intro j hj
        have hjp := mem_range.mp hj
        have hval := (ih j hjp).choose_spec.2 n
        rw [hval]
        simp only [previous, lower, dif_pos hjp, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        ring
      simp only [eval_mul, eval_C, eval_sub]
      rw [hleval, hceval]
      have h := problem07_telescoping p n
      have hp : (p : ℚ)+1 ≠ 0 := by positivity
      field_simp
      linarith only [h]

/-- The leading term is separated from the lower powers. -/
theorem problem07 (p : ℕ) :
    ∃ c : ℕ → ℚ, ∀ n : ℕ,
      (∑ k ∈ Ico 1 (n+1), (k : ℚ)^p) =
        (n : ℚ)^(p+1)/(p+1) + ∑ i ∈ range p, c i * (n : ℚ)^(p-i) := by
  refine ⟨fun i => bernoulli' (i+1) * ((p+1).choose (i+1) : ℚ) / (p+1), ?_⟩
  intro n
  rw [sum_Ico_pow, sum_range_succ']
  simp only [bernoulli'_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show p + 1 - (i + 1) = p - i by omega]
  ring

end FiniteSums

section IrrationalNumbers

theorem problem08 (n : ℕ) : Even n ∨ Odd n := by
  induction n with
  | zero => exact Or.inl (by decide)
  | succ n ih =>
    rcases ih with he | ho
    · exact Or.inr (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr he))
    · exact Or.inl (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ho))

theorem squareEvenIff (n : ℕ) : Even (n^2) ↔ Even n := by
  simp [pow_two, Nat.even_mul]

theorem sqrtTwoNoRationalSquare : ¬∃ q : ℚ, q^2 = 2 := by
  rintro ⟨q, hq⟩
  have h : (q : ℝ)^2 = 2 := by exact_mod_cast hq
  have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have he : ((q : ℝ) - √2) * ((q : ℝ) + √2) = 0 := by nlinarith only [h, h₂]
  rcases mul_eq_zero.mp he with he | he
  · exact irrational_sqrt_two.ne_rat q (by linarith)
  · exact irrational_sqrt_two.ne_rat (-q) (by push_cast; linarith)

theorem realSquareRootTwo : ∃ x : ℝ, 0 < x ∧ x^2 = 2 :=
  ⟨√2, Real.sqrt_pos.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩

theorem problem12_a (q : ℚ) {b : ℝ} (hb : Irrational b) :
    Irrational ((q : ℝ)+b) := hb.ratCast_add q

theorem problem12_a_counterexample :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ ¬Irrational (a+b) := by
  exact ⟨√2, -√2, irrational_sqrt_two, irrational_sqrt_two.neg, by simp⟩

theorem problem12_a_irrational_example :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ Irrational (a+b) := by
  refine ⟨√2, √2, irrational_sqrt_two, irrational_sqrt_two, ?_⟩
  convert irrational_sqrt_two.intCast_mul (m := 2) (by decide) using 1
  push_cast
  ring

theorem problem12_b (q : ℚ) {b : ℝ} (hb : Irrational b) :
    Irrational ((q : ℝ)*b) ↔ q ≠ 0 := by
  rw [irrational_ratCast_mul_iff]
  simp [hb]

theorem problem12_c : ∃ x : ℝ, Irrational (x^2) ∧ ¬Irrational (x^4) := by
  have h := Real.sq_sqrt (Real.sqrt_nonneg (2 : ℝ))
  refine ⟨√(√2), ?_, ?_⟩
  · rw [h]
    exact irrational_sqrt_two
  · rw [show (4 : ℕ) = 2*2 by decide, pow_mul, h, Real.sq_sqrt (by norm_num)]
    norm_num

theorem problem12_d :
    ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ ¬Irrational (a+b) ∧ ¬Irrational (a*b) := by
  refine ⟨√2, -√2, irrational_sqrt_two, irrational_sqrt_two.neg, by simp, ?_⟩
  rw [show √(2 : ℝ)*(-√2) = -(√(2 : ℝ))^2 by ring, Real.sq_sqrt (by norm_num)]
  exact (Int.cast_neg (R := ℝ) (2 : ℤ)) ▸ Int.not_irrational (-2)

theorem problem13_a :
    Irrational (√3) ∧ Irrational (√5) ∧ Irrational (√6) ∧ ¬Irrational (√4) := by
  norm_num

/-- A nonnegative k-th root of a natural number is irrational unless it is a natural root. -/
theorem problem17_c {k n : ℕ} (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x) (hxn : x^k = n)
    (hn : ¬∃ m : ℕ, n = m^k) : Irrational x := by
  apply irrational_nrt_of_notint_nrt k (n : ℤ) (by exact_mod_cast hxn) _ hk
  rintro ⟨z, rfl⟩
  have hz : 0 ≤ z := by exact_mod_cast hx
  apply hn
  refine ⟨z.toNat, ?_⟩
  have he : ((z.toNat : ℕ) : ℝ) = z := by
    exact_mod_cast Int.toNat_of_nonneg hz
  rw [← he] at hxn
  exact_mod_cast hxn.symm

theorem nthRootPow (n k : ℕ) (hk : 0 < k) :
    ((n : ℝ) ^ ((k : ℝ)⁻¹)) ^ k = n := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), inv_mul_cancel₀ (by positivity), Real.rpow_one]

theorem problem17_c_rpow {n k : ℕ} (hk : 0 < k) (hn : ¬∃ m : ℕ, n = m^k) :
    Irrational ((n : ℝ) ^ ((k : ℝ)⁻¹)) :=
  problem17_c hk _ (by positivity) (nthRootPow n k hk) hn

private theorem noNaturalCube {n : ℕ} (hn : n = 2 ∨ n = 3) :
    ¬∃ m : ℕ, n = m^3 := by
  rintro ⟨m, hm⟩
  by_cases hm₂ : m < 2
  · have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at hm <;> omega
  · have hle : (2 : ℕ)^3 ≤ m^3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle
    omega

theorem problem13_b :
    Irrational ((2 : ℝ)^(1/3 : ℝ)) ∧ Irrational ((3 : ℝ)^(1/3 : ℝ)) := by
  constructor
  · convert problem17_c_rpow (n := 2) (k := 3) (by omega) (noNaturalCube (Or.inl rfl)) using 1
    norm_num [one_div]
  · convert problem17_c_rpow (n := 3) (k := 3) (by omega) (noNaturalCube (Or.inr rfl)) using 1
    norm_num [one_div]

private theorem sqrtPairsSq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a + √b)^2 = a+b+2*√(a*b) := by
  rw [Real.sqrt_mul ha b]
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem problem14_a : Irrational (√2+√6) := by
  apply Irrational.of_pow 2
  rw [sqrtPairsSq 2 6 (by norm_num) (by norm_num),
    show (2 : ℝ)*6 = 4*3 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num only [show (2:ℝ)+6 = 8 by norm_num]
  have h := (problem13_a.1).intCast_mul (m := 4) (by decide)
  convert h.natCast_add 8 using 1
  push_cast
  ring

theorem problem14_b : Irrational (√2+√3) := by
  apply Irrational.of_pow 2
  rw [sqrtPairsSq 2 3 (by norm_num) (by norm_num),
    show (2 : ℝ)*3 = 6 by norm_num, show (2:ℝ)+3 = 5 by norm_num]
  simpa using (problem13_a.2.2.1.intCast_mul (m := 2) (by decide)).natCast_add 5

/-- The same coefficients give the power and its conjugate. -/
theorem problem15 (p q : ℚ) (hq : 0 ≤ q) (m : ℕ) :
    ∃ a b : ℚ, ((p : ℝ)+√(q : ℝ))^m = a+b*√(q : ℝ) ∧
      ((p : ℝ)-√(q : ℝ))^m = a-b*√(q : ℝ) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ q by exact_mod_cast hq)
  induction m with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    refine ⟨a*p+b*q, a+b*p, ?_, ?_⟩
    · rw [pow_succ, ha]
      push_cast
      nlinarith only [congrArg (fun t : ℝ => (b : ℝ)*t) hs]
    · rw [pow_succ, hb]
      push_cast
      nlinarith only [congrArg (fun t : ℝ => (b : ℝ)*t) hs]

private noncomputable def approximation (t : ℝ) : ℝ := (t+2)/(t+1)

private theorem approximation_error (t : ℝ) (ht : 0 < t) :
    approximation t ^ 2 - 2 = (2-t^2)/(t+1)^2 := by
  have hn : t+1 ≠ 0 := by positivity
  unfold approximation
  field_simp
  ring

private theorem approximation_nonneg (t : ℝ) (ht : 0 < t) : 0 < approximation t := by
  unfold approximation
  positivity

private theorem approximation_below {t : ℝ} (ht : 0 < t) (h : t^2 < 2) :
    2 < approximation t ^ 2 ∧ approximation t ^ 2 - 2 < 2-t^2 := by
  have hd : 0 < (t+1)^2 := by positivity
  have hg : 1 < (t+1)^2 := by nlinarith [sq_nonneg t]
  have hp := sub_pos.mpr h
  rw [← sub_pos (a := approximation t ^ 2), approximation_error t ht]
  exact ⟨div_pos hp hd, (div_lt_iff₀ hd).2 (by
    nlinarith only [mul_pos hp (sub_pos.mpr hg)])⟩

private theorem approximation_above {t : ℝ} (ht : 0 < t) (h : 2 < t^2) :
    approximation t ^ 2 < 2 ∧ 2-t^2 < approximation t ^ 2 - 2 := by
  have hd : 0 < (t+1)^2 := by positivity
  have hg : 1 < (t+1)^2 := by nlinarith [sq_nonneg t]
  have hp := sub_pos.mpr h
  have hdif := approximation_error t ht
  have hn : (2-t^2)/(t+1)^2 < 0 := div_neg_of_neg_of_pos (by linarith) hd
  exact ⟨by linarith, by
    rw [hdif]
    apply (lt_div_iff₀ hd).2
    nlinarith only [mul_pos hp (sub_pos.mpr hg)]⟩

private theorem approximation_ratio (m n : ℕ) (hn : 0 < n) :
    approximation ((m : ℝ)/n) = ((m : ℝ)+2*n)/(m+n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hm : (m : ℝ)+n ≠ 0 := by positivity
  have hsum : (m : ℝ)/n+1 ≠ 0 := by positivity
  unfold approximation
  field_simp

theorem problem16_a (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : (m : ℝ)^2/n^2 < 2) :
    2 < ((m : ℝ)+2*n)^2/(m+n)^2 ∧
    ((m : ℝ)+2*n)^2/(m+n)^2-2 < 2-(m : ℝ)^2/n^2 := by
  rw [← div_pow] at h
  simpa only [approximation_ratio m n hn, div_pow] using
    approximation_below (show 0 < (m : ℝ)/n by positivity) h

theorem problem16_b (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : 2 < (m : ℝ)^2/n^2) :
    ((m : ℝ)+2*n)^2/(m+n)^2 < 2 ∧
    2-(m : ℝ)^2/n^2 < ((m : ℝ)+2*n)^2/(m+n)^2-2 := by
  rw [← div_pow] at h
  simpa only [approximation_ratio m n hn, div_pow] using
    approximation_above (show 0 < (m : ℝ)/n by positivity) h

theorem problem16_c (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (h : (m : ℝ)/n < √2) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (m : ℝ)/n < (p : ℝ)/q ∧ (p : ℝ)/q < √2 := by
  let t := (m : ℝ)/n
  have ht : 0 < t := by dsimp [t]; positivity
  have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hlo : t^2 < 2 := by
    rw [← h₂]
    exact (sq_lt_sq₀ ht.le (Real.sqrt_nonneg _)).2 h
  have h₁ := approximation_below ht hlo
  have hp := approximation_nonneg t ht
  have h₂' := approximation_above hp h₁.1
  have htt := approximation_nonneg (approximation t) hp
  have hbetween : t < approximation (approximation t) ∧ approximation (approximation t) < √2 := by
    constructor
    · apply (sq_lt_sq₀ ht.le htt.le).1
      linarith [h₁.2, h₂'.2]
    · apply (sq_lt_sq₀ htt.le (Real.sqrt_nonneg _)).1
      linarith [h₂'.1]
  have hcast : approximation (approximation t) = ((3*m+4*n : ℕ) : ℝ)/(2*m+3*n : ℕ) := by
    rw [show approximation t = (((m+2*n : ℕ) : ℝ)/((m+n : ℕ) : ℝ)) by
      rw [show t = (m : ℝ)/n from rfl, approximation_ratio m n hn]
      push_cast
      rfl]
    rw [approximation_ratio (m+2*n) (m+n) (by omega)]
    push_cast
    congr 1 <;> ring
  rw [hcast] at hbetween
  exact ⟨3*m+4*n, 2*m+3*n, by omega, by omega, hbetween⟩

theorem problem17_a (n : ℕ) (hn : 1 < n) : ∃ l : List ℕ, l.prod = n ∧ ∀ p ∈ l, p.Prime := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · exact ⟨[n], by simp, by simpa using hp⟩
    obtain ⟨p, hprime, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    obtain ⟨k, hk⟩ := hpn
    have hp₁ := hprime.one_lt
    have hk₁ : 1 < k := by
      by_contra! h
      interval_cases k <;> simp_all
    have hkn : k < n := by
      rw [hk]
      nlinarith
    obtain ⟨l, hl, hlp⟩ := ih k hkn hk₁
    exact ⟨p::l, by simp [hl, hk], by simpa using ⟨hprime, hlp⟩⟩

theorem problem17_b (n : ℕ) (hn : ¬∃ m : ℕ, n = m^2) : Irrational (√(n : ℝ)) :=
  problem17_c (by decide) _ (Real.sqrt_nonneg _) (Real.sq_sqrt (Nat.cast_nonneg _)) hn

theorem problem17_d (s : Finset ℕ) : ∃ p : ℕ, p.Prime ∧ p ∉ s := by
  let M := (∏ a ∈ s.filter Nat.Prime, a) + 1
  have hM : 1 < M := by
    have hprod : 0 < ∏ a ∈ s.filter Nat.Prime, a := by
      exact prod_pos (fun a ha => (mem_filter.mp ha).2.pos)
    dsimp [M]
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show M ≠ 1 by omega)
  refine ⟨q, hq, fun hqs => ?_⟩
  have hqdiv : q ∣ ∏ a ∈ s.filter Nat.Prime, a := dvd_prod_of_mem id (mem_filter.mpr ⟨hqs, hq⟩)
  have hdiv : q ∣ (∏ a ∈ s.filter Nat.Prime, a) + 1 := hqd
  exact hq.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (n := 1) hqdiv).2 hdiv))

/-- The quintic example on p. 26 factors over the integers. -/
theorem quinticFactorization (x : ℝ) :
    x^5+x+1 = (x^2+x+1)*(x^3-x^2+1) := by ring

theorem quintic_eq_zero_iff (x : ℝ) : x^5+x+1 = 0 ↔ x^3-x^2+1 = 0 := by
  have hn : x^2+x+1 ≠ 0 := by
    have h : 0 < x^2+x+1 := by nlinarith [sq_nonneg (x+1/2)]
    exact h.ne'
  rw [quinticFactorization, mul_eq_zero, or_iff_right_of_imp (fun h => (hn h).elim)]

/-- Contrary to the text's remark, a real root has a radical expression. -/
theorem quinticRadicalRoot :
    let x : ℝ := 1/3 - ((25+√621)/54)^(1/3 : ℝ) - ((25-√621)/54)^(1/3 : ℝ)
    x^5+x+1 = 0 := by
  dsimp only
  let a : ℝ := (25+√621)/54
  let b : ℝ := (25-√621)/54
  let u : ℝ := a^(1/3 : ℝ)
  let v : ℝ := b^(1/3 : ℝ)
  change (1/3-u-v)^5+(1/3-u-v)+1 = 0
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 621 by norm_num)
  have hbnd : √(621 : ℝ) < 25 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hcube {z : ℝ} (hz : 0 ≤ z) : (z^(1/3 : ℝ))^3 = z := by
    rw [← Real.rpow_mul_natCast hz, show (1/3 : ℝ)*(↑(3 : ℕ)) = 1 by norm_num, Real.rpow_one]
  have hu : u^3 = a := hcube ha
  have hv : v^3 = b := hcube hb
  have hab : a*b = (1/9 : ℝ)^3 := by
    dsimp [a, b]
    nlinarith only [hs]
  have huv : u*v = 1/9 := by
    apply (show Odd (3 : ℕ) by decide).strictMono_pow.injective
    change (u*v)^3 = (1/9 : ℝ)^3
    rwa [mul_pow, hu, hv]
  have hadd : u^3+v^3 = 25/27 := by rw [hu, hv]; dsimp [a, b]; ring
  apply (quintic_eq_zero_iff _).2
  nlinarith only [hadd, huv, congrArg (fun x : ℝ => x*u) huv, congrArg (fun x : ℝ => x*v) huv]

end IrrationalNumbers

section Applications

open Polynomial in
/-- A rational root of a monic polynomial with integer coefficients is an integer. -/
theorem problem18_a {n : ℕ} (_hn : 0 < n) (a : ℕ → ℤ) (x : ℝ)
    (hx : x^n + ∑ k ∈ range n, (a k : ℝ)*x^k = 0) :
    Irrational x ∨ ∃ m : ℤ, x = m := by
  by_cases hi : Irrational x
  · exact Or.inl hi
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational hi
  let p : ℤ[X] := X^n + ∑ k ∈ range n, C (a k)*X^k
  have hm : p.Monic := by
    apply monic_X_pow_add
    rw [← Fin.sum_univ_eq_sum_range]
    exact degree_sum_fin_lt (fun k => a k)
  have hroot : aeval q p = 0 := by
    have hq : q^n + ∑ k ∈ range n, (a k : ℚ)*q^k = 0 := by exact_mod_cast hx
    simpa [p, map_sum] using hq
  obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic hm hroot
  exact Or.inr ⟨z, by exact_mod_cast (show q = (z : ℚ) from hz)⟩

theorem problem18_b : Irrational (√6 - √2 - √3) := by
  let x : ℝ := √6 - √2 - √3
  change Irrational x
  have h₆ := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hsum := sqrtPairsSq 2 3 (by norm_num) (by norm_num)
  norm_num only [show (2 : ℝ)*3 = 6 by norm_num, show (2 : ℝ)+3 = 5 by norm_num] at hsum
  have he : x^2 + 1 = (2*x+2)*√6 := by
    dsimp [x]
    nlinarith only [h₆, hsum]
  have hp : x^4 - 22*x^2 - 48*x - 23 = 0 := by
    have hs := congrArg (fun r : ℝ => r^2) he
    have ht := congrArg (fun r : ℝ => (2*x+2)^2*r) h₆
    nlinarith only [hs, ht]
  let a : ℕ → ℤ := fun k => if k = 0 then -23 else if k = 1 then -48 else if k = 2 then -22 else 0
  have hm : x^4 + ∑ k ∈ range 4, (a k : ℝ)*x^k = 0 := by
    simp [a, sum_range_succ]
    linarith only [hp]
  rcases problem18_a (by decide : 0 < (4 : ℕ)) a x hm with hi | ⟨z, hz⟩
  · exact hi
  · have h₁ : (1 : ℝ) < √6 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hlow : √(6 : ℝ) < √2+√3 := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
      linarith only [h₆, hsum, h₁]
    have hhigh : √(2 : ℝ)+√3 < 1+√6 := by
      apply (sq_lt_sq₀ (by positivity) (by positivity)).1
      nlinarith only [h₆, hsum]
    have hl : (-1 : ℝ) < z := by rw [← hz]; dsimp [x]; linarith
    have hr : (z : ℝ) < 0 := by rw [← hz]; dsimp [x]; linarith
    have hl' : (-1 : ℤ) < z := by exact_mod_cast hl
    have hr' : z < 0 := by exact_mod_cast hr
    omega

theorem problem18_c : Irrational (√2 + (2 : ℝ)^(1/3 : ℝ)) := by
  rintro ⟨q, hq⟩
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hc : ((2 : ℝ)^(1/3 : ℝ))^3 = 2 := by
    simpa [one_div] using nthRootPow 2 3 (by decide)
  have hc' : ((q : ℝ) - √2)^3 = 2 := by
    rw [show (q : ℝ) - √2 = (2 : ℝ)^(1/3 : ℝ) by linarith only [hq]]
    exact hc
  have hf : (3*(q : ℝ)^2+2)*√2 = (q : ℝ)^3+6*q-2 := by
    nlinarith only [hc', hs, congrArg (fun r : ℝ => √2*r) hs,
      congrArg (fun r : ℝ => (q : ℝ)*r) hs]
  apply irrational_sqrt_two.ne_rat ((q^3+6*q-2)/(3*q^2+2))
  push_cast
  have hd : 0 < 3*(q : ℝ)^2+2 := by positivity
  exact (eq_div_iff hd.ne').2 (by linarith only [hf, mul_comm (√(2 : ℝ)) (3*(q : ℝ)^2+2)])

theorem problem19 (h : ℝ) (hh : -1 < h) (n : ℕ) :
    1 + (n : ℝ)*h ≤ (1+h)^n := by
  have hbase : 0 ≤ 1 + h := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul := mul_le_mul_of_nonneg_right ih hbase
    have hprod := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg h)
    nlinarith only [hmul, hprod]

theorem problem19_binomial_positive (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    1 + (n : ℝ)*h ≤ (1+h)^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [problem03_d, sum_range_succ', sum_range_succ']
    simp only [one_pow, one_mul, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      zero_add, pow_one, Nat.choose_one_right]
    have hnonneg : 0 ≤ ∑ j ∈ range n, h^((j+1)+1) * ((n+1).choose ((j+1)+1) : ℝ) :=
      sum_nonneg (fun j _ => by positivity)
    linarith only [hnonneg, mul_comm h ((n+1 : ℕ) : ℝ)]

/-- Lean's Fibonacci sequence starts at zero, with the same values from index one. -/
theorem problem20 (n : ℕ) :
    (Nat.fib n : ℝ) = (((1 + √5)/2)^n - ((1 - √5)/2)^n) / √5 :=
  Real.coe_fib_eq n

theorem problem20_recursion (n : ℕ) :
    Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) :=
  ⟨by decide, by decide, Nat.fib_add_two⟩

end Applications

section Schwarz

variable {ι : Type*} (s : Finset ι) (x y : ι → ℝ)

private theorem schwarzFromSquares (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c^2 ≤ a*b) : c ≤ √a*√b := by
  by_contra! h
  have hs := (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
    (le_trans (by positivity) h.le)).2 h
  rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at hs
  linarith

private theorem coordinatesZero (hy : (∑ i ∈ s, y i ^ 2) = 0) :
    ∀ i ∈ s, y i = 0 := by
  intro i hi
  have hle : y i ^ 2 ≤ ∑ j ∈ s, y j ^ 2 :=
    single_le_sum (fun j _ => sq_nonneg (y j)) hi
  by_contra hne
  linarith [sq_pos_of_ne_zero hne]

private theorem squareExpansion (t u : ℝ) :
    (∑ i ∈ s, (t*x i-u*y i)^2) =
      t^2*(∑ i ∈ s, x i^2)-2*t*u*(∑ i ∈ s, x i*y i)+u^2*(∑ i ∈ s, y i^2) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Problem 21, by evaluating the quadratic at its minimum. -/
theorem problem21_quadratic :
    (∑ i ∈ s, x i * y i) ≤ √(∑ i ∈ s, x i^2) * √(∑ i ∈ s, y i^2) := by
  let a := ∑ i ∈ s, x i^2
  let b := ∑ i ∈ s, y i^2
  let c := ∑ i ∈ s, x i*y i
  have ha : 0 ≤ a := sum_nonneg (fun i _ => sq_nonneg (x i))
  have hb : 0 ≤ b := sum_nonneg (fun i _ => sq_nonneg (y i))
  apply schwarzFromSquares a b c ha hb
  by_cases hz : b = 0
  · have hc : c = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [coordinatesZero s y hz i hi, mul_zero]
    simp [hz, hc]
  · let k := c / b
    have hk : k*b = c := div_mul_cancel₀ _ hz
    have h : 0 ≤ a - 2*k*c + k^2*b := by
      have hh := sum_nonneg (s := s) (fun i _ => sq_nonneg (1*x i-k*y i))
      rw [squareExpansion s x y 1 k] at hh
      simpa [a, b, c] using hh
    have hm : 0 ≤ (a - 2*k*c + k^2*b)*b := mul_nonneg h hb
    have he : (a - 2*k*c + k^2*b)*b = a*b - 2*(k*b)*c + (k*b)^2 := by ring
    rw [he, hk] at hm
    linarith

/-- Problem 21, by summing differences of normalized coordinates. -/
theorem problem21_normalized :
    (∑ i ∈ s, x i * y i) ≤ √(∑ i ∈ s, x i^2) * √(∑ i ∈ s, y i^2) := by
  let A := √(∑ i ∈ s, x i^2)
  let B := √(∑ i ∈ s, y i^2)
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have ha2 : A^2 = ∑ i ∈ s, x i^2 := Real.sq_sqrt (by positivity)
  have hb2 : B^2 = ∑ i ∈ s, y i^2 := Real.sq_sqrt (by positivity)
  change _ ≤ A*B
  by_cases hA : A = 0
  · have hzero : (∑ i ∈ s, x i * y i) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [coordinatesZero s x (by simpa [hA] using ha2.symm) i hi, zero_mul]
    simp [hzero, hA]
  by_cases hB : B = 0
  · have hzero : (∑ i ∈ s, x i * y i) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [coordinatesZero s y (by simpa [hB] using hb2.symm) i hi, mul_zero]
    simp [hzero, hB]
  have hpos : 0 < A*B := mul_pos (lt_of_le_of_ne ha (Ne.symm hA)) (lt_of_le_of_ne hb (Ne.symm hB))
  have h := sum_nonneg (s := s) (fun i _ => sq_nonneg (A⁻¹*x i-B⁻¹*y i))
  rw [squareExpansion s x y, ← ha2, ← hb2, ← mul_pow, ← mul_pow,
    inv_mul_cancel₀ hA, inv_mul_cancel₀ hB, one_pow] at h
  have hnonneg := mul_nonneg h hpos.le
  have hfactor : (2*A⁻¹*B⁻¹*(∑ i ∈ s, x i*y i))*(A*B) = 2*(∑ i ∈ s, x i*y i) := by
    field_simp
  linarith only [hnonneg, hfactor]

/-- Problem 21, by the sum of squared pairwise determinants. -/
theorem problem21_determinants :
    (∑ i ∈ s, x i * y i) ≤ √(∑ i ∈ s, x i^2) * √(∑ i ∈ s, y i^2) := by
  apply schwarzFromSquares _ _ _ (by positivity) (by positivity)
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i*y j-x j*y i)^2 :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg _))
  have he : (∑ i ∈ s, ∑ j ∈ s, (x i*y j-x j*y i)^2) =
      ((∑ i ∈ s, x i^2) * (∑ i ∈ s, y i^2)) -
        2*(∑ i ∈ s, x i*y i)^2 + ((∑ i ∈ s, y i^2)*(∑ i ∈ s, x i^2)) := by
    simp only [pow_two (∑ i ∈ s, x i*y i), mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [he, mul_comm (∑ i ∈ s, y i^2) (∑ i ∈ s, x i^2)] at h
  linarith

end Schwarz

section Means

/-- Replacing two entries on opposite sides of the mean preserves their sum
and can only increase their product. -/
theorem problem22_a_step {x y a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (hay : a ≤ y) :
    0 ≤ x+y-a ∧ a*(x+y-a) ≥ x*y := by
  refine ⟨by linarith, ?_⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hay)]

/-- Remove one balanced entry at each step of complete induction. -/
theorem problem22_a_product {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hs : ∑ i ∈ s, f i = (s.card : ℝ)*a) :
    (∏ i ∈ s, f i) ≤ a^s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hbelow : ∃ i ∈ s, f i < a
    · obtain ⟨i, hi, hia⟩ := hbelow
      have habove : ∃ j ∈ s, a < f j := by
        by_contra! h
        have hlt := sum_lt_sum h ⟨i, hi, hia⟩
        simp only [sum_const, nsmul_eq_mul] at hlt
        linarith
      obtain ⟨j, hj, haj⟩ := habove
      have hji : j ≠ i := fun he => by rw [he] at haj; linarith
      let t := s.erase i
      have hjt : j ∈ t := mem_erase.mpr ⟨hji, hj⟩
      let g := Function.update f j (f i+f j-a)
      obtain ⟨hgval, hstep⟩ := problem22_a_step (hf i hi) hia.le haj.le
      have ht : ∀ k ∈ t, 0 ≤ g k := by
        intro k hk
        by_cases he : k = j
        · subst k
          simpa [g] using hgval
        · simpa [g, Function.update_of_ne he] using hf k (mem_of_mem_erase hk)
      have hcard := card_erase_add_one hi
      have hcast : (s.card : ℝ) = (t.card : ℝ)+1 := by
        exact_mod_cast hcard.symm
      have hsum₁ : f i + ∑ k ∈ t, f k = ∑ k ∈ s, f k := add_sum_erase _ _ hi
      have hsum₂ : f j + ∑ k ∈ t.erase j, f k = ∑ k ∈ t, f k := add_sum_erase _ _ hjt
      have hg : (∑ k ∈ t, g k) = (t.card : ℝ)*a := by
        dsimp [g]
        rw [sum_update_of_mem hjt, sdiff_singleton_eq_erase]
        rw [hs, hcast] at hsum₁
        linarith only [hsum₁, hsum₂]
      have hbound := ih t (erase_ssubset hi) g ht hg
      have hprod₁ : f i * (∏ k ∈ t, f k) = ∏ k ∈ s, f k := mul_prod_erase _ _ hi
      have hprod₂ : f j * (∏ k ∈ t.erase j, f k) = ∏ k ∈ t, f k := mul_prod_erase _ _ hjt
      have hprod₃ : (∏ k ∈ t, g k) = (f i+f j-a)*(∏ k ∈ t.erase j, f k) := by
        dsimp [g]
        rw [prod_update_of_mem hjt, sdiff_singleton_eq_erase]
      have hrest : 0 ≤ ∏ k ∈ t.erase j, f k :=
        prod_nonneg (fun k hk => hf k (mem_of_mem_erase (mem_of_mem_erase hk)))
      calc
        (∏ k ∈ s, f k) = (f i*f j)*(∏ k ∈ t.erase j, f k) := by
          rw [mul_assoc, hprod₂, hprod₁]
        _ ≤ a*(∏ k ∈ t, g k) := by
          rw [hprod₃, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hstep hrest
        _ ≤ a*a^t.card := mul_le_mul_of_nonneg_left hbound ha
        _ = a^s.card := by rw [← hcard, pow_succ, mul_comm]
    · have hge : ∀ i ∈ s, a ≤ f i := by
        intro i hi
        exact le_of_not_gt (fun h => hbelow ⟨i, hi, h⟩)
      have he : ∀ i ∈ s, f i = a := by
        intro i hi
        by_contra hne
        have hlt := sum_lt_sum hge ⟨i, hi, lt_of_le_of_ne (hge i hi) (Ne.symm hne)⟩
        simp only [sum_const, nsmul_eq_mul] at hlt
        linarith
      rw [prod_eq_pow_card he]

noncomputable def arithmeticMean {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, f i) / s.card

noncomputable def geometricMean {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∏ i ∈ s, f i) ^ ((s.card : ℝ)⁻¹)

theorem problem22_a {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hs : s.Nonempty)
    (hf : ∀ i ∈ s, 0 ≤ f i) : geometricMean s f ≤ arithmeticMean s f := by
  let a := arithmeticMean s f
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have ha : 0 ≤ a := div_nonneg (sum_nonneg hf) hcard.le
  have hsum : ∑ i ∈ s, f i = (s.card : ℝ)*a := by
    dsimp [a, arithmeticMean]
    field_simp
  have hprod := problem22_a_product s f a ha hf hsum
  have h := Real.rpow_le_rpow (prod_nonneg hf) hprod (inv_nonneg.mpr hcard.le)
  change _ ≤ a at *
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_inv_cancel₀ hcard.ne',
    Real.rpow_one] at h
  exact h

theorem problem22_equality {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hs : s.Nonempty)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    geometricMean s f = arithmeticMean s f ↔ ∀ i ∈ s, f i = arithmeticMean s f := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hsum : (∑ _ ∈ s, (s.card : ℝ)⁻¹) = 1 := by simp [nsmul_eq_mul, hc.ne']
  have he := Real.geom_mean_eq_arith_mean_weighted_iff s
    (fun _ => (s.card : ℝ)⁻¹) f (fun _ _ => inv_nonneg.mpr hc.le) hsum hf
  simp only [Real.finset_prod_rpow s f hf, ← mul_sum] at he
  simpa [geometricMean, arithmeticMean, div_eq_mul_inv, mul_comm, hc.ne'] using he

noncomputable def listMean (xs : List ℝ) : ℝ := xs.sum/xs.length

private theorem listMean_nonneg {xs : List ℝ} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listMean xs :=
  div_nonneg (List.sum_nonneg h) (by positivity)

private theorem listProd_nonneg {xs : List ℝ} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact mul_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- Problem 22(b). Split the list into two equal halves and apply two-variable AM–GM. -/
theorem problem22_b (k : ℕ) (xs : List ℝ) (hlen : xs.length = 2^k)
    (hxs : ∀ x ∈ xs, 0 ≤ x) : xs.prod ≤ (listMean xs)^xs.length := by
  induction k generalizing xs with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
    simp [listMean]
  | succ k ih =>
    let m : ℕ := 2^k
    have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
    let ys := xs.take m
    let zs := xs.drop m
    have hsplit : ys ++ zs = xs := List.take_append_drop m xs
    have hlen' : xs.length = m+m := by simpa [pow_succ, m, Nat.mul_two] using hlen
    have hyl : ys.length = m := by rw [List.length_take, hlen']; omega
    have hzl : zs.length = m := by rw [List.length_drop, hlen']; omega
    have hy : ∀ x ∈ ys, 0 ≤ x := fun x hx => hxs x (hsplit ▸ List.mem_append_left zs hx)
    have hz : ∀ x ∈ zs, 0 ≤ x := fun x hx => hxs x (hsplit ▸ List.mem_append_right ys hx)
    have hmean : listMean xs = (listMean ys+listMean zs)/2 := by
      have hsum : xs.sum = ys.sum+zs.sum := by rw [← List.sum_append, hsplit]
      unfold listMean
      rw [hsum, hlen', hyl, hzl, Nat.cast_add]
      field_simp
      ring
    have hpair : listMean ys*listMean zs ≤ (listMean xs)^2 := by
      rw [hmean]
      nlinarith only [sq_nonneg (listMean ys-listMean zs)]
    have hp := pow_le_pow_left₀ (mul_nonneg (listMean_nonneg hy) (listMean_nonneg hz)) hpair m
    rw [mul_pow, ← pow_mul] at hp
    have hprod : xs.prod = ys.prod*zs.prod := by rw [← List.prod_append, hsplit]
    rw [hprod, hlen']
    calc
      _ ≤ (listMean ys)^m * (listMean zs)^m := by
        have hyb := ih ys hyl hy
        have hzb := ih zs hzl hz
        rw [hyl] at hyb
        rw [hzl] at hzb
        exact mul_le_mul hyb hzb (listProd_nonneg hz) (pow_nonneg (listMean_nonneg hy) _)
      _ ≤ _ := by simpa [Nat.two_mul] using hp

/-- Problem 22(c). Pad to a power of two with copies of the original arithmetic mean.
The right side of the inequality is the arithmetic mean, correcting the printed lowercase a. -/
theorem problem22_c (xs : List ℝ) (hne : 0 < xs.length) (hxs : ∀ x ∈ xs, 0 ≤ x)
    (k : ℕ) (hk : xs.length ≤ 2^k) : xs.prod ≤ (listMean xs)^xs.length := by
  let a := listMean xs
  have ha := listMean_nonneg hxs
  have hlen : 0 < (xs.length : ℝ) := by exact_mod_cast hne
  have hsum : xs.sum = a*(xs.length : ℝ) := by
    dsimp [a, listMean]
    exact (div_mul_cancel₀ _ hlen.ne').symm
  rcases ha.eq_or_lt with he | hpos
  · cases xs with
    | nil => simp at hne
    | cons x xs =>
      have hx : 0 ≤ x := hxs x (by simp)
      have ht : 0 ≤ xs.sum := List.sum_nonneg (fun y hy => hxs y (by simp [hy]))
      have hx0 : x = 0 := by
        change (x :: xs).sum = listMean (x :: xs) * ↑(x :: xs).length at hsum
        rw [← he, zero_mul, List.sum_cons] at hsum
        linarith
      rw [← he, List.prod_cons, hx0, zero_mul]
      positivity
  · let t := 2^k-xs.length
    let ys := xs ++ List.replicate t a
    have hyl : ys.length = 2^k := by simp [ys, t, Nat.add_sub_of_le hk]
    have hy : ∀ x ∈ ys, 0 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hxs x hx
      · have hxa := (List.mem_replicate.mp hx).2
        exact hxa.symm ▸ ha
    have hmean : listMean ys = a := by
      have hlen' : (ys.length : ℝ) = (xs.length : ℝ)+(t : ℝ) := by simp [ys]
      have hys : ys.sum = xs.sum+(t : ℝ)*a := by simp [ys, nsmul_eq_mul]
      unfold listMean
      apply (div_eq_iff (by rw [hlen']; positivity)).2
      rw [hlen', hys, hsum]
      ring
    have hb := problem22_b k ys hyl hy
    have hprod : ys.prod = xs.prod*a^t := by simp [ys]
    have hyl' : ys.length = xs.length+t := by simp [ys]
    rw [hprod, hmean, hyl', pow_add] at hb
    exact le_of_mul_le_mul_right hb (pow_pos hpos t)

/-- The list form of the geometric mean, for a nonempty list of nonnegative entries. -/
noncomputable def listGeometricMean (xs : List ℝ) : ℝ :=
  xs.prod ^ ((xs.length : ℝ)⁻¹)

private theorem listGeometricMean_le {xs : List ℝ} (hn : 0 < xs.length)
    (hx : ∀ x ∈ xs, 0 ≤ x) (hp : xs.prod ≤ (listMean xs)^xs.length) :
    listGeometricMean xs ≤ listMean xs := by
  have hlen : 0 < (xs.length : ℝ) := by exact_mod_cast hn
  have h := Real.rpow_le_rpow (listProd_nonneg hx) hp (inv_nonneg.mpr hlen.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (listMean_nonneg hx), mul_inv_cancel₀ hlen.ne',
    Real.rpow_one] at h
  exact h

theorem problem22_b_mean (k : ℕ) (xs : List ℝ) (hlen : xs.length = 2^k)
    (hx : ∀ x ∈ xs, 0 ≤ x) : listGeometricMean xs ≤ listMean xs :=
  listGeometricMean_le (by rw [hlen]; positivity) hx (problem22_b k xs hlen hx)

theorem problem22_c_mean (xs : List ℝ) (hn : 0 < xs.length)
    (hx : ∀ x ∈ xs, 0 ≤ x) : listGeometricMean xs ≤ listMean xs :=
  listGeometricMean_le hn hx
    (problem22_c xs hn hx xs.length (show xs.length < 2^xs.length from Nat.lt_two_pow_self).le)

end Means

section Recursion

/-- Problem 23. Recursive powers, extended at zero by the empty product. -/
def recursivePower {M : Type*} [Monoid M] (a : M) : ℕ → M
  | 0 => 1
  | n+1 => recursivePower a n * a

theorem recursivePower_eq {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    recursivePower a n = a^n := by
  induction n with
  | zero => simp [recursivePower]
  | succ n ih => rw [recursivePower, pow_succ, ih]

theorem problem23_a {M : Type*} [Monoid M] (a : M) (n m : ℕ) :
    recursivePower a (n+m) = recursivePower a n * recursivePower a m := by
  induction m with
  | zero => simp [recursivePower]
  | succ m ih =>
    change recursivePower a (n+m)*a = recursivePower a n*(recursivePower a m*a)
    rw [ih, mul_assoc]

theorem problem23_b {M : Type*} [Monoid M] (a : M) (n m : ℕ) :
    recursivePower (recursivePower a n) m = recursivePower a (n*m) := by
  induction m with
  | zero => simp [recursivePower]
  | succ m ih => rw [recursivePower, ih, Nat.mul_succ, problem23_a]

/-- Problem 24. Multiplication defined by recursion using addition. -/
def recursiveMul : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a+1, b => recursiveMul a b+b

theorem problem24_distrib (a b c : ℕ) :
    recursiveMul a (b+c) = recursiveMul a b+recursiveMul a c := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [recursiveMul, ih]; omega

theorem problem24_one (a : ℕ) : recursiveMul a 1 = a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [recursiveMul, ih]

theorem problem24_comm (a b : ℕ) : recursiveMul a b = recursiveMul b a := by
  have hzero : ∀ n, recursiveMul n 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [recursiveMul, ih]
  induction a with
  | zero => exact (hzero b).symm
  | succ a ih => rw [recursiveMul, ih, problem24_distrib b a 1, problem24_one]

def InductiveSet (S : Set ℝ) : Prop := (1 : ℝ) ∈ S ∧ ∀ x ∈ S, x+1 ∈ S

theorem problem25_a_i : InductiveSet Set.univ :=
  ⟨Set.mem_univ _, fun _ _ => Set.mem_univ _⟩

theorem problem25_a_ii : InductiveSet {x | 0 < x} := by
  constructor
  · norm_num
  · intro x hx
    change 0 < x + 1
    exact add_pos (show 0 < x from hx) (by norm_num)

theorem problem25_a_iii : InductiveSet {x | 0 < x ∧ x ≠ 1/2} := by
  constructor
  · norm_num
  · rintro x ⟨hx, _⟩
    exact ⟨by linarith, by linarith⟩

theorem problem25_a_iv : ¬InductiveSet {x | 0 < x ∧ x ≠ 5} := by
  intro h
  have h₄ : (4 : ℝ) ∈ {x : ℝ | 0 < x ∧ x ≠ 5} := by norm_num
  have h₅ := h.2 4 h₄
  norm_num at h₅

theorem problem25_a_v {S T : Set ℝ} (hs : InductiveSet S) (ht : InductiveSet T) :
    InductiveSet (S ∩ T) :=
  ⟨⟨hs.1, ht.1⟩, fun x hx => ⟨hs.2 x hx.1, ht.2 x hx.2⟩⟩

def IsPositiveNatural (x : ℝ) : Prop := ∀ S : Set ℝ, InductiveSet S → x ∈ S

theorem problem25_b_i : IsPositiveNatural 1 := fun _ h => h.1

theorem problem25_b_ii {x : ℝ} (hx : IsPositiveNatural x) : IsPositiveNatural (x+1) :=
  fun S h => h.2 _ (hx S h)

theorem positiveNaturals_iff_cast (x : ℝ) :
    IsPositiveNatural x ↔ ∃ n : ℕ, 0 < n ∧ x = n := by
  constructor
  · intro hx
    apply hx {y | ∃ n : ℕ, 0 < n ∧ y = n}
    exact ⟨⟨1, by decide, by norm_num⟩,
      fun y ⟨n, hn, he⟩ => ⟨n+1, by omega, by simp [he]⟩⟩
  · rintro ⟨n, hn, rfl⟩
    apply positiveInduction (P := fun n => IsPositiveNatural (n : ℝ))
    · simpa using problem25_b_i
    · intro k _ hk
      simpa using problem25_b_ii hk
    · exact hn

end Recursion

namespace Hanoi

/-- The three pegs of the puzzle. -/
inductive Peg
  | first
  | second
  | third
  deriving DecidableEq

def spare : Peg → Peg → Peg
  | .first, .second | .second, .first => .third
  | .first, .third | .third, .first => .second
  | .second, .third | .third, .second => .first
  | p, _ => p

theorem spare_ne {p q : Peg} (h : p ≠ q) : spare p q ≠ p ∧ spare p q ≠ q := by
  cases p <;> cases q <;> simp_all [spare]

/-- A board records the largest disk's peg, followed by the board for the smaller disks.
The stack on each peg is determined by disk size. -/
def Board : ℕ → Type
  | 0 => Unit
  | n+1 => Peg × Board n

def tower : (n : ℕ) → Peg → Board n
  | 0, _ => ()
  | n+1, p => (p, tower n p)

def Move : (n : ℕ) → Board n → Board n → Prop
  | 0, _, _ => False
  | n+1, a, b =>
    (a.1 = b.1 ∧ Move n a.2 b.2) ∨
      (a.1 ≠ b.1 ∧ ∃ r : Peg, r ≠ a.1 ∧ r ≠ b.1 ∧ a.2 = tower n r ∧ b.2 = tower n r)

theorem Move.symm {n : ℕ} {a b : Board n} (h : Move n a b) : Move n b a := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rcases h with ⟨he, hm⟩ | ⟨hne, r, ha, hb, ha', hb'⟩
    · exact Or.inl ⟨he.symm, ih hm⟩
    · exact Or.inr ⟨Ne.symm hne, r, hb, ha, hb', ha'⟩

inductive Walk (n : ℕ) : ℕ → Board n → Board n → Prop
  | nil (a : Board n) : Walk n 0 a a
  | cons {l a b c} : Move n a b → Walk n l b c → Walk n (l+1) a c

theorem Walk.trans {n l k : ℕ} {a b c : Board n}
    (h : Walk n l a b) (hk : Walk n k b c) : Walk n (l+k) a c := by
  induction h with
  | nil => simpa using hk
  | @cons l a d b hm hw ih =>
    simpa only [Nat.succ_add, Nat.succ_eq_add_one] using Walk.cons hm (ih hk)

theorem Walk.reverse {n l : ℕ} {a b : Board n} (h : Walk n l a b) : Walk n l b a := by
  induction h with
  | nil => exact Walk.nil _
  | cons hm _ ih => exact ih.trans (Walk.cons hm.symm (Walk.nil _))

theorem Walk.lift {n l : ℕ} {a b : Board n} (h : Walk n l a b) (p : Peg) :
    Walk (n+1) l (p,a) (p,b) := by
  induction h with
  | nil => exact Walk.nil _
  | @cons l a d b hm _ ih =>
    have hs : Move (n+1) (p,a) (p,d) := Or.inl ⟨rfl, hm⟩
    exact Walk.cons hs ih

/-- Disregarding the largest disk produces a walk of at most the original length. -/
theorem Walk.project {n l : ℕ} {a b : Board (n+1)} (h : Walk (n+1) l a b) :
    ∃ k ≤ l, Walk n k a.2 b.2 := by
  induction h with
  | nil => exact ⟨0, le_rfl, Walk.nil _⟩
  | cons hm _ ih =>
    obtain ⟨k, hk, hw⟩ := ih
    rcases hm with ⟨_, he⟩ | ⟨_, r, _, _, ha, hb⟩
    · exact ⟨k+1, by omega, Walk.cons he hw⟩
    · exact ⟨k, by omega, (ha.trans hb.symm).symm ▸ hw⟩

/-- Split a walk immediately before and after the first move of its largest disk. -/
theorem Walk.firstBig {n l : ℕ} {a b : Board (n+1)}
    (h : Walk (n+1) l a b) (hne : a.1 ≠ b.1) :
    ∃ (i j : ℕ) (q r : Peg), l = i+1+j ∧ q ≠ a.1 ∧ r ≠ a.1 ∧ r ≠ q ∧
      Walk n i a.2 (tower n r) ∧ Walk (n+1) j (q, tower n r) b := by
  induction h with
  | nil => exact (hne rfl).elim
  | @cons l a d b hm ht ih =>
    rcases hm with ⟨he, hs⟩ | ⟨hmove, r, hr₁, hr₂, ha, hd⟩
    · obtain ⟨i, j, q, r, hl, hq, hr, hrq, hi, hj⟩ := ih (he ▸ hne)
      exact ⟨i+1, j, q, r, by omega, fun h => hq (h.trans he),
        fun h => hr (h.trans he), hrq, Walk.cons hs hi, hj⟩
    · have he : d = (d.1, tower n r) := Prod.ext rfl hd
      exact ⟨0, l, d.1, r, by omega, Ne.symm hmove, hr₁, hr₂, ha.symm ▸ Walk.nil _,
        he ▸ ht⟩

theorem optimalLength_succ (n : ℕ) :
    2^(n+1)-1 = (2^n-1)+1+(2^n-1) := by
  have hp : 0 < (2:ℕ)^n := by positivity
  rw [pow_succ]
  omega

theorem towerWalk (n : ℕ) {p q : Peg} (h : p ≠ q) :
    Walk n (2^n-1) (tower n p) (tower n q) := by
  induction n generalizing p q with
  | zero => exact Walk.nil _
  | succ n ih =>
    let r := spare p q
    obtain ⟨hrp, hrq⟩ := spare_ne h
    have h₁ := (ih (Ne.symm hrp)).lift p
    have h₂ := (ih hrq).lift q
    have hm : Move (n+1) (p,tower n r) (q,tower n r) :=
      Or.inr ⟨h, r, hrp, hrq, rfl, rfl⟩
    rw [optimalLength_succ, Nat.add_assoc]
    exact h₁.trans (by simpa [Nat.add_comm] using Walk.cons hm h₂)

theorem towerLowerBound (n : ℕ) {p q : Peg} (h : p ≠ q) {l : ℕ}
    (hw : Walk n l (tower n p) (tower n q)) : 2^n-1 ≤ l := by
  induction n generalizing p q l with
  | zero => simp
  | succ n ih =>
    obtain ⟨i, j, s, r, hl, hsp, hrp, hrs, hi, hj⟩ := hw.firstBig h
    have hleft := ih (Ne.symm hrp) hi
    have hright : 2^n-1 ≤ j := by
      by_cases hrq : r = q
      · have hqs : q ≠ s := fun he => hrs (hrq.trans he)
        obtain ⟨k, t, u, v, hj', _, hvq, _, hk, _⟩ := hj.reverse.firstBig hqs
        have hlow := ih (Ne.symm hvq) hk
        omega
      · obtain ⟨k, hk, hp⟩ := hj.project
        exact (ih hrq hp).trans hk
    rw [optimalLength_succ]
    omega

/-- Problem 26. An optimal walk exists and every legal walk is at least as long. -/
theorem problem26 (n : ℕ) :
    Walk n (2^n-1) (tower n .first) (tower n .third) ∧
      ∀ l, Walk n l (tower n .first) (tower n .third) → 2^n-1 ≤ l :=
  ⟨towerWalk n (by decide), fun _ h => towerLowerBound n (by decide) h⟩

end Hanoi

namespace Professors

variable {α : Type*} [DecidableEq α]

/-- A world lists the professors with errors. Observations agree on every other professor. -/
def SameObservation (i : α) (actual possible : Finset α) : Prop :=
  possible.erase i = actual.erase i

def KnowsOwnError (worlds : Set (Finset α)) (i : α) (actual : Finset α) : Prop :=
  ∀ possible ∈ worlds, SameObservation i actual possible → i ∈ possible

/-- Publicly restrict to the worlds with at least the stated number of errors. -/
def AtLeast (k : ℕ) : Set (Finset α) := {s | k ≤ s.card}

def AfterSilence (worlds : Set (Finset α)) : Set (Finset α) :=
  {s | s ∈ worlds ∧ ∀ i, ¬KnowsOwnError worlds i s}

private theorem sameObservation_erase (i : α) (s : Finset α) :
    SameObservation i s (s.erase i) := by simp [SameObservation]

theorem knows_iff_at_threshold {k : ℕ} {i : α} {s : Finset α} (hs : s ∈ AtLeast k) :
    KnowsOwnError (AtLeast k) i s ↔ i ∈ s ∧ s.card = k := by
  change k ≤ s.card at hs
  constructor
  · intro h
    have hi : i ∈ s := h s hs rfl
    refine ⟨hi, le_antisymm ?_ hs⟩
    by_contra! hlt
    have hc := card_erase_of_mem hi
    exact notMem_erase i s (h (s.erase i) (show k ≤ (s.erase i).card by omega)
      (sameObservation_erase i s))
  · rintro ⟨hi, hc⟩ t ht hobs
    by_contra hnot
    change k ≤ t.card at ht
    have he : t = s.erase i := (erase_eq_of_notMem hnot).symm.trans hobs
    rw [he, card_erase_of_mem hi, hc] at ht
    have hk : 0 < k := hc ▸ card_pos.mpr ⟨i, hi⟩
    omega

theorem afterSilence_threshold (k : ℕ) (hk : 0 < k) :
    AfterSilence (AtLeast k : Set (Finset α)) = AtLeast (k+1) := by
  ext s
  change (k ≤ s.card ∧ ∀ i, ¬KnowsOwnError (AtLeast k) i s) ↔ k+1 ≤ s.card
  constructor
  · rintro ⟨hs, hsilence⟩
    by_contra! h
    have he : s.card = k := by omega
    have hcard : 0 < s.card := by omega
    obtain ⟨i, hi⟩ := card_pos.mp hcard
    exact hsilence i ((knows_iff_at_threshold hs).2 ⟨hi, he⟩)
  · intro hs
    have he : k ≤ s.card := by omega
    exact ⟨he, fun i hi => by
      have := ((knows_iff_at_threshold he).1 hi).2
      omega⟩

/-- The public announcement imposes at least one error before the first lunch. -/
def publicWorlds : ℕ → Set (Finset α)
  | 0 => AtLeast 1
  | t+1 => AfterSilence (publicWorlds t)

theorem publicWorlds_eq (t : ℕ) : (publicWorlds t : Set (Finset α)) = AtLeast (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [publicWorlds, ih, afterSilence_threshold (t+1) (by omega)]

/-- Problem 27. All 17 resign together at the seventeenth lunch. -/
theorem problem27 :
    (∀ t < 16, ∀ i : Fin 17, ¬KnowsOwnError (publicWorlds t) i univ) ∧
      (∀ i : Fin 17, KnowsOwnError (publicWorlds 16) i univ) := by
  constructor
  · intro t ht i
    rw [publicWorlds_eq, knows_iff_at_threshold]
    · simp
      omega
    · change t+1 ≤ (univ : Finset (Fin 17)).card
      simp
      omega
  · intro i
    rw [publicWorlds_eq]
    have hs : (univ : Finset (Fin 17)) ∈ AtLeast (16+1) := by change 17 ≤ _; decide
    exact (knows_iff_at_threshold hs).2 ⟨mem_univ _, by decide⟩

def KnowsSomeError (worlds : Set (Finset α)) (i : α) (actual : Finset α) : Prop :=
  ∀ possible ∈ worlds, SameObservation i actual possible → possible.Nonempty

/-- Before the announcement, anyone seeing another error already knew that some error existed. -/
theorem knowsSomeError_before {i j : α} {s : Finset α} (hj : j ∈ s) (hji : j ≠ i) :
    KnowsSomeError Set.univ i s := by
  intro t _ hobs
  have hm : j ∈ s.erase i := mem_erase.mpr ⟨hji, hj⟩
  exact ⟨j, mem_of_mem_erase (hobs.symm ▸ hm)⟩

/-- A finite chain of worlds, each indistinguishable to one of the professors. -/
inductive ObservationChain (worlds : Set (Finset α)) : Finset α → Finset α → Prop
  | here {s} : s ∈ worlds → ObservationChain worlds s s
  | next {s t u} (i : α) : s ∈ worlds → SameObservation i s t →
      ObservationChain worlds t u → ObservationChain worlds s u

theorem removeErrors (s : Finset α) : ObservationChain Set.univ s ∅ := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s = ∅
    · subst s
      exact ObservationChain.here (Set.mem_univ _)
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr he
      exact ObservationChain.next i (Set.mem_univ _) (sameObservation_erase i s)
        (ih _ (erase_ssubset hi))

theorem chain_endpoint {worlds : Set (Finset α)} {s t : Finset α}
    (h : ObservationChain worlds s t) : t ∈ worlds := by
  induction h with
  | here hs => exact hs
  | next _ _ _ _ ih => exact ih

/-- Problem 28. Individual knowledge before the announcement and common knowledge after it.
In the finite possible-worlds model, common knowledge means truth at every endpoint of
a chain of the professors' observations. -/
theorem problem28 :
    (∀ i : Fin 17, KnowsSomeError Set.univ i univ) ∧
      ObservationChain Set.univ (univ : Finset (Fin 17)) ∅ ∧
      ∀ t : Finset (Fin 17), ObservationChain (AtLeast 1) univ t → t.Nonempty := by
  refine ⟨?_, removeErrors _, ?_⟩
  · intro i
    let j : Fin 17 := if i = 0 then 1 else 0
    have hji : j ≠ i := by
      by_cases hi : i = 0
      · simp [j, hi]
      · simpa [j, hi] using Ne.symm hi
    exact knowsSomeError_before (mem_univ j) hji
  · intro t ht
    exact card_pos.mp (chain_endpoint ht)

end Professors

end Spivak.Calculus.Chapter02
