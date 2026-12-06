import Mathlib.LinearAlgebra.Matrix.Stochastic

/-! # Blitzstein and Hwang, Chapter 12: Markov Chain Monte Carlo -/

open Matrix Finset
open scoped BigOperators

namespace BlitzsteinHwang.Chapter12

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Off-diagonal accepted mass, expressed using symmetric equilibrium flow. -/
noncomputable def accepted (w : S → ℝ) (P : Matrix S S ℝ) (i j : S) : ℝ :=
  min (w i * P i j) (w j * P j i) / w i

/-- The diagonal absorbs all mass that does not move to a different state. -/
noncomputable def metropolisHastings (w : S → ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  fun i j => if i = j then 1 - ∑ k ∈ univ.erase i, accepted w P i k else accepted w P i j

noncomputable def acceptanceProbability (w : S → ℝ) (P : Matrix S S ℝ) (i j : S) : ℝ :=
  min 1 ((w j * P j i) / (w i * P i j))

omit [Fintype S] [DecidableEq S] in
theorem accepted_eq_proposal_mul (w : S → ℝ) (P : Matrix S S ℝ)
    {i j : S} (hw : 0 < w i) (hp : 0 < P i j) :
    accepted w P i j = P i j * acceptanceProbability w P i j := by
  unfold accepted acceptanceProbability
  by_cases h : w i * P i j ≤ w j * P j i
  · have hr : 1 ≤ w j * P j i / (w i * P i j) :=
      (le_div_iff₀ (mul_pos hw hp)).2 (by simpa using h)
    rw [min_eq_left h, min_eq_left hr, mul_one, mul_comm (w i), mul_div_cancel_right₀ _ hw.ne']
  · have h' := le_of_lt (lt_of_not_ge h)
    have hr : w j * P j i / (w i * P i j) ≤ 1 :=
      (div_le_iff₀ (mul_pos hw hp)).2 (by simpa using h')
    rw [min_eq_right h', min_eq_right hr]
    field_simp

theorem metropolisHastings_stochastic {w : S → ℝ} {P : Matrix S S ℝ}
    (hw : ∀ i, 0 < w i) (hP : P ∈ rowStochastic ℝ S) :
    metropolisHastings w P ∈ rowStochastic ℝ S := by
  have hle i j : accepted w P i j ≤ P i j := by
    exact (div_le_iff₀ (hw i)).2 (by rw [mul_comm (P i j)]; exact min_le_left _ _)
  have hn i j : 0 ≤ accepted w P i j :=
    div_nonneg (le_min (mul_nonneg (hw i).le (hP.1 i j))
      (mul_nonneg (hw j).le (hP.1 j i))) (hw i).le
  rw [mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    by_cases hij : i = j
    · subst j
      simp only [metropolisHastings, ite_true, sub_nonneg]
      calc
        _ ≤ ∑ k ∈ univ.erase i, P i k := sum_le_sum fun k _ => hle i k
        _ ≤ ∑ k, P i k := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun k _ _ => hP.1 i k)
        _ = 1 := sum_row_of_mem_rowStochastic hP i
    · simpa [metropolisHastings, hij] using hn i j
  · intro i
    rw [← sum_erase_add _ _ (mem_univ i)]
    have he : (∑ k ∈ univ.erase i, metropolisHastings w P i k) =
        ∑ k ∈ univ.erase i, accepted w P i k := by
      exact sum_congr rfl fun k hk => ite_eq_right (fun hij => (ne_of_mem_erase hk) hij.symm)
    rw [he]
    simp [metropolisHastings]

theorem metropolisHastings_balance {w : S → ℝ} (P : Matrix S S ℝ) (hw : ∀ i, 0 < w i)
    (i j : S) :
    w i * metropolisHastings w P i j = w j * metropolisHastings w P j i := by
  by_cases h : i = j
  · subst j
    rfl
  · have hn : j ≠ i := Ne.symm h
    simp only [metropolisHastings, h, hn, ite_false, accepted]
    rw [min_comm (w j * P j i)]
    have cancel (a b : ℝ) (ha : a ≠ 0) : a * (b / a) = b := by
      rw [← mul_div_assoc, mul_comm a, mul_div_cancel_right₀ _ ha]
    rw [cancel _ _ (hw i).ne', cancel _ _ (hw j).ne']


theorem invariant_of_balance {P : Matrix S S ℝ} {w : S → ℝ}
    (hP : P ∈ rowStochastic ℝ S) (h : ∀ i j, w i * P i j = w j * P j i) :
    w ᵥ* P = w := by
  funext j
  change (∑ i, w i * P i j) = w j
  simp_rw [h _ j, ← mul_sum, sum_row_of_mem_rowStochastic hP, mul_one]

theorem metropolisHastings_invariant {P : Matrix S S ℝ} {w : S → ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hw : ∀ i, 0 < w i) :
    w ᵥ* metropolisHastings w P = w :=
  invariant_of_balance (metropolisHastings_stochastic hw hP) (metropolisHastings_balance P hw)

theorem metropolisHastings_of_balance {P : Matrix S S ℝ} {w : S → ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hw : ∀ i, 0 < w i)
    (h : ∀ i j, w i * P i j = w j * P j i) :
    metropolisHastings w P = P := by
  have he i j : accepted w P i j = P i j := by
    rw [accepted, ← h i j, min_self, mul_comm, mul_div_cancel_right₀ _ (hw i).ne']
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [metropolisHastings, ite_true, he]
    have hs := sum_erase_add univ (fun k => P i k) (mem_univ i)
    rw [sum_row_of_mem_rowStochastic hP] at hs
    linarith
  · simp [metropolisHastings, hij, he]

/-- The proposal must have positive mass in both directions for a move to survive. -/
theorem metropolisHastings_offDiagonal_pos_iff {P : Matrix S S ℝ} {w : S → ℝ}
    (hw : ∀ i, 0 < w i) {i j : S} (hij : i ≠ j) :
    0 < metropolisHastings w P i j ↔ 0 < P i j ∧ 0 < P j i := by
  simp [metropolisHastings, hij, accepted, div_pos_iff_of_pos_right (hw i),
    lt_min_iff, mul_pos_iff_of_pos_left (hw i), mul_pos_iff_of_pos_left (hw j)]

/-- The target weights can be supplied without their normalizing constant. -/
theorem metropolisHastings_scale (w : S → ℝ) (P : Matrix S S ℝ) {c : ℝ} (hc : 0 < c) :
    metropolisHastings (fun i => c * w i) P = metropolisHastings w P := by
  have h i j : accepted (fun k => c * w k) P i j = accepted w P i j := by
    simp only [accepted, mul_assoc]
    rw [← mul_min_of_nonneg _ _ hc.le, mul_div_mul_left _ _ hc.ne']
  ext i j
  simp only [metropolisHastings, h]

section Gibbs

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Resample the first coordinate from the joint weights conditional on the second. -/
noncomputable def gibbsFirst (w : A × B → ℝ) : Matrix (A × B) (A × B) ℝ :=
  fun i j => if i.2 = j.2 then w j / ∑ a, w (a, i.2) else 0

/-- Resample the second coordinate conditional on the first. -/
noncomputable def gibbsSecond (w : A × B → ℝ) : Matrix (A × B) (A × B) ℝ :=
  fun i j => if i.1 = j.1 then w j / ∑ b, w (i.1, b) else 0

noncomputable def systematicScan (w : A × B → ℝ) : Matrix (A × B) (A × B) ℝ :=
  gibbsFirst w * gibbsSecond w

noncomputable def randomScan (w : A × B → ℝ) : Matrix (A × B) (A × B) ℝ :=
  fun i j => (gibbsFirst w i j + gibbsSecond w i j) / 2

variable {w : A × B → ℝ}

theorem gibbsFirst_stochastic (hw : ∀ i, 0 < w i) :
    gibbsFirst w ∈ rowStochastic ℝ (A × B) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold gibbsFirst
    split
    · exact div_nonneg (hw j).le (sum_nonneg fun a _ => (hw (a, i.2)).le)
    · exact le_rfl
  · have hd : 0 < ∑ a, w (a, i.2) :=
      (hw i).trans_le (single_le_sum (fun a _ => (hw (a, i.2)).le) (mem_univ i.1))
    simp only [gibbsFirst, Fintype.sum_prod_type, eq_comm (a := i.2), sum_ite_eq', mem_univ, ite_true]
    rw [← sum_div, div_self hd.ne']

theorem gibbsSecond_stochastic (hw : ∀ i, 0 < w i) :
    gibbsSecond w ∈ rowStochastic ℝ (A × B) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold gibbsSecond
    split
    · exact div_nonneg (hw j).le (sum_nonneg fun b _ => (hw (i.1, b)).le)
    · exact le_rfl
  · have hd : 0 < ∑ b, w (i.1, b) :=
      (hw i).trans_le (single_le_sum (fun b _ => (hw (i.1, b)).le) (mem_univ i.2))
    simp only [gibbsSecond, Fintype.sum_prod_type_right, sum_ite_eq, mem_univ, ite_true]
    rw [← sum_div, div_self hd.ne']

omit [Fintype B] [DecidableEq A] in
theorem gibbsFirst_balance (i j : A × B) :
    w i * gibbsFirst w i j = w j * gibbsFirst w j i := by
  by_cases h : i.2 = j.2
  · simp [gibbsFirst, h, ← mul_div_assoc, mul_comm (w i) (w j)]
  · simp [gibbsFirst, h, Ne.symm h]

omit [Fintype A] [DecidableEq B] in
theorem gibbsSecond_balance (i j : A × B) :
    w i * gibbsSecond w i j = w j * gibbsSecond w j i := by
  by_cases h : i.1 = j.1
  · simp [gibbsSecond, h, ← mul_div_assoc, mul_comm (w i) (w j)]
  · simp [gibbsSecond, h, Ne.symm h]

theorem systematicScan_stochastic (hw : ∀ i, 0 < w i) :
    systematicScan w ∈ rowStochastic ℝ (A × B) :=
  (rowStochastic ℝ (A × B)).mul_mem (gibbsFirst_stochastic hw) (gibbsSecond_stochastic hw)

theorem systematicScan_invariant (hw : ∀ i, 0 < w i) :
    w ᵥ* systematicScan w = w := by
  rw [systematicScan, ← vecMul_vecMul,
    invariant_of_balance (gibbsFirst_stochastic hw) gibbsFirst_balance,
    invariant_of_balance (gibbsSecond_stochastic hw) gibbsSecond_balance]

theorem randomScan_stochastic (hw : ∀ i, 0 < w i) :
    randomScan w ∈ rowStochastic ℝ (A × B) := by
  have h₁ := gibbsFirst_stochastic hw
  have h₂ := gibbsSecond_stochastic hw
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => div_nonneg (add_nonneg (h₁.1 i j) (h₂.1 i j)) (by norm_num), fun i => ?_⟩
  simp only [randomScan, ← sum_div, sum_add_distrib, sum_row_of_mem_rowStochastic h₁,
    sum_row_of_mem_rowStochastic h₂]
  norm_num

theorem randomScan_balance (i j : A × B) :
    w i * randomScan w i j = w j * randomScan w j i := by
  simp only [randomScan, ← mul_div_assoc, mul_add, gibbsFirst_balance i j, gibbsSecond_balance i j]

theorem randomScan_invariant (hw : ∀ i, 0 < w i) : w ᵥ* randomScan w = w :=
  invariant_of_balance (randomScan_stochastic hw) randomScan_balance

/-- Theorem 12.2.3, including the self-transition in the resulting kernel. -/
theorem randomScan_metropolisHastings (hw : ∀ i, 0 < w i) :
    metropolisHastings w (randomScan w) = randomScan w :=
  metropolisHastings_of_balance (randomScan_stochastic hw) hw randomScan_balance

theorem randomScan_acceptance_eq_one (hw : ∀ i, 0 < w i) {i j : A × B}
    (hij : 0 < randomScan w i j) :
    acceptanceProbability w (randomScan w) i j = 1 := by
  rw [acceptanceProbability, ← randomScan_balance i j, div_self (mul_pos (hw i) hij).ne', min_self]

end Gibbs
end BlitzsteinHwang.Chapter12
