import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace HillierLieberman.Chapter14

def IsSaddle {R C K : Type*} [LE K] (A : R → C → K) (i : R) (j : C) : Prop :=
  (∀ r, A r j ≤ A i j) ∧ (∀ c, A i j ≤ A i c)

def campaignOne : Fin 3 → Fin 3 → ℤ :=
  ![![1, 2, 4], ![1, 0, 5], ![0, 1, -1]]

theorem campaign_one_saddle : IsSaddle campaignOne 0 0 ∧ campaignOne 0 0 = 1 := by
  unfold IsSaddle
  decide

def campaignTwo : Fin 3 → Fin 3 → ℤ :=
  ![![-3, -2, 6], ![2, 0, 2], ![5, -2, -4]]

theorem campaign_two_saddle : IsSaddle campaignTwo 1 1 ∧ campaignTwo 1 1 = 0 := by
  unfold IsSaddle
  decide

def campaignThreeInt : Fin 3 → Fin 3 → ℤ :=
  ![![0, -2, 2], ![5, 4, -3], ![2, 3, -4]]

theorem campaign_three_no_pure_saddle :
    ∀ i j, ¬ IsSaddle campaignThreeInt i j := by
  unfold IsSaddle
  decide

theorem campaign_three_dominated_row :
    ∀ j, campaignThreeInt 2 j < campaignThreeInt 1 j := by
  decide

def IsMixed {I : Type*} [Fintype I] (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def rowAgainst {R C : Type*} [Fintype R] (A : R → C → ℝ) (p : R → ℝ) (j : C) : ℝ :=
  ∑ i, p i * A i j

def colAgainst {R C : Type*} [Fintype C] (A : R → C → ℝ) (q : C → ℝ) (i : R) : ℝ :=
  ∑ j, q j * A i j

def expectedPayoff {R C : Type*} [Fintype R] [Fintype C]
    (A : R → C → ℝ) (p : R → ℝ) (q : C → ℝ) : ℝ :=
  ∑ j, q j * rowAgainst A p j

theorem expectedPayoff_by_rows {R C : Type*} [Fintype R] [Fintype C]
    (A : R → C → ℝ) (p : R → ℝ) (q : C → ℝ) :
    expectedPayoff A p q = ∑ i, p i * colAgainst A q i := by
  unfold expectedPayoff rowAgainst colAgainst
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm]

/-- A lower bound against every pure column is a guarantee against every mixture. -/
theorem mixed_lower_bound {R C : Type*} [Fintype R] [Fintype C]
    (A : R → C → ℝ) (p : R → ℝ) (q : C → ℝ) (v : ℝ)
    (hq : IsMixed q) (h : ∀ j, v ≤ rowAgainst A p j) :
    v ≤ expectedPayoff A p q := by
  calc
    v = ∑ j, q j * v := by rw [← Finset.sum_mul, hq.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hq.1 j)

/-- An upper bound against every pure row is a guarantee against every mixture. -/
theorem mixed_upper_bound {R C : Type*} [Fintype R] [Fintype C]
    (A : R → C → ℝ) (p : R → ℝ) (q : C → ℝ) (v : ℝ)
    (hp : IsMixed p) (h : ∀ i, colAgainst A q i ≤ v) :
    expectedPayoff A p q ≤ v := by
  rw [expectedPayoff_by_rows]
  calc
    (∑ i, p i * colAgainst A q i) ≤ ∑ i, p i * v :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
    _ = v := by rw [← Finset.sum_mul, hp.2, one_mul]

def campaignThree (i j : Fin 3) : ℝ := campaignThreeInt i j

noncomputable def campaignRowMix : Fin 3 → ℝ := ![7 / 11, 4 / 11, 0]
noncomputable def campaignColMix : Fin 3 → ℝ := ![0, 5 / 11, 6 / 11]

theorem campaign_row_mix_valid : IsMixed campaignRowMix := by
  constructor
  · intro i
    fin_cases i <;> norm_num [campaignRowMix]
  · norm_num [campaignRowMix, Fin.sum_univ_succ]

theorem campaign_col_mix_valid : IsMixed campaignColMix := by
  constructor
  · intro i
    fin_cases i <;> norm_num [campaignColMix]
  · norm_num [campaignColMix, Fin.sum_univ_succ]

theorem campaign_row_guarantee (j : Fin 3) :
    2 / 11 ≤ rowAgainst campaignThree campaignRowMix j := by
  fin_cases j <;>
    norm_num [rowAgainst, campaignThree, campaignThreeInt, campaignRowMix, Fin.sum_univ_succ]

theorem campaign_col_guarantee (i : Fin 3) :
    colAgainst campaignThree campaignColMix i ≤ 2 / 11 := by
  fin_cases i <;>
    norm_num [colAgainst, campaignThree, campaignThreeInt, campaignColMix, Fin.sum_univ_succ]

/-- The strategies of Sections 14.4–14.5 certify the full game's value. -/
theorem campaign_three_mixed_equilibrium :
    expectedPayoff campaignThree campaignRowMix campaignColMix = 2 / 11 ∧
    (∀ p, IsMixed p → expectedPayoff campaignThree p campaignColMix ≤ 2 / 11) ∧
    (∀ q, IsMixed q → 2 / 11 ≤ expectedPayoff campaignThree campaignRowMix q) := by
  have upper p hp := mixed_upper_bound campaignThree p campaignColMix _ hp campaign_col_guarantee
  have lower q hq := mixed_lower_bound campaignThree campaignRowMix q _ hq campaign_row_guarantee
  exact ⟨le_antisymm (upper _ campaign_row_mix_valid) (lower _ campaign_col_mix_valid), upper, lower⟩

/-- Row and column inequalities give a weak-duality certificate for the game LPs. -/
theorem game_lp_weak_duality {R C : Type*} [Fintype R] [Fintype C]
    (A : R → C → ℝ) (p : R → ℝ) (q : C → ℝ) (lower upper : ℝ)
    (hp : IsMixed p) (hq : IsMixed q)
    (hl : ∀ j, lower ≤ rowAgainst A p j) (hu : ∀ i, colAgainst A q i ≤ upper) :
    lower ≤ upper :=
  (mixed_lower_bound A p q lower hq hl).trans (mixed_upper_bound A p q upper hp hu)

end HillierLieberman.Chapter14
