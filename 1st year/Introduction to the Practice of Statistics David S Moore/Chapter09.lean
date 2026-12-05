import Mathlib.Probability.Distributions.Gamma
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 9
Moore, McCabe, and Craig, sixth edition, §§9.1–9.3.
Expected counts and Pearson statistics use exact rational arithmetic.
Chi-square tail areas are reference probabilities for the large-sample tests.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Moore.Statistics.Chapter09

section Tables

variable {R C : Type*} [Fintype R] [Fintype C]

def rowCount (obs : R → C → ℕ) (r : R) : ℕ := ∑ c, obs r c

def columnCount (obs : R → C → ℕ) (c : C) : ℕ := ∑ r, obs r c

def total (obs : R → C → ℕ) : ℕ := ∑ r, rowCount obs r

theorem total_by_columns (obs : R → C → ℕ) :
    total obs = ∑ c, columnCount obs c := by
  unfold total rowCount columnCount
  exact Finset.sum_comm

/-- Expected frequency under the fitted independence model, using the
same formula in the homogeneity test. The grand total should be positive. -/
def expected (obs : R → C → ℕ) (r : R) (c : C) : ℚ :=
  (rowCount obs r : ℚ) * (columnCount obs c : ℚ) / total obs

theorem expected_row_sum (obs : R → C → ℕ) (h : total obs ≠ 0) (r : R) :
    ∑ c, expected obs r c = rowCount obs r := by
  have ht : (total obs : ℚ) ≠ 0 := by exact_mod_cast h
  simp only [expected, ← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum, ← total_by_columns]
  exact mul_div_cancel_right₀ _ ht

theorem expected_column_sum (obs : R → C → ℕ) (h : total obs ≠ 0) (c : C) :
    ∑ r, expected obs r c = columnCount obs c := by
  have ht : (total obs : ℚ) ≠ 0 := by exact_mod_cast h
  simp only [expected, ← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum]
  change (total obs : ℚ) * columnCount obs c / total obs = _
  exact mul_div_cancel_left₀ _ ht

/-- The joint empirical proportion equals the product of the empirical
marginals exactly when the observed count equals its fitted count. -/
theorem independence_cell_iff (obs : R → C → ℕ) (h : total obs ≠ 0) (r : R) (c : C) :
    (obs r c : ℚ) / total obs =
      ((rowCount obs r : ℚ) / total obs) * ((columnCount obs c : ℚ) / total obs) ↔
      (obs r c : ℚ) = expected obs r c := by
  have ht : (total obs : ℚ) ≠ 0 := by exact_mod_cast h
  have he : ((rowCount obs r : ℚ) / total obs) * ((columnCount obs c : ℚ) / total obs) =
      expected obs r c / total obs := by
    unfold expected
    ring
  rw [he]
  exact div_left_inj' ht

/-- In a nonempty column, the observed within-column proportion equals the
overall row proportion exactly when the cell equals its fitted count. -/
theorem homogeneity_cell_iff (obs : R → C → ℕ) (ht : total obs ≠ 0)
    (r : R) (c : C) (hc : columnCount obs c ≠ 0) :
    (obs r c : ℚ) / columnCount obs c = (rowCount obs r : ℚ) / total obs ↔
      (obs r c : ℚ) = expected obs r c := by
  have ht' : (total obs : ℚ) ≠ 0 := by exact_mod_cast ht
  have hc' : (columnCount obs c : ℚ) ≠ 0 := by exact_mod_cast hc
  rw [div_eq_div_iff hc' ht', expected, eq_div_iff ht']

def pearsonCell (observed expectedCount : ℚ) : ℚ :=
  (observed - expectedCount) ^ 2 / expectedCount

/-- The usual test requires positive fitted frequencies in every cell. -/
def pearson (obs : R → C → ℕ) : ℚ :=
  ∑ r, ∑ c, pearsonCell (obs r c) (expected obs r c)

theorem pearson_nonnegative (obs : R → C → ℕ) : 0 ≤ pearson obs := by
  apply Finset.sum_nonneg
  intro r _
  apply Finset.sum_nonneg
  intro c _
  unfold pearsonCell expected
  positivity

theorem pearson_eq_zero_iff (obs : R → C → ℕ)
    (h : ∀ r c, 0 < expected obs r c) :
    pearson obs = 0 ↔ ∀ r c, (obs r c : ℚ) = expected obs r c := by
  unfold pearson
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_implies]
    apply forall_congr'
    intro r
    rw [Finset.sum_eq_zero_iff_of_nonneg]
    · simp [pearsonCell, (h r _).ne', sub_eq_zero]
    · exact fun c _ => div_nonneg (sq_nonneg _) (h r c).le
  · exact fun r _ => Finset.sum_nonneg fun c _ => div_nonneg (sq_nonneg _) (h r c).le

def tableDF (rows columns : ℕ) : ℕ := (rows - 1) * (columns - 1)

theorem two_by_two_df : tableDF 2 2 = 1 := rfl

/-- Observed counts from the ongoing fright symptoms study, Examples 9.3–9.6. -/
def frightSymptoms : Fin 2 → Fin 2 → ℕ := ![![7, 29], ![31, 50]]

theorem fright_expected_and_pearson :
    expected frightSymptoms 0 0 = 152 / 13 ∧ pearson frightSymptoms = 48373 / 12008 := by
  norm_num [pearson, pearsonCell, expected, total, rowCount, columnCount, frightSymptoms,
    Fin.sum_univ_succ]

/-- Observed counts in Examples 9.8–9.10, with rows French, Italian, other
and columns no music, French music, Italian music. -/
def wineSales : Fin 3 → Fin 3 → ℕ :=
  ![![30, 39, 30], ![11, 1, 19], ![43, 35, 35]]

theorem wine_expected_count : expected wineSales 0 0 = 308 / 9 := by
  norm_num [expected, total, rowCount, columnCount, wineSales, Fin.sum_univ_succ]

theorem wine_pearson : pearson wineSales = 4930470 / 269731 ∧ tableDF 3 3 = 4 := by
  norm_num [pearson, pearsonCell, expected, total, rowCount, columnCount, wineSales,
    Fin.sum_univ_succ, tableDF]

end Tables

section ReferenceLaw

/-- Chi-square reference distribution with positive degrees of freedom.
Mathlib's gamma distribution uses a rate parameter. -/
noncomputable def chiSquareReference (df : ℕ) : Measure ℝ :=
  gammaMeasure ((df : ℝ) / 2) (1 / 2)

theorem chiSquareReference_probability (df : ℕ) (hdf : 0 < df) :
    IsProbabilityMeasure (chiSquareReference df) := by
  have hd : (0 : ℝ) < df := by exact_mod_cast hdf
  exact isProbabilityMeasure_gammaMeasure (div_pos hd (by norm_num)) (by norm_num)

noncomputable def chiSquareTail (df : ℕ) (statistic : ℝ) :=
  chiSquareReference df (Set.Ici statistic)

theorem chiSquareTail_antitone (df : ℕ) : Antitone (chiSquareTail df) := by
  intro a b hab
  exact measure_mono (Set.Ici_subset_Ici.mpr hab)

end ReferenceLaw

section GoodnessOfFit

variable {A : Type*} [Fintype A]

/-- §9.3. Null frequencies for one categorical sample with specified
category probabilities. -/
def fitExpected (obs : A → ℕ) (prob : A → ℚ) (a : A) : ℚ :=
  ((∑ i, obs i : ℕ) : ℚ) * prob a

theorem fitExpected_sum (obs : A → ℕ) (prob : A → ℚ) (hn : ∑ a, prob a = 1) :
    ∑ a, fitExpected obs prob a = ((∑ a, obs a : ℕ) : ℚ) := by
  simp only [fitExpected, ← Finset.mul_sum, hn, mul_one]

def goodnessOfFit (obs : A → ℕ) (prob : A → ℚ) : ℚ :=
  ∑ a, pearsonCell (obs a) (fitExpected obs prob a)

def fitDF (categories : ℕ) : ℕ := categories - 1

/-- Example 9.14: Sunday to Saturday, with equal specified probabilities. -/
def collisions : Fin 7 → ℕ := ![20, 133, 126, 159, 136, 113, 12]

theorem collisions_goodness_of_fit :
    goodnessOfFit collisions (fun _ => 1 / 7) = 145984 / 699 ∧ fitDF 7 = 6 := by
  norm_num [goodnessOfFit, pearsonCell, fitExpected, collisions, Fin.sum_univ_succ, fitDF]

end GoodnessOfFit

end Moore.Statistics.Chapter09
