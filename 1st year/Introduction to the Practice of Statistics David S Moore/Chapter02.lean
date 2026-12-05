import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 2
Moore, McCabe, and Craig, sixth edition. Selected material from
"Looking at Data—Relationships", §§2.1–2.6.
-/

namespace Moore.Statistics.Chapter02

open scoped BigOperators

/-- Each row provides one explanatory and one response value on the same case. -/
def scatterPoints {ι X Y : Type*} (rows : List ι) (x : ι → X) (y : ι → Y) :
    List (X × Y) :=
  rows.map fun i => (x i, y i)

theorem scatterPoints_length {ι X Y : Type*}
    (rows : List ι) (x : ι → X) (y : ι → Y) :
    (scatterPoints rows x y).length = rows.length := by simp [scatterPoints]

/-- §2.1, exercise 2.4. Volumes in ounces and prices in cents. -/
def drinkPoints : List (ℕ × ℕ) := [(12, 315), (16, 365), (24, 415)]

theorem drink_prices_increase : drinkPoints.Pairwise (fun p q => p.2 < q.2) := by
  simp [drinkPoints]

noncomputable section Quantitative

variable {ι : Type*} [Fintype ι]

def mean (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

def centered (x : ι → ℝ) (i : ι) : ℝ := x i - mean x

theorem sum_centered [Nonempty ι] (x : ι → ℝ) : ∑ i, centered x i = 0 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centered, mean, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ h, sub_self]

def ss (x : ι → ℝ) : ℝ := ∑ i, centered x i ^ 2

def sp (x y : ι → ℝ) : ℝ := ∑ i, centered x i * centered y i

theorem ss_nonneg (x : ι → ℝ) : 0 ≤ ss x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sp_symm (x y : ι → ℝ) : sp x y = sp y x := by
  simp only [sp, mul_comm]

/-- Pearson correlation. It is interpreted only for two nonconstant
variables, as expressed by the positive sums of squares in its bounds theorem. -/
noncomputable def correlation (x y : ι → ℝ) : ℝ :=
  sp x y / Real.sqrt (ss x * ss y)

theorem correlation_symm (x y : ι → ℝ) : correlation x y = correlation y x := by
  rw [correlation, correlation, sp_symm, mul_comm (ss x) (ss y)]

theorem correlation_range (x y : ι → ℝ) (hx : 0 < ss x) (hy : 0 < ss y) :
    -1 ≤ correlation x y ∧ correlation x y ≤ 1 := by
  have hp := mul_pos hx hy
  have hz := Real.sqrt_pos.2 hp
  have hsq : sp x y ^ 2 ≤ ss x * ss y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (centered x) (centered y)
  have he := Real.sq_sqrt hp.le
  rw [correlation, le_div_iff₀ hz, div_le_iff₀ hz]
  constructor <;> nlinarith

def slope (x y : ι → ℝ) : ℝ := sp x y / ss x

def intercept (x y : ι → ℝ) : ℝ := mean y - slope x y * mean x

def line (a b x : ℝ) : ℝ := a + b * x

def residual (x y : ι → ℝ) (i : ι) : ℝ :=
  y i - line (intercept x y) (slope x y) (x i)

def loss (x y : ι → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, (y i - line a b (x i)) ^ 2

theorem line_through_means (x y : ι → ℝ) :
    line (intercept x y) (slope x y) (mean x) = mean y := by
  unfold line intercept
  ring

theorem residual_centered (x y : ι → ℝ) (i : ι) :
    residual x y i = centered y i - slope x y * centered x i := by
  unfold residual line intercept centered
  ring

/-- §2.4. The fitted residuals sum to zero. -/
theorem sum_residual [Nonempty ι] (x y : ι → ℝ) : ∑ i, residual x y i = 0 := by
  simp only [residual_centered, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_centered, mul_zero, sub_zero]

private theorem residual_orthogonal_centered (x y : ι → ℝ) (hx : ss x ≠ 0) :
    ∑ i, centered x i * residual x y i = 0 := by
  calc
    _ = ∑ i, (centered x i * centered y i - slope x y * centered x i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [residual_centered]
      ring
    _ = sp x y - slope x y * ss x := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    _ = 0 := by rw [slope, div_mul_cancel₀ _ hx, sub_self]

theorem sum_predictor_mul_residual [Nonempty ι] (x y : ι → ℝ) (hx : ss x ≠ 0) :
    ∑ i, x i * residual x y i = 0 := by
  calc
    _ = ∑ i, (centered x i * residual x y i + mean x * residual x y i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold centered
      ring
    _ = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_residual,
        residual_orthogonal_centered x y hx, mul_zero, add_zero]

/-- The difference in squared errors equals the squared distance between predictions. -/
theorem loss_decomposition [Nonempty ι] (x y : ι → ℝ) (hx : ss x ≠ 0) (a b : ℝ) :
    loss x y a b = loss x y (intercept x y) (slope x y) +
      ∑ i, (line (intercept x y) (slope x y) (x i) - line a b (x i)) ^ 2 := by
  have hcross : ∑ i, (2 * (intercept x y - a) * residual x y i +
      2 * (slope x y - b) * (x i * residual x y i)) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_residual, sum_predictor_mul_residual x y hx, mul_zero, mul_zero, add_zero]
  calc
    _ = ∑ i, (residual x y i ^ 2 +
      (line (intercept x y) (slope x y) (x i) - line a b (x i)) ^ 2 +
      (2 * (intercept x y - a) * residual x y i +
        2 * (slope x y - b) * (x i * residual x y i))) := by
      unfold loss
      apply Finset.sum_congr rfl
      intro i _
      unfold residual line
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, hcross, add_zero, Finset.sum_add_distrib]
      rfl

/-- §2.3. The stated slope and intercept minimize squared prediction errors. -/
theorem least_squares [Nonempty ι] (x y : ι → ℝ) (hx : ss x ≠ 0) (a b : ℝ) :
    loss x y (intercept x y) (slope x y) ≤ loss x y a b := by
  rw [loss_decomposition x y hx a b]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The residual sum of squares equals total response variation minus
the variation explained by the fitted line. -/
theorem fitted_loss_formula (x y : ι → ℝ) (hx : ss x ≠ 0) :
    loss x y (intercept x y) (slope x y) = ss y - sp x y ^ 2 / ss x := by
  calc
    _ = ∑ i, (centered y i ^ 2 - (2 * slope x y) *
        (centered x i * centered y i) + slope x y ^ 2 * centered x i ^ 2) := by
      unfold loss
      apply Finset.sum_congr rfl
      intro i _
      change residual x y i ^ 2 = _
      rw [residual_centered]
      ring
    _ = ss y - (2 * slope x y) * sp x y + slope x y ^ 2 * ss x := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    _ = _ := by
      unfold slope
      field_simp; ring

/-- §2.3. For positive predictor and response variation, the fraction of
response variation explained by the fitted line equals Pearson r squared. -/
theorem explained_fraction_eq_correlation_sq (x y : ι → ℝ)
    (hx : 0 < ss x) (hy : 0 < ss y) :
    (ss y - loss x y (intercept x y) (slope x y)) / ss y =
      correlation x y ^ 2 := by
  rw [fitted_loss_formula x y hx.ne', correlation, div_pow,
    Real.sq_sqrt (mul_nonneg hx.le hy.le)]
  have he : ss y - (ss y - sp x y ^ 2 / ss x) = sp x y ^ 2 / ss x := by ring
  rw [he, div_div]

private def examFirst : Fin 8 → ℝ := ![153, 144, 162, 149, 127, 118, 158, 153]
private def examFinal : Fin 8 → ℝ := ![145, 140, 145, 170, 145, 175, 170, 160]

/-- Exercise 2.58 fits a line to the eight cases in Exercise 2.6. -/
theorem exam_regression :
    slope examFirst examFinal = -305 / 1654 ∧
      intercept examFirst examFinal = 302815 / 1654 := by
  norm_num [intercept, slope, ss, sp, centered, mean, examFirst, examFinal, Fin.sum_univ_succ]

end Quantitative

section Tables

variable {R C : Type*} [Fintype R] [Fintype C]

def rowTotal (counts : R → C → ℕ) (r : R) : ℕ := ∑ c, counts r c

def columnTotal (counts : R → C → ℕ) (c : C) : ℕ := ∑ r, counts r c

def tableTotal (counts : R → C → ℕ) : ℕ := ∑ r, rowTotal counts r

theorem tableTotal_by_columns (counts : R → C → ℕ) :
    tableTotal counts = ∑ c, columnTotal counts c := by
  unfold tableTotal rowTotal columnTotal
  exact Finset.sum_comm

def jointProportion (counts : R → C → ℕ) (r : R) (c : C) : ℚ :=
  (counts r c : ℚ) / tableTotal counts

def rowMarginal (counts : R → C → ℕ) (r : R) : ℚ :=
  (rowTotal counts r : ℚ) / tableTotal counts

def columnMarginal (counts : R → C → ℕ) (c : C) : ℚ :=
  (columnTotal counts c : ℚ) / tableTotal counts

theorem rowMarginal_eq_sum (counts : R → C → ℕ) (r : R) :
    rowMarginal counts r = ∑ c, jointProportion counts r c := by
  simp only [rowMarginal, jointProportion, rowTotal, Nat.cast_sum, Finset.sum_div]

theorem columnMarginal_eq_sum (counts : R → C → ℕ) (c : C) :
    columnMarginal counts c = ∑ r, jointProportion counts r c := by
  simp only [columnMarginal, jointProportion, columnTotal, Nat.cast_sum, Finset.sum_div]

/-- Conditional row distribution. An empty row does not determine a distribution. -/
def givenRow (counts : R → C → ℕ) (r : R) : Option (C → ℚ) :=
  if rowTotal counts r = 0 then none
  else some (fun c => (counts r c : ℚ) / rowTotal counts r)

omit [Fintype R] in
theorem givenRow_sum (counts : R → C → ℕ) (r : R) {p : C → ℚ} (h : givenRow counts r = some p) :
    ∑ c, p c = 1 := by
  by_cases hz : rowTotal counts r = 0
  · simp [givenRow, hz] at h
  · simp only [givenRow, if_neg hz, Option.some.injEq] at h
    rw [← h, ← Finset.sum_div]
    have ht : (rowTotal counts r : ℚ) ≠ 0 := by exact_mod_cast hz
    simpa only [rowTotal, Nat.cast_sum] using div_self ht

/-- §§2.5, examples 2.35–2.36. The entries are delayed counts over flight totals. -/
theorem flight_delay_simpson :
    (62 / 559 : ℚ) < 117 / 811 ∧
    (12 / 233 : ℚ) < 415 / 5255 ∧
    ((117 + 415) / (811 + 5255) : ℚ) < (62 + 12) / (559 + 233) := by norm_num

end Tables

section Causation

/-- §2.6 illustration: identical observational pairs can arise from a
direct effect or a common cause. The Boolean u represents the background. -/
def directOutcome (_u treatment : Bool) : Bool := treatment
def commonCauseOutcome (u _treatment : Bool) : Bool := u

theorem observation_does_not_identify_intervention :
    (∀ u, directOutcome u u = commonCauseOutcome u u) ∧
    (∀ u, directOutcome u false ≠ directOutcome u true) ∧
    (∀ u, commonCauseOutcome u false = commonCauseOutcome u true) := by
  simp [directOutcome, commonCauseOutcome]

end Causation

end Moore.Statistics.Chapter02
