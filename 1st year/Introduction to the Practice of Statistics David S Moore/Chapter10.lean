import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 10
Moore, McCabe, and Craig, sixth edition, §§10.1–10.2.
This module builds the inferential formulas on the finite least-squares
algebra from the repository's Chapter 2. Reference quantiles are inputs.
-/

open scoped BigOperators

namespace Moore.Statistics.Chapter10

noncomputable section

variable {ι : Type*} [Fintype ι]

def mean (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

def centered (x : ι → ℝ) (i : ι) : ℝ := x i - mean x

theorem sum_centered [Nonempty ι] (x : ι → ℝ) : ∑ i, centered x i = 0 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centered, mean, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ h, sub_self]

def ss (x : ι → ℝ) : ℝ := ∑ i, centered x i ^ 2

def sp (x y : ι → ℝ) : ℝ := ∑ i, centered x i * centered y i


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

/-- The fitted residuals sum to zero. -/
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

/-- The stated slope and intercept minimize squared prediction errors. -/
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


def errorSS (x y : ι → ℝ) : ℝ :=
  loss x y (intercept x y) (slope x y)

def modelSS (x y : ι → ℝ) : ℝ :=
  slope x y ^ 2 * ss x

theorem modelSS_by_fitted_values (x y : ι → ℝ) :
    modelSS x y = ∑ i, (line (intercept x y) (slope x y) (x i) - mean y) ^ 2 := by
  rw [modelSS, ss, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold centered line intercept
  ring

/-- §10.2. Total response variation decomposes into model and error sums of squares. -/
theorem anova_decomposition (x y : ι → ℝ) (hx : ss x ≠ 0) :
    ss y = modelSS x y + errorSS x y := by
  rw [errorSS, fitted_loss_formula x y hx, modelSS, slope]
  field_simp
  ring

def errorDF (n : ℕ) : ℕ := n - 2

theorem anova_degrees_of_freedom (n : ℕ) (hn : 2 ≤ n) :
    1 + errorDF n = n - 1 := by
  unfold errorDF
  omega

def mse (x y : ι → ℝ) : ℝ :=
  errorSS x y / errorDF (Fintype.card ι)

def residualSD (x y : ι → ℝ) : ℝ := Real.sqrt (mse x y)

def slopeSE (x y : ι → ℝ) : ℝ := residualSD x y / Real.sqrt (ss x)

def leverage (x : ι → ℝ) (target : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ + (target - mean x) ^ 2 / ss x

def meanResponseSE (x y : ι → ℝ) (target : ℝ) : ℝ :=
  residualSD x y * Real.sqrt (leverage x target)

def predictionSE (x y : ι → ℝ) (target : ℝ) : ℝ :=
  residualSD x y * Real.sqrt (1 + leverage x target)

def estimateInterval (estimate se critical : ℝ) : Set ℝ :=
  Set.Icc (estimate - critical * se) (estimate + critical * se)

def slopeInterval (x y : ι → ℝ) (critical : ℝ) : Set ℝ :=
  estimateInterval (slope x y) (slopeSE x y) critical

def meanResponseInterval (x y : ι → ℝ) (target critical : ℝ) : Set ℝ :=
  estimateInterval (line (intercept x y) (slope x y) target)
    (meanResponseSE x y target) critical

def predictionInterval (x y : ι → ℝ) (target critical : ℝ) : Set ℝ :=
  estimateInterval (line (intercept x y) (slope x y) target)
    (predictionSE x y target) critical

theorem leverage_min_at_mean (x : ι → ℝ) (hx : 0 < ss x) (target : ℝ) :
    leverage x (mean x) ≤ leverage x target := by
  unfold leverage
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hx.le)

theorem predictionSE_sq (x y : ι → ℝ) (hx : 0 < ss x) (target : ℝ) :
    predictionSE x y target ^ 2 =
      meanResponseSE x y target ^ 2 + residualSD x y ^ 2 := by
  have hl : 0 ≤ leverage x target := by
    unfold leverage
    positivity
  rw [predictionSE, meanResponseSE, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + leverage x target), Real.sq_sqrt hl]
  ring

def slopeT (x y : ι → ℝ) : ℝ := slope x y / slopeSE x y

def regressionF (x y : ι → ℝ) : ℝ := modelSS x y / mse x y

/-- In simple linear regression the slope test for zero slope has F = t². -/
theorem regressionF_eq_slopeT_sq (x y : ι → ℝ) (hx : 0 < ss x) (he : 0 < mse x y) :
    regressionF x y = slopeT x y ^ 2 := by
  rw [regressionF, slopeT, slopeSE, residualSD, div_pow, div_pow, Real.sq_sqrt he.le,
    Real.sq_sqrt hx.le, modelSS, div_div_eq_mul_div]

private def nitrogenIntake : Fin 3 → ℝ := ![543 / 1000, 797 / 1000, 103 / 100]
private def nitrogenBalance : Fin 3 → ℝ := ![-234 / 10, 178 / 10, 673 / 10]

/-- Examples 10.13–10.15. Exact predictor variation and a bracket for the
slope printed as 185.882. -/
theorem nitrogen_fit :
    ss nitrogenIntake = 59329 / 500000 ∧
      185 < slope nitrogenIntake nitrogenBalance ∧ slope nitrogenIntake nitrogenBalance < 186 := by
  norm_num [ss, sp, slope, centered, mean, nitrogenIntake, nitrogenBalance, Fin.sum_univ_succ]

/-- The exact fitted slope, intercept, and residual sum of squares before
the intermediate rounding in Examples 10.15–10.17. -/
theorem nitrogen_fit_exact :
    slope nitrogenIntake nitrogenBalance = 11028200 / 59329 ∧
    intercept nitrogenIntake nitrogenBalance = -2845093 / 22530 ∧
    errorSS nitrogenIntake nitrogenBalance = 221027689 / 8899350 := by
  norm_num [errorSS, loss, line, intercept, slope, ss, sp, centered, mean,
    nitrogenIntake, nitrogenBalance, Fin.sum_univ_succ]

/-- Example 10.8. Arithmetic using the book's rounded coefficients and input. -/
theorem fuel_efficiency_rounded_prediction :
    line (-780 / 100) (787 / 100) (34 / 10) = 9479 / 500 := by
  norm_num [line]

end
end Moore.Statistics.Chapter10
