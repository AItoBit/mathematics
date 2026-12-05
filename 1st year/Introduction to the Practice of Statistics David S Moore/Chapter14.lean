import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 14
Moore, McCabe, and Craig, sixth edition, §§14.1–14.2.
Logistic probabilities, odds ratios, and the transformation of inferential
bounds. Reported standard errors and critical values are inputs.
-/

namespace Moore.Statistics.Chapter14

noncomputable section

def odds (p : ℝ) : ℝ := p / (1 - p)

def logit (p : ℝ) : ℝ := Real.log (odds p)

def sigmoid (z : ℝ) : ℝ := Real.exp z / (1 + Real.exp z)

theorem sigmoid_bounds (z : ℝ) : 0 < sigmoid z ∧ sigmoid z < 1 := by
  have h := Real.exp_pos z
  exact ⟨div_pos h (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem odds_sigmoid (z : ℝ) : odds (sigmoid z) = Real.exp z := by
  have he : 0 < Real.exp z := Real.exp_pos z
  have hd : 0 < 1 + Real.exp z := by positivity
  have h : 1 - sigmoid z = 1 / (1 + Real.exp z) := by
    unfold sigmoid
    field_simp
    ring
  rw [odds, h, sigmoid]
  field_simp

theorem logit_sigmoid (z : ℝ) : logit (sigmoid z) = z := by
  rw [logit, odds_sigmoid, Real.log_exp]

theorem sigmoid_logit {p : ℝ} (hp : 0 < p) (h₁ : p < 1) :
    sigmoid (logit p) = p := by
  have ho : 0 < odds p := div_pos hp (sub_pos.mpr h₁)
  have hd : 1 - p ≠ 0 := (sub_pos.mpr h₁).ne'
  have he : 1 + odds p ≠ 0 := by positivity
  rw [sigmoid, logit, Real.exp_log ho]
  apply (div_eq_iff he).mpr
  unfold odds
  field_simp
  ring

def fittedProbability (intercept slope x : ℝ) : ℝ := sigmoid (intercept + slope * x)

theorem fitted_logit (intercept slope x : ℝ) :
    logit (fittedProbability intercept slope x) = intercept + slope * x :=
  logit_sigmoid _

/-- For a change of d units, the odds multiply by exp(slope*d). -/
theorem odds_ratio_change (intercept slope x d : ℝ) :
    odds (fittedProbability intercept slope (x + d)) /
      odds (fittedProbability intercept slope x) = Real.exp (slope * d) := by
  simp only [fittedProbability, odds_sigmoid, ← Real.exp_sub]
  congr 1
  ring

theorem unit_odds_ratio (intercept slope x : ℝ) :
    odds (fittedProbability intercept slope (x + 1)) /
      odds (fittedProbability intercept slope x) = Real.exp slope := by
  rw [odds_ratio_change, mul_one]

theorem odds_ratio_null (slope : ℝ) : Real.exp slope = 1 ↔ slope = 0 := by
  rw [← Real.exp_zero, Real.exp_injective.eq_iff]

/-- Binary predictor model parametrized by the two group probabilities. -/
theorem indicator_fit {p₀ p₁ : ℝ} (h₀ : 0 < p₀) (h₀' : p₀ < 1)
    (h₁ : 0 < p₁) (h₁' : p₁ < 1) :
    fittedProbability (logit p₀) (logit p₁ - logit p₀) 0 = p₀ ∧
      fittedProbability (logit p₀) (logit p₁ - logit p₀) 1 = p₁ := by
  simp [fittedProbability, sigmoid_logit h₀ h₀', sigmoid_logit h₁ h₁']

open scoped BigOperators in
def linearPredictor {J : Type*} [Fintype J] (intercept : ℝ) (coef x : J → ℝ) : ℝ :=
  intercept + ∑ j, coef j * x j

open scoped BigOperators in
theorem adjusted_odds_ratio {J : Type*} [Fintype J] [DecidableEq J]
    (intercept : ℝ) (coef x : J → ℝ) (j : J) (d : ℝ) :
    odds (sigmoid (linearPredictor intercept coef (Function.update x j (x j + d)))) /
      odds (sigmoid (linearPredictor intercept coef x)) = Real.exp (coef j * d) := by
  simp only [odds_sigmoid, ← Real.exp_sub, linearPredictor, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
    ring
  · intro i _ hi
    simp [Function.update_of_ne hi]
  · simp

/-- Exponentiating the endpoints preserves membership of the transformed slope. -/
theorem odds_interval_iff (slope estimate se critical : ℝ) :
    Real.exp slope ∈ Set.Icc (Real.exp (estimate - critical * se))
      (Real.exp (estimate + critical * se)) ↔
    slope ∈ Set.Icc (estimate - critical * se) (estimate + critical * se) := by
  simp only [Set.mem_Icc, Real.exp_le_exp]

def waldZ (estimate se : ℝ) : ℝ := estimate / se

def waldChiSquare (estimate se : ℝ) : ℝ := estimate ^ 2 / se ^ 2

theorem waldChiSquare_eq_z_sq (estimate se : ℝ) :
    waldChiSquare estimate se = waldZ estimate se ^ 2 := by
  simp [waldChiSquare, waldZ, div_pow]

/-- Bernoulli negative log likelihood in terms of a linear predictor. -/
def negLogLikelihood (y z : ℝ) : ℝ := Real.log (1 + Real.exp z) - y * z

theorem negLogLikelihood_derivative (y z : ℝ) :
    HasDerivAt (negLogLikelihood y) (sigmoid z - y) z := by
  have h := (Real.hasDerivAt_exp z).const_add 1
  have hl := h.log (show 1 + Real.exp z ≠ 0 by positivity)
  simpa [negLogLikelihood, sigmoid] using hl.sub ((hasDerivAt_id z).const_mul y)

/-- Example 14.2, computed from the unrounded counts. -/
theorem binge_drinking_odds : odds (3140 / 13819) = 3140 / 10679 := by
  norm_num [odds]

/-- Example 14.4, exact odds ratio from the two groups' counts. -/
theorem binge_drinking_odds_ratio :
    odds (1392 / 5348) / odds (1748 / 8471) = 584901 / 432193 := by
  norm_num [odds]

/-- Example 14.6 uses a different dataset; use the displayed estimate,
standard error and critical value to compute the unrounded endpoints. -/
theorem slope_interval_example :
    (3616 / 10000 : ℝ) - (196 / 100) * (388 / 10000) = 17847 / 62500 ∧
    (3616 / 10000 : ℝ) + (196 / 100) * (388 / 10000) = 27353 / 62500 := by
  norm_num

end
end Moore.Statistics.Chapter14
