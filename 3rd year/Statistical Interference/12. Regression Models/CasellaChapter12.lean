import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected results from Casella and Berger, *Statistical Inference*, Chapter 12. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace CasellaBerger.Chapter12

section ErrorsInVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Structural EIV moment identities. The latent predictor and the two
measurement errors are pairwise uncorrelated; no normality is needed. -/
theorem eiv_moments {ξ δ ε : Ω → ℝ} (a b : ℝ)
    (hξ : MemLp ξ 2 P) (hδ : MemLp δ 2 P) (hε : MemLp ε 2 P)
    (hξδ : cov[ξ, δ; P] = 0) (hξε : cov[ξ, ε; P] = 0) (hδε : cov[δ, ε; P] = 0) :
    Var[ξ + δ; P] = Var[ξ; P] + Var[δ; P] ∧
    cov[ξ + δ, fun w ↦ (b * ξ w + ε w) + a; P] = b * Var[ξ; P] := by
  refine ⟨by rw [variance_add hξ hδ, hξδ]; ring, ?_⟩
  have hb := hξ.const_mul b
  change cov[ξ + δ, fun w ↦ ((fun w ↦ b * ξ w) + ε) w + a; P] = _
  rw [covariance_add_const_right ((hb.add hε).integrable (by norm_num))]
  change cov[ξ + δ, (fun w ↦ b * ξ w) + ε; P] = _
  rw [covariance_add_right (hξ.add hδ) hb hε, covariance_add_left hξ hδ hb,
    covariance_add_left hξ hδ hε, covariance_const_mul_right, covariance_const_mul_right,
    covariance_self hξ.aemeasurable, covariance_comm (X := δ) (Y := ξ), hξδ, hξε, hδε]
  ring

/-- The population OLS slope under classical predictor measurement error. -/
theorem eiv_population_slope {ξ δ ε : Ω → ℝ} (a b : ℝ)
    (hξ : MemLp ξ 2 P) (hδ : MemLp δ 2 P) (hε : MemLp ε 2 P)
    (hξδ : cov[ξ, δ; P] = 0) (hξε : cov[ξ, ε; P] = 0) (hδε : cov[δ, ε; P] = 0) :
    cov[ξ + δ, fun w ↦ (b * ξ w + ε w) + a; P] / Var[ξ + δ; P] =
      b * (Var[ξ; P] / (Var[ξ; P] + Var[δ; P])) := by
  obtain ⟨hv, hc⟩ := eiv_moments a b hξ hδ hε hξδ hξε hδε
  rw [hv, hc, mul_div_assoc]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- With positive latent and error variances the attenuation factor lies strictly between 0 and 1. -/
theorem attenuation_factor_bounds {latent noise : ℝ} (hl : 0 < latent) (hn : 0 < noise) :
    0 < latent / (latent + noise) ∧ latent / (latent + noise) < 1 := by
  have hd := add_pos hl hn
  exact ⟨div_pos hl hd, (div_lt_iff₀ hd).2 (by linarith)⟩

end ErrorsInVariables

/-- Projection onto y = a + b x, in the equal-error-scale TLS geometry. -/
noncomputable def tlsAbscissa (x y a b : ℝ) : ℝ := (x + b * (y - a)) / (1 + b^2)

theorem tls_distance_decomposition (x y a b t : ℝ) :
    (x - t)^2 + (y - (a + b * t))^2 =
      (y - (a + b * x))^2 / (1 + b^2) + (1 + b^2) * (t - tlsAbscissa x y a b)^2 := by
  have h : 1 + b^2 ≠ 0 := ne_of_gt (by positivity)
  unfold tlsAbscissa
  field_simp [h]
  ring

theorem tls_projection_minimizes (x y a b t : ℝ) :
    (x - tlsAbscissa x y a b)^2 + (y - (a + b * tlsAbscissa x y a b))^2 ≤
      (x - t)^2 + (y - (a + b * t))^2 := by
  rw [tls_distance_decomposition x y a b (tlsAbscissa x y a b),
    tls_distance_decomposition x y a b t]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

section Logistic

/-- Inverse logit. -/
noncomputable def logistic (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

private theorem logistic_den_pos (t : ℝ) : 0 < 1 + Real.exp t :=
  add_pos zero_lt_one (Real.exp_pos _)

theorem logistic_bounds (t : ℝ) : 0 < logistic t ∧ logistic t < 1 := by
  exact ⟨div_pos (Real.exp_pos _) (logistic_den_pos _),
    (div_lt_iff₀ (logistic_den_pos _)).2 (by linarith)⟩

theorem logistic_complement (t : ℝ) : 1 - logistic t = 1 / (1 + Real.exp t) := by
  unfold logistic
  field_simp [(logistic_den_pos _).ne']
  ring

theorem logistic_odds (t : ℝ) : logistic t / (1 - logistic t) = Real.exp t := by
  rw [logistic_complement]
  unfold logistic
  field_simp [(logistic_den_pos _).ne']

theorem logit_inverse (t : ℝ) : Real.log (logistic t / (1 - logistic t)) = t := by
  rw [logistic_odds, Real.log_exp]

theorem logistic_odds_increment (a b x h : ℝ) :
    (logistic (a + b * (x + h)) / (1 - logistic (a + b * (x + h)))) /
      (logistic (a + b * x) / (1 - logistic (a + b * x))) = Real.exp (b * h) := by
  rw [logistic_odds, logistic_odds, ← Real.exp_sub]
  congr 1
  ring

theorem logistic_hasDerivAt (t : ℝ) : HasDerivAt logistic (logistic t * (1 - logistic t)) t := by
  have hd := (Real.hasDerivAt_exp t).const_add 1
  convert (Real.hasDerivAt_exp t).div hd (logistic_den_pos t).ne' using 1
  · rfl
  · rw [logistic_complement]
    unfold logistic
    field_simp [(logistic_den_pos t).ne']
    ring

theorem logistic_regression_derivative (a b x : ℝ) :
    HasDerivAt (fun t ↦ logistic (a + b * t))
      (b * logistic (a + b * x) * (1 - logistic (a + b * x))) x := by
  have hi : HasDerivAt (fun t : ℝ ↦ a + b * t) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add a
  convert (logistic_hasDerivAt (a + b * x)).comp x hi using 1
  · rfl
  · ring

/-- Grouped binomial log likelihood up to the parameter-independent combinatorial term. -/
noncomputable def logLikelihoodTerm (y n t : ℝ) : ℝ :=
  y * t - n * Real.log (1 + Real.exp t)

theorem grouped_log_likelihood_term (y n t : ℝ) :
    y * Real.log (logistic t) + (n - y) * Real.log (1 - logistic t) =
      logLikelihoodTerm y n t := by
  rw [logistic_complement]
  unfold logistic logLikelihoodTerm
  rw [Real.log_div (Real.exp_ne_zero _) (logistic_den_pos _).ne', Real.log_exp,
    Real.log_div one_ne_zero (logistic_den_pos _).ne', Real.log_one]
  ring

private theorem likelihood_term_derivative (y n t : ℝ) :
    HasDerivAt (logLikelihoodTerm y n) (y - n * logistic t) t := by
  have he := (Real.hasDerivAt_exp t).const_add 1
  have hl := (Real.hasDerivAt_log (logistic_den_pos t).ne').comp t he
  have hi := (hasDerivAt_id t).const_mul y
  convert hi.sub (hl.const_mul n) using 1
  · rfl
  · unfold logistic
    simp only [mul_one, div_eq_mul_inv]
    ring

theorem logistic_intercept_score {I : Type*} [Fintype I] (x y n : I → ℝ) (a b : ℝ) :
    HasDerivAt (fun c ↦ ∑ i, logLikelihoodTerm (y i) (n i) (c + b * x i))
      (∑ i, (y i - n i * logistic (a + b * x i))) a := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa [Function.comp_def] using (likelihood_term_derivative (y i) (n i) (a + b * x i)).comp a
    ((hasDerivAt_id a).add_const (b * x i))

theorem logistic_slope_score {I : Type*} [Fintype I] (x y n : I → ℝ) (a b : ℝ) :
    HasDerivAt (fun d ↦ ∑ i, logLikelihoodTerm (y i) (n i) (a + d * x i))
      (∑ i, (y i - n i * logistic (a + b * x i)) * x i) b := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa [Function.comp_def] using (likelihood_term_derivative (y i) (n i) (a + b * x i)).comp b
    (((hasDerivAt_id b).mul_const (x i)).const_add a)

end Logistic

/-- LAD through the origin is weighted absolute deviation of response-to-predictor ratios. -/
theorem lad_through_origin {I : Type*} [Fintype I] (x y : I → ℝ)
    (hx : ∀ i, x i ≠ 0) (b : ℝ) :
    (∑ i, |y i - b * x i|) = ∑ i, |x i| * |y i / x i - b| := by
  apply sum_congr rfl
  intro i _
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ (hx i), mul_comm (x i) b]

/-- With observations paired below and above a central observation, that
central observation minimizes total absolute deviation. -/
theorem paired_median_minimizes {I : Type*} [Fintype I] (l u : I → ℝ) (m a : ℝ)
    (hl : ∀ i, l i ≤ m) (hu : ∀ i, m ≤ u i) :
    |m - m| + (∑ i, (|l i - m| + |u i - m|)) ≤
      |m - a| + ∑ i, (|l i - a| + |u i - a|) := by
  simp only [sub_self, abs_zero, zero_add]
  refine (sum_le_sum ?_).trans (le_add_of_nonneg_left (abs_nonneg _))
  intro i _
  rw [abs_of_nonpos (sub_nonpos.mpr (hl i)), abs_of_nonneg (sub_nonneg.mpr (hu i))]
  have h₁ := neg_abs_le (l i - a)
  have h₂ := le_abs_self (u i - a)
  linarith

/-- A zero weighted subgradient certifies a through-origin LAD optimum,
with the interval of allowable subgradients retained at a zero residual. -/
theorem lad_minimizes_of_subgradient {I : Type*} [Fintype I] (x y s : I → ℝ)
    (b c : ℝ) (hs : ∀ i, |s i| ≤ 1)
    (he : ∀ i, s i * (y i - b * x i) = |y i - b * x i|)
    (hz : ∑ i, s i * x i = 0) :
    (∑ i, |y i - b * x i|) ≤ ∑ i, |y i - c * x i| := by
  calc
    _ = ∑ i, (s i * (y i - c * x i) + (c - b) * (s i * x i)) :=
      sum_congr rfl fun i _ ↦ by rw [← he i]; ring
    _ = ∑ i, s i * (y i - c * x i) := by
      rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]
    _ ≤ _ := sum_le_sum fun i _ ↦
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs i))

end CasellaBerger.Chapter12
