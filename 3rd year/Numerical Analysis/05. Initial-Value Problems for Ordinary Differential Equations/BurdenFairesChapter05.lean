import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BurdenFaires.Chapter05

/-- Exercise 5.1.1(d), the displayed solution and its initial value. -/
theorem quartic_ivp_solution :
    (1 + (0 : ℝ) ^ 4 = 1) ∧
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 + s ^ 4)
        (4 * t ^ 3 * (1 + t ^ 4) / (1 + t ^ 4)) t := by
  refine ⟨by norm_num, ?_⟩
  intro t
  have h : 0 < 1 + t ^ 4 := by positivity
  rw [mul_div_cancel_right₀ _ h.ne']
  simpa using ((hasDerivAt_id t).pow 4).const_add (1 : ℝ)

def euler {K : Type*} [Field K] (f : K → K → K) (t y h : K) : K :=
  y + h * f t y

def heun {K : Type*} [Field K] (f : K → K → K) (t y h : K) : K :=
  y + h * (f t y + f (t + h) (euler f t y h)) / 2

def exampleRhs (t y : ℚ) : ℚ := 1 + (t - y) ^ 2

theorem euler_table_example :
    euler exampleRhs 2 1 (1 / 2) = 2 ∧
      euler exampleRhs (5 / 2) (euler exampleRhs 2 1 (1 / 2)) (1 / 2) = 21 / 8 := by
  norm_num [euler, exampleRhs]

theorem modified_euler_table_example :
    heun exampleRhs 2 1 (1 / 2) = 29 / 16 ∧
      heun exampleRhs (5 / 2) (heun exampleRhs 2 1 (1 / 2)) (1 / 2) = 2602097 / 1048576 := by
  norm_num [heun, euler, exampleRhs]

def rk4 {K : Type*} [Field K] (f : K → K → K) (t y h : K) : K :=
  let k₁ := h * f t y
  let k₂ := h * f (t + h / 2) (y + k₁ / 2)
  let k₃ := h * f (t + h / 2) (y + k₂ / 2)
  let k₄ := h * f (t + h) (y + k₃)
  y + (k₁ + 2 * k₂ + 2 * k₃ + k₄) / 6

/-- The RK4 amplification polynomial on the linear test equation. -/
theorem rk4_linear_test (lam t y h : ℂ) :
    rk4 (fun _ w => lam * w) t y h =
      y * (1 + h * lam + (h * lam)^2 / 2 + (h * lam)^3 / 6 + (h * lam)^4 / 24) := by
  unfold rk4
  ring

def adamsBashforthFour {K : Type*} [Field K] (f₀ f₁ f₂ f₃ : K) : K :=
  (55 * f₀ - 59 * f₁ + 37 * f₂ - 9 * f₃) / 24

/-- Moments of the four-step Adams–Bashforth weights at offsets 0,-1,-2,-3. -/
theorem adams_bashforth_moments :
    adamsBashforthFour (1 : ℚ) 1 1 1 = 1 ∧
    adamsBashforthFour (0 : ℚ) (-1) (-2) (-3) = 1 / 2 ∧
    adamsBashforthFour (0 : ℚ) 1 4 9 = 1 / 3 ∧
    adamsBashforthFour (0 : ℚ) (-1) (-8) (-27) = 1 / 4 := by
  norm_num [adamsBashforthFour]

/-- Exercise 5.10.1, one-step perturbation estimate. -/
theorem euler_step_perturbation (f : ℝ → ℝ → ℝ) (t u v h L : ℝ)
    (hh : 0 ≤ h) (hf : |f t u - f t v| ≤ L * |u - v|) :
    |euler f t u h - euler f t v h| ≤ (1 + h * L) * |u - v| := by
  rw [show euler f t u h - euler f t v h = (u - v) + h * (f t u - f t v) by unfold euler; ring]
  calc
    _ ≤ |u - v| + |h * (f t u - f t v)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hh]
      nlinarith [mul_le_mul_of_nonneg_left hf hh]

theorem perturbation_iterated (u v : ℕ → ℝ) (factor : ℝ) (hf : 0 ≤ factor)
    (hstep : ∀ n, |u (n + 1) - v (n + 1)| ≤ factor * |u n - v n|) (n : ℕ) :
    |u n - v n| ≤ factor ^ n * |u 0 - v 0| := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ _ := hstep n
      _ ≤ factor * (factor ^ n * |u 0 - v 0|) := mul_le_mul_of_nonneg_left ih hf
      _ = _ := by rw [pow_succ]; ring

/-- Exercise 5.11.15(a), absolute stability in the open left half-plane. -/
theorem trapezoidal_stable (z : ℂ) (hz : z.re < 0) : ‖(2 + z) / (2 - z)‖ < 1 := by
  have hs : ‖2 + z‖ ^ 2 < ‖2 - z‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hn : ‖2 + z‖ < ‖2 - z‖ := by
    by_contra! h
    exact (not_le_of_gt hs) (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [Complex.norm_div]
  exact (div_lt_one ((norm_nonneg _).trans_lt hn)).2 hn

/-- Exercise 5.11.15(b), absolute stability of backward Euler. -/
theorem backward_euler_stable (z : ℂ) (hz : z.re < 0) : ‖1 / (1 - z)‖ < 1 := by
  have hs : (1 : ℝ) < ‖1 - z‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hn : (1 : ℝ) < ‖1 - z‖ := by
    by_contra! h
    have hm := pow_le_pow_left₀ (norm_nonneg (1 - z)) h 2
    rw [one_pow] at hm
    exact (not_le_of_gt hs) hm
  have hone : ‖(1 : ℂ)‖ = 1 := by simp [Complex.norm_def, Complex.normSq_apply]
  rw [Complex.norm_div, hone]
  exact (div_lt_one (zero_lt_one.trans hn)).2 hn

def midpointStep {K : Type*} [Field K] (f : K → K → K) (t y h : K) : K :=
  y + h * f (t + h / 2) (y + h * f t y / 2)

/-- Exercise 5.4.27 is an instance of agreement on affine right-hand sides. -/
theorem heun_eq_midpoint_affine (a b c t y h : ℝ) :
    heun (fun t y => a * t + b * y + c) t y h =
      midpointStep (fun t y => a * t + b * y + c) t y h := by
  unfold heun midpointStep euler
  ring

theorem rk4_table_first_step :
    rk4 exampleRhs 2 1 (1 / 2) = 1476386977 / 805306368 := by
  norm_num [rk4, exampleRhs]

end BurdenFaires.Chapter05
