import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 2 -/

open scoped Real

namespace Strogatz.Chapter02

/-- Exercise 2.1.1. -/
theorem sine_fixed_points (x : ℝ) :
    Real.sin x = 0 ↔ ∃ k : ℤ, (k : ℝ) * π = x :=
  Real.sin_eq_zero_iff

/-- Exercise 2.1.3(a). -/
theorem sine_acceleration {x : ℝ → ℝ} (h : ∀ t, HasDerivAt x (Real.sin (x t)) t)
    (t : ℝ) : HasDerivAt (deriv x) (Real.cos (x t) * Real.sin (x t)) t := by
  have he : deriv x = fun s ↦ Real.sin (x s) := funext fun s ↦ (h s).deriv
  rw [he]
  exact (Real.hasDerivAt_sin (x t)).comp t (h t)

/-- Equilibria in Exercise 2.2.1. -/
theorem quadratic_fixed_points (x : ℝ) :
    4 * x ^ 2 - 16 = 0 ↔ x = -2 ∨ x = 2 := by
  rw [show 4 * x ^ 2 - 16 = 4 * ((x + 2) * (x - 2)) by ring]
  norm_num [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Logistic fixed points and the signs of their linearizations in Exercise 2.4.1. -/
theorem logistic_linearization :
    (∀ x : ℝ, x * (1 - x) = 0 ↔ x = 0 ∨ x = 1) ∧
      0 < deriv (fun x : ℝ ↦ x * (1 - x)) 0 ∧
      deriv (fun x : ℝ ↦ x * (1 - x)) 1 < 0 := by
  refine ⟨fun x ↦ by rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))], ?_, ?_⟩
  · have h := ((hasDerivAt_id (0 : ℝ)).mul
      ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0))).deriv
    norm_num [id] at h ⊢
    rw [h]
    norm_num
  · have h := ((hasDerivAt_id (1 : ℝ)).mul
      ((hasDerivAt_const 1 (1 : ℝ)).sub (hasDerivAt_id 1))).deriv
    norm_num [id] at h ⊢
    rw [h]
    norm_num

/-- Potential decreases along a gradient flow at the square of its speed. -/
theorem potential_derivative {V f x : ℝ → ℝ} {t : ℝ}
    (hV : HasDerivAt V (-f (x t)) (x t)) (hx : HasDerivAt x (f (x t)) t) :
    HasDerivAt (V ∘ x) (-(f (x t)) ^ 2) t := by
  convert hV.comp t hx using 1
  ring

/-- Exercise 2.8.3(a). -/
theorem decay_exact_solution :
    Real.exp (-(0 : ℝ)) = 1 ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t) ∧
      Real.exp (-(1 : ℝ)) = (Real.exp 1)⁻¹ := by
  refine ⟨by simp, fun t ↦ ?_, Real.exp_neg 1⟩
  simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg

/-- Exercise 2.8.3(b), the Euler approximation for any step size. -/
theorem decay_euler (h : ℝ) (n : ℕ) :
    (fun x : ℝ ↦ x + h * (-x))^[n] 1 = (1 - h) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    ring

end Strogatz.Chapter02
