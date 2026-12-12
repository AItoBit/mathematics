import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 1

The phase-space formulations of the oscillators in §1.2, and a derived
energy identity for the pendulum. The chapter has no numbered exercises.
-/

namespace Strogatz.Chapter01

/-- The first-order system for the damped oscillator. The mass has already
been divided out of the acceleration coefficients. -/
theorem damped_oscillator_phase_space {x : ℝ → ℝ} {t damping stiffness : ℝ}
    (hx : DifferentiableAt ℝ x t)
    (ha : HasDerivAt (deriv x) (-damping * deriv x t - stiffness * x t) t) :
    HasDerivAt (fun s ↦ (x s, deriv x s))
      (deriv x t, -damping * deriv x t - stiffness * x t) t :=
  hx.hasDerivAt.prodMk ha

/-- Adding a clock coordinate makes the forced oscillator autonomous. -/
theorem forced_oscillator_phase_space {x : ℝ → ℝ} {t m b k F : ℝ}
    (hx : DifferentiableAt ℝ x t)
    (ha : HasDerivAt (deriv x) ((-k * x t - b * deriv x t + F * Real.cos t) / m) t) :
    HasDerivAt (fun s ↦ (x s, deriv x s, s))
      (deriv x t, (-k * x t - b * deriv x t + F * Real.cos t) / m, 1) t :=
  hx.hasDerivAt.prodMk (ha.prodMk (hasDerivAt_id t))

/-- Pendulum equations in angle and angular velocity. -/
theorem pendulum_phase_space {x v : ℝ → ℝ} {t q : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (-q * Real.sin (x t)) t) :
    HasDerivAt (fun s ↦ (x s, v s)) (v t, -q * Real.sin (x t)) t :=
  hx.prodMk hv

/-- The pendulum vector field fails additivity for a nonzero gravity-to-length ratio. -/
theorem pendulum_not_additive {q : ℝ} (hq : q ≠ 0) :
    ¬ ∀ u w : ℝ × ℝ,
      ((u + w).2, -q * Real.sin (u + w).1) =
        ((u.2, -q * Real.sin u.1) : ℝ × ℝ) + (w.2, -q * Real.sin w.1) := by
  intro h
  have he := congrArg Prod.snd (h (Real.pi / 2, 0) (Real.pi / 2, 0))
  change -q * Real.sin (Real.pi / 2 + Real.pi / 2) =
    -q * Real.sin (Real.pi / 2) + -q * Real.sin (Real.pi / 2) at he
  rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring,
    Real.sin_pi, Real.sin_pi_div_two] at he
  exact hq (by linarith)

/-- The energy discussed in §1.2 has zero derivative along a pendulum trajectory. -/
theorem pendulum_energy_derivative {x v : ℝ → ℝ} {t q : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (-q * Real.sin (x t)) t) :
    HasDerivAt (fun s ↦ (v s) ^ 2 / 2 + q * (1 - Real.cos (x s))) 0 t := by
  have hcos := (Real.hasDerivAt_cos (x t)).comp t hx
  convert ((hv.pow 2).div_const 2).add
    (((hasDerivAt_const t (1 : ℝ)).sub hcos).const_mul q) using 1
  norm_num; ring

/-- The population-growth example in §1.3, with its initial value. -/
theorem exponential_growth (r x₀ : ℝ) :
    (fun t : ℝ ↦ x₀ * Real.exp (r * t)) 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ x₀ * Real.exp (r * s))
        (r * (x₀ * Real.exp (r * t))) t := by
  refine ⟨by simp, fun t ↦ ?_⟩
  have h := (Real.hasDerivAt_exp (r * t)).comp t ((hasDerivAt_id t).const_mul r)
  convert h.const_mul x₀ using 1
  ring

end Strogatz.Chapter01
