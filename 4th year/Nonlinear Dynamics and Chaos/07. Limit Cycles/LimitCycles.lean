import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 7: Limit Cycles -/

namespace Strogatz.Chapter07

open Set Filter
open scoped Topology

/-- A differentiable, nonincreasing periodic scalar observable has zero derivative. -/
theorem derivative_zero_of_periodic_of_nonpos {E D : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hperiod : Function.Periodic E T)
    (hderiv : ∀ t, HasDerivAt E (D t) t) (hnonpos : ∀ t, D t ≤ 0) (t : ℝ) :
    D t = 0 := by
  have hanti : Antitone E := antitone_of_deriv_nonpos
    (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ by rw [(hderiv u).deriv]; exact hnonpos u)
  have hbefore : E (t - T) = E t := by
    simpa only [sub_add_cancel] using (hperiod (t - T)).symm
  have heq : E =ᶠ[𝓝 t] fun _ ↦ E t := by
    filter_upwards [Ioo_mem_nhds (show t - T < t by linarith)
      (show t < t + T by linarith)] with u hu
    exact le_antisymm ((hbefore ▸ hanti hu.1.le)) ((hperiod t ▸ hanti hu.2.le))
  exact (hderiv t).unique ((hasDerivAt_const t (E t)).congr_of_eventuallyEq heq)

/-- Section 7.2. Along a gradient trajectory the potential decreases at a rate
equal to the negative sum of the squared velocity components. -/
theorem gradient_potential_derivative {V : ℝ × ℝ → ℝ} {x y : ℝ → ℝ}
    {D : (ℝ × ℝ) →L[ℝ] ℝ} {t gx gy : ℝ}
    (hV : HasFDerivAt V D (x t, y t))
    (hD : ∀ w : ℝ × ℝ, D w = gx * w.1 + gy * w.2)
    (hx : HasDerivAt x (-gx) t) (hy : HasDerivAt y (-gy) t) :
    HasDerivAt (fun u ↦ V (x u, y u)) (-(gx ^ 2 + gy ^ 2)) t := by
  have h := hV.comp_hasDerivAt t (hx.prodMk hy)
  rw [hD] at h
  convert h using 1
  ring

/-- Section 7.2. Every positively periodic gradient trajectory is stationary. -/
theorem gradient_periodic_stationary {V : ℝ × ℝ → ℝ} {x y gx gy : ℝ → ℝ}
    {D : ℝ → ((ℝ × ℝ) →L[ℝ] ℝ)} {T : ℝ}
    (hT : 0 < T) (hpx : Function.Periodic x T) (hpy : Function.Periodic y T)
    (hV : ∀ t, HasFDerivAt V (D t) (x t, y t))
    (hD : ∀ t (w : ℝ × ℝ), D t w = gx t * w.1 + gy t * w.2)
    (hx : ∀ t, HasDerivAt x (-gx t) t) (hy : ∀ t, HasDerivAt y (-gy t) t)
    (t u : ℝ) : (x t, y t) = (x u, y u) := by
  have hz (a : ℝ) := derivative_zero_of_periodic_of_nonpos hT
    (E := fun b ↦ V (x b, y b))
    (fun b ↦ by dsimp; rw [hpx b, hpy b])
    (fun b ↦ gradient_potential_derivative (hV b) (hD b) (hx b) (hy b))
    (fun b ↦ by nlinarith [sq_nonneg (gx b), sq_nonneg (gy b)]) a
  have hg (a : ℝ) : gx a = 0 ∧ gy a = 0 := by
    constructor <;> nlinarith [hz a, sq_nonneg (gx a), sq_nonneg (gy a)]
  apply Prod.ext
  · exact is_const_of_deriv_eq_zero (fun a ↦ (hx a).differentiableAt)
      (fun a ↦ by rw [(hx a).deriv, (hg a).1, neg_zero]) t u
  · exact is_const_of_deriv_eq_zero (fun a ↦ (hy a).differentiableAt)
      (fun a ↦ by rw [(hy a).deriv, (hg a).2, neg_zero]) t u

/-- Exercise 7.2.10. The squared radius decreases strictly away from the origin,
so a positively periodic solution is identically zero. -/
theorem cubic_damping_no_nonzero_periodic {x y : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hpx : Function.Periodic x T) (hpy : Function.Periodic y T)
    (hx : ∀ t, HasDerivAt x (y t - x t ^ 3) t)
    (hy : ∀ t, HasDerivAt y (-x t - y t ^ 3) t) (t : ℝ) : x t = 0 ∧ y t = 0 := by
  have h (a : ℝ) : HasDerivAt (fun u ↦ x u ^ 2 + y u ^ 2)
      (-(2 * (x a ^ 4 + y a ^ 4))) a := by
    convert ((hx a).pow 2).add ((hy a).pow 2) using 1
    norm_num
    ring
  have hx4 : 0 ≤ x t ^ 4 := by positivity
  have hy4 : 0 ≤ y t ^ 4 := by positivity
  have hz := derivative_zero_of_periodic_of_nonpos hT
    (E := fun a ↦ x a ^ 2 + y a ^ 2)
    (fun a ↦ by dsimp; rw [hpx a, hpy a]) h
    (fun a ↦ neg_nonpos.mpr (by positivity)) t
  exact ⟨pow_eq_zero (by linarith : x t ^ 4 = 0), pow_eq_zero (by linarith : y t ^ 4 = 0)⟩

/-- Exercise 7.1.8(b). A nonconstant unit-circle solution with period 2π. -/
theorem circular_oscillator_orbit (a : ℝ) :
    Function.Periodic Real.cos (2 * Real.pi) ∧
    Function.Periodic (fun t ↦ -Real.sin t) (2 * Real.pi) ∧
    (∀ t, HasDerivAt Real.cos (-Real.sin t) t ∧
      HasDerivAt (fun u ↦ -Real.sin u)
        (-Real.cos t - a * (-Real.sin t) * (Real.cos t ^ 2 + (-Real.sin t) ^ 2 - 1)) t) ∧
    Real.cos 0 ≠ Real.cos Real.pi := by
  refine ⟨Real.cos_periodic, fun t ↦ by simp [Real.sin_periodic t], ?_, by norm_num⟩
  intro t
  refine ⟨Real.hasDerivAt_cos t, ?_⟩
  simpa [neg_sq, add_comm (Real.cos t ^ 2), Real.sin_sq_add_cos_sq] using
    (Real.hasDerivAt_sin t).neg

/-- Section 7.5. The Liénard coordinate removes the damping term from
the second equation for the van der Pol oscillator. -/
theorem van_der_pol_lienard (μ : ℝ) {x v : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-x t - μ * (x t ^ 2 - 1) * v t) t) :
    HasDerivAt (fun u ↦ v u + μ * (x u ^ 3 / 3 - x u)) (-x t) t := by
  convert hv.add ((((hx.pow 3).div_const 3).sub hx).const_mul μ) using 1
  norm_num
  ring

/-- Exercise 7.5.1. The cubic nullcline meets the level of the left fold at x=2
on its positive branch. -/
theorem positive_landing_point {x : ℝ} (hx : 0 < x) :
    x ^ 3 / 3 - x = 2 / 3 ↔ x = 2 := by
  constructor
  · intro h
    have hfactor : (x - 2) * (x + 1) ^ 2 = 0 := by
      calc
        (x - 2) * (x + 1) ^ 2 = 3 * (x ^ 3 / 3 - x - 2 / 3) := by ring
        _ = 0 := by rw [h]; ring
    have hne : (x + 1) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hne)
  · rintro rfl
    norm_num

end Strogatz.Chapter07
