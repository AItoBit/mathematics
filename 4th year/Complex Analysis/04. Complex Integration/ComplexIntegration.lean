import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz

/-! # Ahlfors, Complex Analysis, Chapter 4

Circular contours, Cauchy's estimate, Liouville's theorem, and Schwarz's lemma.
-/

open Complex Metric Set
open scoped Real

namespace Ahlfors.Chapter04

/-- Cauchy's integral formula on a disc with a continuous boundary extension. -/
theorem cauchy_disc {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    (∮ z in C(c, R), f z / (z - w)) = 2 * π * I * f w := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using hf.circleIntegral_sub_inv_smul hw

/-- Cauchy's theorem on a disc for functions differentiable on its closure. -/
theorem circle_integral_zero {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : DifferentiableOn ℂ f (closedBall c R)) :
    (∮ z in C(c, R), f z) = 0 := by
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    hR countable_empty hf.continuousOn
    (fun z hz ↦ hf.differentiableAt (closedBall_mem_nhds_of_mem hz.1))

/-- Section 2.1, Exercise 1. -/
theorem unit_circle_integral_reciprocal :
    (∮ z in C((0 : ℂ), (1 : ℝ)), 1 / z) = 2 * π * I := by
  simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1) one_ne_zero

/-- The circle integral of a Laurent monomial other than the reciprocal term. -/
theorem circle_integral_laurent_monomial {n : ℤ} (hn : n ≠ -1) (c : ℂ) (R : ℝ) :
    (∮ z in C(c, R), (z - c) ^ n) = 0 :=
  circleIntegral.integral_sub_zpow_of_ne hn c c R

/-- The first derivative case of the estimate in Section 2.3, Exercise 3. -/
theorem cauchy_first_derivative_bound {f : ℂ → ℂ} {R M : ℝ} {w : ℂ}
    (hw : ‖w‖ < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hM : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) :
    ‖deriv f w‖ ≤ M / (R - ‖w‖) := by
  have hsub : closedBall w (R - ‖w‖) ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    have hd := mem_closedBall.mp hz
    calc
      ‖z‖ = dist z 0 := (dist_zero_right z).symm
      _ ≤ dist z w + dist w 0 := dist_triangle _ _ _
      _ ≤ R := by rw [dist_zero_right]; linarith
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hw)
    ((hf.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl)
    (fun z hz ↦ hM z (hsub (sphere_subset_closedBall hz)))

theorem liouville {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : Bornology.IsBounded (range f)) : ∃ a, ∀ z, f z = a :=
  hf.exists_const_forall_eq_of_bounded hb

theorem schwarz_disc {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (h0 : f 0 = 0) (hz : ‖z‖ < 1) :
    ‖f z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball_self hf hm h0 hz

end Ahlfors.Chapter04
