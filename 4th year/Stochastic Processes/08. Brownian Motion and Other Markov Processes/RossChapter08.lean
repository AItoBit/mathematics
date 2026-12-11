import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Ross.Chapter08

/-- Normalization of the Brownian transition density for a positive time. -/
theorem transition_density_mass (x : ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    (∫ y, gaussianPDFReal x t y) = 1 :=
  integral_gaussianPDFReal_eq_one x ht

/-- Problem 8.2: Brownian scaling on the one-dimensional distribution. -/
theorem scaled_marginal (a : ℝ) (ha : 0 < a) (t : ℝ≥0) :
    (gaussianReal 0 ((Real.toNNReal (a ^ 2)) * t)).map (fun y => a⁻¹ * y) =
      gaussianReal 0 t := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_injective
    change (a⁻¹) ^ 2 * ((↑(Real.toNNReal (a ^ 2)) : ℝ) * (t : ℝ)) = t
    rw [Real.coe_toNNReal _ (sq_nonneg a)]
    field_simp

/-- Problem 8.1(a), the variance of t B(1/t). -/
theorem inverted_marginal (t : ℝ≥0) (ht : t ≠ 0) :
    (gaussianReal 0 t⁻¹).map (fun y => (t : ℝ) * y) = gaussianReal 0 t := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_injective
    change (t : ℝ) ^ 2 * (t : ℝ)⁻¹ = t
    field_simp [show (t : ℝ) ≠ 0 by exact_mod_cast ht]; ring

/-- Problem 8.1(b), covariance of the time-inverted process. -/
theorem time_inversion_covariance (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    s * t * min s⁻¹ t⁻¹ = min s t := by
  rcases le_total s t with h | h
  · rw [min_eq_right (inv_le_inv₀ ht hs |>.2 h), min_eq_left h]
    field_simp
  · rw [min_eq_left (inv_le_inv₀ hs ht |>.2 h), min_eq_right h]
    field_simp

/-- Problem 8.2, covariance under the Brownian scaling. -/
theorem scaling_covariance (a s t : ℝ) (ha : a ≠ 0) :
    min (a ^ 2 * s) (a ^ 2 * t) / a ^ 2 = min s t := by
  rcases le_total s t with h | h
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h (sq_nonneg a)), min_eq_left h]
    field_simp
  · rw [min_eq_right (mul_le_mul_of_nonneg_left h (sq_nonneg a)), min_eq_right h]
    field_simp

/-- The covariance of a Brownian bridge obtained by subtracting t B(1). -/
theorem bridge_covariance (s t : ℝ) (hs : s ≤ 1) (ht : t ≤ 1) :
    min s t - t * min s 1 - s * min 1 t + s * t = min s t - s * t := by
  rw [min_eq_left hs, min_eq_right ht]
  ring

/-- Problem 8.4, the covariance in the bridge-to-motion transformation. -/
theorem bridge_to_motion_covariance (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s + 1) * (t + 1) *
      (min (s / (s + 1)) (t / (t + 1)) - s / (s + 1) * (t / (t + 1))) = min s t := by
  have hs' : 0 < s + 1 := by linarith
  have ht' : 0 < t + 1 := by linarith
  have he (x y : ℝ) (hx : 0 < x + 1) (hy : 0 < y + 1) (h : x ≤ y) :
      x / (x + 1) ≤ y / (y + 1) := by
    apply (div_le_div_iff₀ hx hy).2
    nlinarith
  rcases le_total s t with h | h
  · rw [min_eq_left (he s t hs' ht' h), min_eq_left h]
    field_simp
    ring
  · rw [min_eq_right (he t s ht' hs' h), min_eq_right h]
    field_simp
    ring

/-- Problem 8.5(b), the covariance of the stationary Gaussian transform,
for the time ordering s ≤ t. -/
theorem ou_covariance (a s t : ℝ) (ha : 0 ≤ a) (hst : s ≤ t) :
    Real.exp (-s) * Real.exp (-t) * min (a * Real.exp (2 * s)) (a * Real.exp (2 * t)) =
      a * Real.exp (-(t - s)) := by
  rw [min_eq_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha)]
  rw [show Real.exp (-s) * Real.exp (-t) * (a * Real.exp (2 * s)) =
    a * (Real.exp (-s) * Real.exp (-t) * Real.exp (2 * s)) by ring,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end Ross.Chapter08
