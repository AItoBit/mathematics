import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! # Hartshorne §42 — Hyperbolic trigonometry

A coordinate certificate for the hyperbolic cosine law in the hyperboloid model.
The model distance is represented here by its hyperbolic cosine.
-/

namespace Hartshorne.Section42

abbrev Coordinates := ℝ × ℝ × ℝ

def lorentz (p q : Coordinates) : ℝ :=
  p.1 * q.1 - p.2.1 * q.2.1 - p.2.2 * q.2.2

noncomputable def radial (r θ : ℝ) : Coordinates :=
  (Real.cosh r, Real.sinh r * Real.cos θ, Real.sinh r * Real.sin θ)

theorem radial_unit (r θ : ℝ) : lorentz (radial r θ) (radial r θ) = 1 := by
  unfold lorentz radial
  simp only
  have ht := Real.sin_sq_add_cos_sq θ
  have hh := Real.cosh_sq_sub_sinh_sq r
  linear_combination hh - Real.sinh r ^ 2 * ht

theorem cosine_law (a b θ : ℝ) :
    lorentz (radial a 0) (radial b θ) =
      Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos θ := by
  simp [lorentz, radial, mul_assoc]

theorem right_triangle (a b : ℝ) :
    lorentz (radial a 0) (radial b (Real.pi / 2)) =
      Real.cosh a * Real.cosh b := by
  rw [cosine_law, Real.cos_pi_div_two, mul_zero, sub_zero]

/-- The sine and cosine identities in the half-angle parametrization of §42.1. -/
theorem half_angle_coordinates_unit (t : ℝ) :
    (2 * t / (1 + t ^ 2)) ^ 2 + ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 = 1 := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

end Hartshorne.Section42
