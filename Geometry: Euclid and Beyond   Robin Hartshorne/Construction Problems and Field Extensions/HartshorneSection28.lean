import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Hartshorne §28 — Three famous problems

Algebraic equations for angle trisection, cube duplication, and circle squaring.
-/

namespace Hartshorne.Section28

theorem trisection_cubic (θ : ℝ) :
    (2 * Real.cos (θ / 3)) ^ 3 - 3 * (2 * Real.cos (θ / 3)) = 2 * Real.cos θ := by
  have h := Real.cos_three_mul (θ / 3)
  rw [show 3 * (θ / 3) = θ by ring] at h
  linarith only [h]

theorem twenty_degree_cubic :
    (2 * Real.cos (Real.pi / 9)) ^ 3 - 3 * (2 * Real.cos (Real.pi / 9)) - 1 = 0 := by
  have h := trisection_cubic (Real.pi / 3)
  rw [show Real.pi / 3 / 3 = Real.pi / 9 by ring, Real.cos_pi_div_three] at h
  linarith only [h]

theorem double_cube_iff (edge newEdge : ℝ) (h : edge ≠ 0) :
    newEdge ^ 3 = 2 * edge ^ 3 ↔ (newEdge / edge) ^ 3 = 2 := by
  rw [div_pow, div_eq_iff (pow_ne_zero _ h)]

theorem square_circle_iff (radius side : ℝ) (h : radius ≠ 0) :
    side ^ 2 = Real.pi * radius ^ 2 ↔ (side / radius) ^ 2 = Real.pi := by
  rw [div_pow, div_eq_iff (pow_ne_zero _ h)]

end Hartshorne.Section28
