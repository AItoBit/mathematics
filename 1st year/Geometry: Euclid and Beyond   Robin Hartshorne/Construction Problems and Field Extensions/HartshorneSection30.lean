import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Hartshorne §30 — Constructions with compass and marked ruler

Algebraic consequences of the incidence and length equations in §30.2–30.3.
-/

namespace Hartshorne.Section30

theorem cube_root_from_neusis (a b x y : ℝ)
    (ha : 0 < a) (hy : 0 < y)
    (hMenelaus : x * y = 2 * a * b)
    (hPower : y * (y + a) = x * (x + 2 * b)) :
    y ^ 3 = 4 * a * b ^ 2 := by
  have h : (y ^ 3 - 4 * a * b ^ 2) * (y + a) = 0 := by
    linear_combination y ^ 2 * hPower + (x * y + 2 * a * b + 2 * b * y) * hMenelaus
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))

theorem normalize_cube_root (a b y s : ℝ) (hs : s ≠ 0)
    (hy : y ^ 3 = 4 * a * b ^ 2) (hscale : s ^ 3 = 4 * b ^ 2) :
    (y / s) ^ 3 = a := by
  rw [div_pow, div_eq_iff (pow_ne_zero _ hs), hy, hscale]
  ring

/-- The conchoid equation after intersecting the locus with the line x = c*t + e.
The point on the first line has height b, and the marked distance is d. -/
theorem conchoid_quartic (b c d e t : ℝ) (ht : t ≠ 0)
    (h : (c * t + e - b * (c * t + e) / t) ^ 2 + (t - b) ^ 2 = d ^ 2) :
    (c ^ 2 + 1) * t ^ 4 + (2 * c * e - 2 * b * (c ^ 2 + 1)) * t ^ 3 +
      (e ^ 2 - 4 * b * c * e + b ^ 2 * (c ^ 2 + 1) - d ^ 2) * t ^ 2 +
      (2 * b ^ 2 * c * e - 2 * b * e ^ 2) * t + b ^ 2 * e ^ 2 = 0 := by
  have h' : (t * (c * t + e) - b * (c * t + e)) ^ 2 + (t * (t - b)) ^ 2 =
      t ^ 2 * d ^ 2 := by
    have hx : t * (c * t + e - b * (c * t + e) / t) =
        t * (c * t + e) - b * (c * t + e) := by
      field_simp
    rw [← hx, mul_pow, mul_pow, ← mul_add, h]
  linear_combination h'

end Hartshorne.Section30
