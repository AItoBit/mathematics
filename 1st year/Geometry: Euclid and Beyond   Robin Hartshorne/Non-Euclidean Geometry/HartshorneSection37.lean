import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Hartshorne §37 — Circular inversion

Radial inversion for the circle of radius r centered at the origin.
-/

namespace Hartshorne.Section37

noncomputable def invertRadius (r d : ℝ) : ℝ := r ^ 2 / d

theorem radius_product (r d : ℝ) (hd : d ≠ 0) :
    d * invertRadius r d = r ^ 2 := by
  unfold invertRadius
  field_simp

theorem invertRadius_involutive (r d : ℝ) (hr : r ≠ 0) (hd : d ≠ 0) :
    invertRadius r (invertRadius r d) = d := by
  unfold invertRadius
  field_simp

theorem invertRadius_boundary (r : ℝ) (hr : r ≠ 0) :
    invertRadius r r = r := by
  unfold invertRadius
  field_simp

theorem invertRadius_exchanges_inside_outside (r d : ℝ) (hd : 0 < d) (h : d < r) :
    r < invertRadius r d := by
  apply (lt_div_iff₀ hd).mpr
  simpa [pow_two] using mul_lt_mul_of_pos_left h (lt_trans hd h)

end Hartshorne.Section37
