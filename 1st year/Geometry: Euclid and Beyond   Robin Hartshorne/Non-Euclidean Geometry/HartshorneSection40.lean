import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Hartshorne §40 — Hyperbolic geometry

The upper-half-plane realization of the two limiting directions through an
off-line point. One geodesic is vertical and the other is a boundary-centered
semicircle through the point and the finite ideal end of the reference line.
-/

namespace Hartshorne.Section40

theorem limiting_semicircle_exists_unique (x y a : ℝ) (hx : x ≠ a) :
    ∃! center : ℝ, (x - center) ^ 2 + y ^ 2 = (a - center) ^ 2 := by
  let center := (x ^ 2 + y ^ 2 - a ^ 2) / (2 * (x - a))
  have hd : 2 * (x - a) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx)
  have hc : center * (2 * (x - a)) = x ^ 2 + y ^ 2 - a ^ 2 :=
    (div_mul_cancel₀ _ hd)
  have he : (x - center) ^ 2 + y ^ 2 = (a - center) ^ 2 := by
    linear_combination -hc
  refine ⟨center, he, fun z hz => ?_⟩
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z - center) * (2 * (x - a)) = 0 by
    linear_combination he - hz)).resolve_right hd

end Hartshorne.Section40
