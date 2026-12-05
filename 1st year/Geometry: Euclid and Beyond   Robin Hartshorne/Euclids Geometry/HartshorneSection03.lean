import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §3 — Euclid's Axiomatic Method

Selected area identities in the real Cartesian model. The determinant gives
signed double area; statements about actual content use its absolute value.
-/
namespace Hartshorne.Euclid.Section03

/-- The rectangle in Exercise 3.4 and a square with the same area. -/
theorem equal_area_square (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ s : ℝ, 0 < s ∧ s^2 = a*b :=
  ⟨Real.sqrt (a*b), Real.sqrt_pos.2 (mul_pos ha hb), Real.sq_sqrt (mul_pos ha hb).le⟩

/-- The equal-content assertion of Euclid I.37 for triangles with common
horizontal base and third vertices on the same parallel line. -/
theorem same_base_same_height (b h x y : ℝ) :
    |b*h-0*x| = |b*h-0*y| := by simp

/-- Exercise 3.9. Place the altitude foot at (0,0) and the hypotenuse
endpoints at (-b,0) and (c,0). Perpendicularity at (0,h) gives the identity. -/
theorem altitude_mean_proportional (b c h : ℝ) :
    (-b)*c+(-h)*(-h) = 0 ↔ h^2 = b*c := by
  constructor <;> intro he <;> nlinarith only [he]

/-- Exercise 3.11. The vector joining the two side midpoints equals one
half of the third side vector. -/
theorem midpoint_parallel (ax ay bx by_ cx cy : ℝ) :
    ((ax+cx)/2-(ax+bx)/2, (ay+cy)/2-(ay+by_)/2) =
      ((cx-bx)/2, (cy-by_)/2) := by
  congr 1 <;> ring

end Hartshorne.Euclid.Section03
