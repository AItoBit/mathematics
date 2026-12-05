import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §2 — Ruler and Compass Constructions

Coordinate certificates for intersections of equal circles, the midpoint,
and perpendicular constructions. Theorems certify the constructed points.
-/
namespace Hartshorne.Euclid.Section02

/-- Euclid I.1. The two equal-radius circles on the endpoints of a nonzero
segment meet off the line; either intersection gives an equilateral triangle.
The first endpoint is the origin, and the second is (x,y). -/
theorem equilateral_circle_intersection (x y : ℝ) (h : 0 < x^2+y^2) :
    ∃ u v : ℝ, u^2+v^2 = x^2+y^2 ∧ (u-x)^2+(v-y)^2 = x^2+y^2 ∧
      0 < x*v-y*u := by
  let k := Real.sqrt 3 / 2
  have hk : k^2 = 3/4 := by
    dsimp [k]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hp : 0 < k := div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
  refine ⟨x/2-k*y, y/2+k*x, ?_, ?_, ?_⟩
  · linear_combination (x^2+y^2)*hk
  · linear_combination (x^2+y^2)*hk
  · calc
      x*(y/2+k*x) - y*(x/2-k*y) = k*(x^2+y^2) := by ring
      _ > 0 := mul_pos hp h

/-- Exercise 2.2. The intersection of the perpendicular bisector with
the segment is its unique midpoint (t is the parameter along the segment). -/
theorem midpoint_parameter (x y t : ℝ) (h : 0 < x^2+y^2) :
    (t*x)^2+(t*y)^2 = (t*x-x)^2+(t*y-y)^2 ↔ t = 1/2 := by
  constructor
  · intro he
    have he' : (2*t-1)*(x^2+y^2) = 0 := by linear_combination he
    have ht := (mul_eq_zero.mp he').resolve_right h.ne'
    linarith
  · rintro rfl
    ring

/-- Exercise 2.3. The direction (-y,x) gives a perpendicular through
the prescribed point, and is nonzero when the given line direction is nonzero. -/
theorem perpendicular_direction (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    x*(-y)+y*x = 0 ∧ (-y ≠ 0 ∨ x ≠ 0) := by
  constructor
  · ring
  · rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (neg_ne_zero.mpr h)

end Hartshorne.Euclid.Section02
