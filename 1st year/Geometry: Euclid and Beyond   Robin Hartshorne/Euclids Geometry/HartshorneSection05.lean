import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §5 — Some Newer Results
Cartesian proofs of the orthocenter formula, Euler line, and selected exercises.
-/
namespace Hartshorne.Euclid.Section05

abbrev Point := ℝ × ℝ

def sqLength (p : Point) : ℝ := p.1^2+p.2^2

/-- With the circumcenter at the origin, H=A+B+C lies on the altitude
from A. Permuting A,B,C gives the other two altitudes. -/
theorem orthocenter_altitude (a b c : Point) (h : sqLength b = sqLength c) :
    (a.1+b.1+c.1-a.1)*(b.1-c.1)+(a.2+b.2+c.2-a.2)*(b.2-c.2) = 0 := by
  unfold sqLength at h
  nlinarith only [h]

/-- Proposition 5.7. In coordinates centered at O, H=3G. -/
theorem euler_line (a b c : Point) :
    (3*((a.1+b.1+c.1)/3), 3*((a.2+b.2+c.2)/3)) =
      (a.1+b.1+c.1, a.2+b.2+c.2) := by
  congr 1 <;> ring

/-- Exercise 5.5 (Varignon). The opposite midpoints have equal pairwise sums. -/
theorem varignon (a b c d : Point) :
    ((a.1+b.1)/2+(c.1+d.1)/2, (a.2+b.2)/2+(c.2+d.2)/2) =
      ((b.1+c.1)/2+(d.1+a.1)/2, (b.2+c.2)/2+(d.2+a.2)/2) := by
  congr 1 <;> ring

/-- Exercise 5.6, the side-midpoint part of the nine-point circle:
subtracting H/2 from the midpoint of BC gives -A/2. -/
theorem nine_point_side_midpoint (a b c : Point) :
    ((b.1+c.1)/2-(a.1+b.1+c.1)/2)^2 +
      ((b.2+c.2)/2-(a.2+b.2+c.2)/2)^2 = sqLength a/4 := by
  unfold sqLength
  ring

/-- Exercise 5.9. The algebraic form of Thales's theorem and its converse.
The angle is defined geometrically when C differs from the two endpoints. -/
theorem diameter_circle_iff_right (ax ay bx by_ cx cy : ℝ) :
    (cx-(ax+bx)/2)^2+(cy-(ay+by_)/2)^2 = ((ax-bx)^2+(ay-by_)^2)/4 ↔
      (ax-cx)*(bx-cx)+(ay-cy)*(by_-cy) = 0 := by
  constructor <;> intro h <;> nlinarith only [h]

end Hartshorne.Euclid.Section05
