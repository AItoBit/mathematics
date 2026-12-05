import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §24 — Dissection
Area certificates for dissection diagrams and an area obstruction.
The identities concern area, rather than the combinatorics of every cut.
-/
namespace Hartshorne.Area.Section24

/-- Rearrangement proof of the Pythagorean identity: the outer square
has side a+b and the four congruent right triangles each have area ab/2.
Here s is the squared side length of the central square. -/
theorem pythagorean_area_balance (a b s : ℝ)
    (h : (a+b)^2 = 4*(a*b/2)+s) :
    s = a^2+b^2 := by
  nlinarith only [h]

/-- Compare the two residual areas of the classical rearrangement. -/
theorem pythagorean_rearrangement (a b : ℝ) :
    (a+b)^2 - 4*(a*b/2) = a^2+b^2 := by ring

/-- Exercise 24.5. The rectangle exceeds the square by one unit of area.
In particular equal-area pieces cannot reassemble into both figures. -/
theorem exercise05_area_obstruction : (13:ℕ)*34 = 21^2+1 ∧ 21^2 ≠ 13*34 := by
  decide

end Hartshorne.Area.Section24
