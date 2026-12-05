import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §13 — The Real Cartesian Plane
Squared chord lengths and real geometric means in Cartesian coordinates.
-/
namespace Hartshorne.Fields.Section13

/-- The squared distance between points on the unit circle is twice
one minus their dot product. -/
theorem chord_squared (a b c d : ℝ) (hp : a^2+b^2 = 1) (hq : c^2+d^2 = 1) :
    (a-c)^2+(b-d)^2 = 2-2*(a*c+b*d) := by
  nlinarith only [hp,hq]

/-- The altitude construction underlying Exercise 13.1. For hypotenuse
pieces 1 and r, the circle with diameter from -1 to r meets the vertical
axis at height √r. This certifies each of the listed radicands. -/
theorem exercise01_geometric_mean (r : ℝ) (hr : 0 < r) :
    ∃ h : ℝ, 0 < h ∧ h^2 = r ∧ ((r-1)/2)^2+h^2 = ((r+1)/2)^2 := by
  have h := Real.sq_sqrt hr.le
  exact ⟨Real.sqrt r, Real.sqrt_pos.2 hr, h, by nlinarith only [h]⟩

/-- Proposition 13.5: substitution of the adjacent-vertex dot product
in the unit-circle chord formula gives the squared pentagon side. -/
theorem pentagon_side_squared (a b c d : ℝ)
    (hp : a^2+b^2 = 1) (hq : c^2+d^2 = 1)
    (hcos : a*c+b*d = (Real.sqrt 5-1)/4) :
    (a-c)^2+(b-d)^2 = (10-2*Real.sqrt 5)/4 := by
  rw [chord_squared a b c d hp hq, hcos]
  ring

end Hartshorne.Fields.Section13
