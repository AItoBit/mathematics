import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §1 — A First Look at Euclid's Elements

Selected results from *Geometry: Euclid and Beyond*, expressed in Cartesian
coordinates over ℝ. Segment lengths are represented by their squares.
-/
namespace Hartshorne.Euclid.Section01

/-- Euclid I.47 in coordinates: perpendicular legs give the Pythagorean identity. -/
theorem pythagoras (x y u v : ℝ) (h : x*u+y*v = 0) :
    (x-u)^2+(y-v)^2 = (x^2+y^2)+(u^2+v^2) := by
  nlinarith only [h]

/-- Exercise 1.4, the perpendicularity assertion for the diagonals of a rhombus.
Equal squared lengths of consecutive side vectors are sufficient. -/
theorem rhombus_diagonals (x y u v : ℝ) (h : x^2+y^2 = u^2+v^2) :
    (x+u)*(x-u)+(y+v)*(y-v) = 0 := by
  nlinarith only [h]

/-- Exercise 1.5. Adjacent rectangle sides are perpendicular and the diagonals
have equal squared lengths. Their common midpoint has coordinates (A+C)/2. -/
theorem rectangle_diagonals (x y u v : ℝ) (h : x*u+y*v = 0) :
    (x+u)^2+(y+v)^2 = (x-u)^2+(y-v)^2 ∧
      ((x+u)/2,(y+v)/2) = ((u+x)/2,(v+y)/2) := by
  exact ⟨by nlinarith only [h], by rw [add_comm u x, add_comm v y]⟩

/-- Exercise 1.7 (RASS), equality of the unknown leg lengths. -/
theorem rass_remaining_side (a b c l : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : a^2+b^2 = l^2) (h₂ : a^2+c^2 = l^2) : b = c := by
  have h : (b-c)*(b+c) = 0 := by nlinarith only [h₁,h₂]
  rcases mul_eq_zero.mp h with hbc | hbc <;> linarith

end Hartshorne.Euclid.Section01
