import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith

/-! # Hartshorne §21 — Introduction of Coordinates

Coordinate certificates for lines, perpendicular projection, and the
finite-slope tangent addition rule. Work takes place in the Cartesian model.
-/
namespace Hartshorne.Segments.Section21

variable {K : Type*} [Field K]

/-- The incidence part of a coordinate description: a nonvertical
linear equation is the graph of its slope-intercept formula. -/
theorem line_as_graph (a b c x y : K) (hb : b ≠ 0) :
    a*x+b*y = c ↔ y = (-a/b)*x+c/b := by
  have he : (-a/b)*x+c/b = (c-a*x)/b := by
    field_simp
    ring
  rw [he,eq_div_iff hb,mul_comm y b,eq_sub_iff_add_eq,add_comm]

/-- Exercise 21.1. For directions (a,b) and (c,d) with finite input
and output slopes, multiplying the rotation directions gives the tangent sum. -/
theorem exercise01_tangent_addition (a b c d : K) (ha : a ≠ 0) (hc : c ≠ 0)
    (h : a*c-b*d ≠ 0) :
    (a*d+b*c)/(a*c-b*d) = (b/a+d/c)/(1-(b/a)*(d/c)) := by
  have h₁ : b/a+d/c = (a*d+b*c)/(a*c) := by
    field_simp
    ring
  have h₂ : 1-(b/a)*(d/c) = (a*c-b*d)/(a*c) := by
    field_simp
  rw [h₁,h₂,div_div_div_cancel_right₀ (mul_ne_zero ha hc)]

/-- Coordinate certificate for the midpoint sought in Exercise 21.4:
it lies halfway on the segment in both coordinates. -/
theorem exercise04_midpoint (a b c d : K) (h : (2:K) ≠ 0) :
    ((a+c)/2-a,(b+d)/2-b) = (c-(a+c)/2,d-(b+d)/2) := by
  congr 1 <;> field_simp <;> ring

/-- Coordinate certificate for Exercise 21.7. For a line through the
origin with direction (a,b), orthogonal projection gives the unique foot. -/
theorem exercise07_perpendicular_foot (a b x y : K) (h : a^2+b^2 ≠ 0) :
    ∃! t : K, a*(x-t*a)+b*(y-t*b) = 0 := by
  let t := (a*x+b*y)/(a^2+b^2)
  have he : t*(a^2+b^2) = a*x+b*y := div_mul_cancel₀ _ h
  refine ⟨t,by linear_combination -he,?_⟩
  intro u hu
  apply (eq_div_iff h).2
  linear_combination -hu

end Hartshorne.Segments.Section21
