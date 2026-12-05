import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §16 — Congruence of Segments and Angles
Squared segment lengths and the triangle inequality over ordered fields.
-/
namespace Hartshorne.Fields.Section16

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Exercise 16.1. Congruence of added segments on rays, using squared
length without assuming the field contains square roots. -/
theorem exercise01_segments (a b c d t u : K)
    (h : a^2+b^2 = c^2+d^2) (h₁ : (t*a)^2+(t*b)^2 = (u*c)^2+(u*d)^2)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ((1+t)*a)^2+((1+t)*b)^2 = ((1+u)*c)^2+((1+u)*d)^2 := by
  by_cases hz : a^2+b^2 = 0
  · have hz' : c^2+d^2 = 0 := h.symm.trans hz
    calc
      _ = (1+t)^2*(a^2+b^2) := by ring
      _ = (1+u)^2*(c^2+d^2) := by rw [hz,hz']; simp
      _ = _ := by ring
  · have he : (t^2-u^2)*(a^2+b^2) = 0 := by
      linear_combination h₁ - u^2*h
    have ht' : t^2 = u^2 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hz)
    have htu : t = u := le_antisymm ((sq_le_sq₀ ht hu).1 ht'.le) ((sq_le_sq₀ hu ht).1 ht'.ge)
    rw [htu]
    linear_combination (1+u)^2*h

/-- Exercise 16.4. Given the nonnegative lengths (available in a Pythagorean
ordered field), the sum vector has length at most the sum of the lengths. -/
theorem exercise04_triangle (a b c d r s t : K)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : r^2 = a^2+b^2) (h₂ : s^2 = c^2+d^2)
    (h₃ : t^2 = (a+c)^2+(b+d)^2) : t ≤ r+s := by
  have hsq : (a*c+b*d)^2 ≤ (r*s)^2 := by
    rw [mul_pow,h₁,h₂]
    nlinarith only [sq_nonneg (a*d-b*c)]
  have hd : a*c+b*d ≤ r*s := by
    by_cases hp : 0 ≤ a*c+b*d
    · exact (sq_le_sq₀ hp (mul_nonneg hr hs)).1 hsq
    · exact (le_of_not_ge hp).trans (mul_nonneg hr hs)
  apply (sq_le_sq₀ ht (add_nonneg hr hs)).1
  nlinarith only [h₁,h₂,h₃,hd]

end Hartshorne.Fields.Section16
