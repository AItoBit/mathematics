import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §9 — Congruence of Angles
Real angle measures and Cartesian side-angle-side certificates.
-/
namespace Hartshorne.Hilbert.Section09

/-- Exercise 9.1. Equal total angles and equal first parts leave equal complements. -/
theorem exercise01_difference (a b c d : ℝ) (h : a+b = c+d) (h' : a = c) :
    b = d := by linarith

/-- Equal angles have congruent supplements, in radians. -/
theorem congruent_supplements (a b : ℝ) (h : a = b) :
    Real.pi-a = Real.pi-b := by rw [h]

/-- In the Cartesian plane, the third side determined by two side
lengths and their included angle obeys the cosine rule. -/
theorem cosine_rule (r s a : ℝ) :
    (r-s*Real.cos a)^2+(s*Real.sin a)^2 = r^2+s^2-2*r*s*Real.cos a := by
  linear_combination s^2 * Real.sin_sq_add_cos_sq a

/-- The equal-third-side conclusion of SAS in normalized coordinates. -/
theorem sas_third_side (r s a b : ℝ) (h : a = b) :
    (r-s*Real.cos a)^2+(s*Real.sin a)^2 =
      (r-s*Real.cos b)^2+(s*Real.sin b)^2 := by rw [h]

end Hartshorne.Hilbert.Section09
