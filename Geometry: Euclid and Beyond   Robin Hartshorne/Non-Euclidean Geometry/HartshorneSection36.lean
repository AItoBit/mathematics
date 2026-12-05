import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! # Hartshorne §36 — Non-Euclidean area

Additivity of the area formula proportional to angular defect, under the angle
relations for a vertex-to-side cut.
-/

namespace Hartshorne.Section36

noncomputable def triangleArea (k a b c : ℝ) : ℝ := k * (Real.pi - (a + b + c))

theorem area_add (k a b c α β u v : ℝ)
    (ha : a = α + β) (hstraight : u + v = Real.pi) :
    triangleArea k a b c = triangleArea k α b u + triangleArea k β v c := by
  unfold triangleArea
  linear_combination k * hstraight - k * ha

theorem area_pos (k a b c : ℝ) (hk : 0 < k) (h : a + b + c < Real.pi) :
    0 < triangleArea k a b c :=
  mul_pos hk (sub_pos.mpr h)

end Hartshorne.Section36
