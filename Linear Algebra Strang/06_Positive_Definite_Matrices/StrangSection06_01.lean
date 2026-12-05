import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp

/-! # Strang §6.1 — Minima, Maxima, and Saddle Points
Fourth edition. Quadratic forms and selected exercises.
-/
namespace Strang.Section06_01

/-- Exercise 1. The two indicated directions have opposite signs for every
nonzero parameter, so both signs occur arbitrarily near the origin. -/
theorem exercise01 (t : ℝ) (ht : t ≠ 0) :
    0 < t^2 + 4*t*0 + 2*0^2 ∧ (-2*t)^2 + 4*(-2*t)*t + 2*t^2 < 0 := by
  have h := sq_pos_of_ne_zero ht
  constructor <;> nlinarith

theorem exercise01_completed_square (x y : ℝ) :
    x^2 + 4*x*y + 2*y^2 = (x+2*y)^2 - 2*y^2 := by
  ring

/-- Exercise 2(b). The quadratic form is semidefinite and vanishes on x=y. -/
theorem exercise02b (x y : ℝ) :
    0 ≤ x^2-2*x*y+y^2 ∧ (x^2-2*x*y+y^2 = 0 ↔ x = y) := by
  have h : x^2-2*x*y+y^2 = (x-y)^2 := by ring
  rw [h]
  exact ⟨sq_nonneg _, by rw [sq_eq_zero_iff, sub_eq_zero]⟩

/-- Exercise 2(d). The negative of this form is a sum of two squares. -/
theorem exercise02d (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    -x^2 + 4*x*y - 8*y^2 < 0 := by
  have he : -x^2+4*x*y-8*y^2 = -((x-2*y)^2+4*y^2) := by ring
  rw [he]
  by_cases hy : y = 0
  · have hx := h.resolve_right (fun h' => h' hy)
    simp [hy, sq_pos_of_ne_zero hx]
  · nlinarith [sq_nonneg (x-2*y), sq_pos_of_ne_zero hy]

/-- Exercise 5(c). The energy is minimized at y=1/(9-b²), x=-by. -/
theorem exercise05c (b x y : ℝ) (h : b^2 < 9) :
    (x^2+2*b*x*y+9*y^2)/2-y =
      (x+b*y)^2/2 + (9-b^2)/2*(y-1/(9-b^2))^2 - 1/(2*(9-b^2)) := by
  have hn : (9:ℝ)-b^2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  field_simp
  ring

/-- Exercise 5(d). At b=3 the path x=-3y has energy -y. -/
theorem exercise05d (y : ℝ) :
    ((-3*y)^2 + 2*3*(-3*y)*y + 9*y^2)/2-y = -y := by
  ring

end Strang.Section06_01
