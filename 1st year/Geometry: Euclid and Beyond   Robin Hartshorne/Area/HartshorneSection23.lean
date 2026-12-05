import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §23 — Measure of Area Functions
Determinant area, additivity under a triangle split, and square normalization.
-/
namespace Hartshorne.Area.Section23

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def signedArea (a b c : K × K) : K :=
  ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1))/2

/-- Splitting a side at affine parameter t gives the two signed-area terms. -/
theorem split_triangle (a b c : K × K) (t : K) :
    let d := ((1-t)*b.1+t*c.1,(1-t)*b.2+t*c.2)
    signedArea a b d = t*signedArea a b c ∧
      signedArea a d c = (1-t)*signedArea a b c := by
  dsimp [signedArea]
  constructor <;> ring

/-- For an internal split the absolute areas are genuinely additive. -/
theorem split_triangle_abs (a b c : K × K) (t : K) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    let d := ((1-t)*b.1+t*c.1,(1-t)*b.2+t*c.2)
    |signedArea a b d| + |signedArea a d c| = |signedArea a b c| := by
  dsimp only
  obtain ⟨hl,hr⟩ := split_triangle a b c t
  rw [hl,hr,abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_nonneg (sub_nonneg.mpr h₁)]
  ring

/-- Exercise 23.2. Equal areas of squares give equal nonnegative side lengths. -/
theorem exercise02_square (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 = b^2) :
    a = b :=
  le_antisymm ((sq_le_sq₀ ha hb).1 h.le) ((sq_le_sq₀ hb ha).1 h.ge)

end Hartshorne.Area.Section23
