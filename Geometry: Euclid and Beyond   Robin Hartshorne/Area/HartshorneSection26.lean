import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §26 — Euclid's Theory of Volume
Pyramid volume in horizontal coordinates and a projection calculation.
-/
namespace Hartshorne.Area.Section26

noncomputable def pyramidVolume (baseArea height : ℝ) : ℝ := baseArea*height/3

/-- Proposition 26.1 in the Cartesian volume formula. -/
theorem equal_base_equal_height (a b h k : ℝ) (ha : a = b) (hh : h = k) :
    pyramidVolume a h = pyramidVolume b k := by rw [ha,hh]

/-- The determinant calculation for a tetrahedron on a horizontal triangular
base, oriented consistently. The numerator b₁c₂−b₂c₁ is double base area. -/
theorem tetrahedron_from_base (b₁ b₂ c₁ c₂ u v h : ℝ) :
    (b₁*(c₂*h-0*v)-b₂*(c₁*h-0*u)+0*(c₁*v-c₂*u))/6 =
      pyramidVolume ((b₁*c₂-b₂*c₁)/2) h := by
  unfold pyramidVolume
  ring

/-- Volumes add when cutting the base into subregions and keeping the apex. -/
theorem pyramid_base_add (a b h : ℝ) :
    pyramidVolume (a+b) h = pyramidVolume a h + pyramidVolume b h := by
  unfold pyramidVolume
  ring

/-- Exercise 26.1(b), the equidistance assertion. Projecting the apex to
the base plane subtracts the same height squared from each squared distance. -/
theorem exercise01b_projection (u v h ax ay bx by_ cx cy : ℝ)
    (hab : (u-ax)^2+(v-ay)^2+h^2 = (u-bx)^2+(v-by_)^2+h^2)
    (hac : (u-ax)^2+(v-ay)^2+h^2 = (u-cx)^2+(v-cy)^2+h^2) :
    (u-ax)^2+(v-ay)^2 = (u-bx)^2+(v-by_)^2 ∧
      (u-ax)^2+(v-ay)^2 = (u-cx)^2+(v-cy)^2 := by
  exact ⟨add_right_cancel hab,add_right_cancel hac⟩

end Hartshorne.Area.Section26
