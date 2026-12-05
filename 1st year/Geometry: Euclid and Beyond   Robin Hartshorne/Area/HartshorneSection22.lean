import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §22 — Area in Euclid's Geometry
Cartesian measure certificates for selected equal-content results.
-/
namespace Hartshorne.Area.Section22
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Signed double area of the triangle with these three vertices. -/
def doubleArea (a b c : K × K) : K :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

/-- Proposition 22.6, the measure equality for a common horizontal base.
The two apex abscissas are unrestricted. -/
theorem same_base_same_parallel (b c h u v : K) :
    |doubleArea (b,0) (c,0) (u,h)| = |doubleArea (b,0) (c,0) (v,h)| := by
  simp [doubleArea]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A horizontal shear does not change the measure of a triangle. -/
theorem shear_invariant (a b c : K × K) (s : K) :
    doubleArea (a.1+s*a.2,a.2) (b.1+s*b.2,b.2) (c.1+s*c.2,c.2) =
      doubleArea a b c := by
  unfold doubleArea
  dsimp
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Measure-level cancellation corresponding to Proposition 22.3(d). -/
theorem equal_content_remainders (p p' q q' : K) (hp : p = p') (hq : q = q') :
    p-q = p'-q' := by rw [hp,hq]

end Hartshorne.Area.Section22
