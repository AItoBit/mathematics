import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §17 — Rigid Motions and SAS
Rotations, dot products, and the rational parametrization of a unit circle.
-/
namespace Hartshorne.Fields.Section17

variable {K : Type*} [Field K]

/-- Exercise 17.1(a). A rotation preserves dot products, the numerator of
the normalized cosine between two nonzero vectors. -/
theorem exercise01a_rotation_dot (c s x y u v : K) (h : c^2+s^2 = 1) :
    (c*x-s*y)*(c*u-s*v)+(s*x+c*y)*(s*u+c*v) = x*u+y*v := by
  linear_combination (x*u+y*v)*h

/-- Exercise 17.1(b). Rotating two points preserves squared distance. -/
theorem exercise01b_rotation_dist (c s x y u v : K) (h : c^2+s^2 = 1) :
    ((c*x-s*y)-(c*u-s*v))^2+((s*x+c*y)-(s*u+c*v))^2 =
      (x-u)^2+(y-v)^2 := by
  linear_combination ((x-u)^2+(y-v)^2)*h

/-- The included-angle dot product and the two squared side lengths
determine the third squared length (the Cartesian SAS identity). -/
theorem sas_third_length (x y u v a b c d : K)
    (h₁ : x^2+y^2 = a^2+b^2) (h₂ : u^2+v^2 = c^2+d^2)
    (h₃ : x*u+y*v = a*c+b*d) :
    (x-u)^2+(y-v)^2 = (a-c)^2+(b-d)^2 := by
  linear_combination h₁+h₂-2*h₃

/-- Exercise 17.6. The finite-slope line through (-1,0) produces
the rationally parametrized point of the unit circle. -/
theorem exercise06_unit_circle [LinearOrder K] [IsStrictOrderedRing K] (t : K) :
    let x := (1-t^2)/(1+t^2)
    let y := 2*t/(1+t^2)
    x^2+y^2 = 1 ∧ y = t*(x+1) ∧ x ≠ -1 := by
  dsimp only
  have h : (1+t^2 : K) ≠ 0 := ne_of_gt (by linarith [sq_nonneg t])
  refine ⟨?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · intro he
    have he' := (div_eq_iff h).mp he
    nlinarith only [he']

/-- Conversely the finite-slope line has exactly one unit-circle point
away from its fixed intersection (-1,0). -/
theorem exercise06_converse [LinearOrder K] [IsStrictOrderedRing K] (t x y : K)
    (hc : x^2+y^2 = 1) (hy : y = t*(x+1)) (hx : x ≠ -1) :
    x = (1-t^2)/(1+t^2) ∧ y = 2*t/(1+t^2) := by
  have hden : (1+t^2 : K) ≠ 0 := ne_of_gt (by linarith [sq_nonneg t])
  have hf : (x+1)*(x*(1+t^2)-(1-t^2)) = 0 := by
    rw [hy] at hc
    linear_combination hc
  have hx' : x*(1+t^2) = 1-t^2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (fun he => hx (by linarith)))
  refine ⟨(eq_div_iff hden).2 hx', (eq_div_iff hden).2 ?_⟩
  rw [hy]
  linear_combination t*hx'

end Hartshorne.Fields.Section17
