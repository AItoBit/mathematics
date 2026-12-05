import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §14 — Abstract Fields and Incidence
Algebraic certificates for parallelism and selected Desargues configurations.
-/
namespace Hartshorne.Fields.Section14

variable {K : Type*} [Field K]

def cross (a b : K × K) : K := a.1*b.2-a.2*b.1

/-- A central scaling preserves the direction of every corresponding side. -/
theorem dilation_parallel (a b : K × K) (t : K) :
    cross (b.1-a.1,b.2-a.2) (t*b.1-t*a.1,t*b.2-t*a.2) = 0 := by
  unfold cross
  ring

/-- If the rays of two vertices are independent and the corresponding
sides are parallel, the two radial scale factors coincide. -/
theorem radial_factors_eq (a b : K × K) (s t : K) (h : cross a b ≠ 0)
    (hp : cross (b.1-a.1,b.2-a.2) (t*b.1-s*a.1,t*b.2-s*a.2) = 0) :
    s = t := by
  have he : (s-t)*cross a b = 0 := by
    unfold cross at hp ⊢
    linear_combination hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h)

/-- Exercise 14.2, affine Desargues with center at the origin and the two
specified pairs of rays independent. The third corresponding sides are parallel. -/
theorem exercise02_desargues (a b c : K × K) (r s t : K)
    (hab : cross a b ≠ 0) (hac : cross a c ≠ 0)
    (hp : cross (b.1-a.1,b.2-a.2) (s*b.1-r*a.1,s*b.2-r*a.2) = 0)
    (hq : cross (c.1-a.1,c.2-a.2) (t*c.1-r*a.1,t*c.2-r*a.2) = 0) :
    cross (c.1-b.1,c.2-b.2) (t*c.1-s*b.1,t*c.2-s*b.2) = 0 := by
  have hs := radial_factors_eq a b r s hab hp
  have ht := radial_factors_eq a c r t hac hq
  rw [← hs, ← ht]
  exact dilation_parallel b c r

end Hartshorne.Fields.Section14
