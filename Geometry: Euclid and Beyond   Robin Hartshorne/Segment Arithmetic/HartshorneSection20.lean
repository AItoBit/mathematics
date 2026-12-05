import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp

/-! # Hartshorne §20 — Similar Triangles

Squared-length certificates for similarity, angle bisection, and signed
secant products in Cartesian coordinates.
-/
namespace Hartshorne.Segments.Section20

variable {K : Type*} [Field K]

/-- Exercise 20.1, the third-side identity of Sim SAS. The dot product
scales by k² when two sides scale by k and their included angle agrees. -/
theorem exercise01_sim_sas (a b c d x y u v k : K)
    (h₁ : x^2+y^2 = k^2*(a^2+b^2))
    (h₂ : u^2+v^2 = k^2*(c^2+d^2))
    (h₃ : x*u+y*v = k^2*(a*c+b*d)) :
    (x-u)^2+(y-v)^2 = k^2*((a-c)^2+(b-d)^2) := by
  linear_combination h₁+h₂-2*h₃

/-- Exercise 20.2. Take A as the origin, and let r and s be the
lengths AB and AC. The internal division point with weights s and r
has equal normalized dot products with the two sides. -/
theorem exercise02_bisector_dot (x y u v r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hb : x^2+y^2 = r^2) (hc : u^2+v^2 = s^2) :
    let dx := (s*x+r*u)/(r+s)
    let dy := (s*y+r*v)/(r+s)
    (dx*x+dy*y)/r = (dx*u+dy*v)/s := by
  dsimp only
  have hn : r+s ≠ 0 := ne_of_gt (add_pos hr hs)
  field_simp
  linear_combination s^2*hb-r^2*hc

/-- The affine parameter of that division point realizes BD:DC = AB:AC. -/
theorem exercise02_ratio (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    let t := r/(r+s)
    0 < t ∧ t < 1 ∧ t/(1-t) = r/s := by
  dsimp only
  have hh : 0 < r+s := add_pos hr hs
  have ht : r/(r+s) < 1 := (div_lt_iff₀ hh).2 (by linarith)
  refine ⟨div_pos hr hh,ht,?_⟩
  have hd : 1-r/(r+s) ≠ 0 := sub_ne_zero.mpr ht.ne'
  field_simp [hs.ne']
  ring

/-- Vieta's constant-term identity for two distinct roots of a monic quadratic. -/
theorem distinct_root_product (u v b c : K) (hne : u ≠ v)
    (h₁ : u^2+b*u+c = 0) (h₂ : v^2+b*v+c = 0) :
    u*v = c := by
  have he : (u-v)*(u+v+b) = 0 := by linear_combination h₁-h₂
  have hh : u+v+b = 0 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  linear_combination u*hh-h₁

/-- Exercise 20.3. On a unit-direction secant through A=(x,y), two signed
distances to a circle centered at the origin multiply to the power of A. -/
theorem exercise03_secant_power (x y a b r u v : K) (hdir : a^2+b^2 = 1) (hne : u ≠ v)
    (h₁ : (x+u*a)^2+(y+u*b)^2 = r^2)
    (h₂ : (x+v*a)^2+(y+v*b)^2 = r^2) :
    u*v = x^2+y^2-r^2 := by
  apply distinct_root_product u v (2*(x*a+y*b)) _ hne
  · linear_combination h₁-u^2*hdir
  · linear_combination h₂-v^2*hdir

/-- Exercise 20.16, cosine rule. The scalar q is the cosine of the
included angle, expressed through the dot product. -/
theorem exercise16_cosine_rule (x y u v b c q : K)
    (hb : x^2+y^2 = b^2) (hc : u^2+v^2 = c^2)
    (hcos : x*u+y*v = b*c*q) :
    (x-u)^2+(y-v)^2 = b^2+c^2-2*b*c*q := by
  linear_combination hb+hc-2*hcos

end Hartshorne.Segments.Section20
