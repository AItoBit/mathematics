import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §10 — Hilbert Planes
Cartesian certificates for selected consequences, including SSS and the
existence of isosceles triangles. The base is normalized to the horizontal axis.
-/
namespace Hartshorne.Hilbert.Section10

/-- Proposition 10.1, SSS: with a common nonzero base, distances to both
endpoints determine the apex up to reflection through that base. -/
theorem sss_apex (b x y u v : ℝ) (hb : b ≠ 0)
    (h₁ : x^2+y^2 = u^2+v^2) (h₂ : (x-b)^2+y^2 = (u-b)^2+v^2) :
    x = u ∧ (y = v ∨ y = -v) := by
  have he : b*(x-u) = 0 := by linear_combination (h₁-h₂)/2
  have hx : x = u := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hb)
  have hy : (y-v)*(y+v) = 0 := by rw [hx] at h₁; nlinarith only [h₁]
  exact ⟨hx,(mul_eq_zero.mp hy).imp sub_eq_zero.mp (fun h => by linarith)⟩

/-- Existence of a symmetric apex at prescribed equal distance s from the
endpoints of a base of length 2a, under the strict triangle inequality. -/
theorem isosceles_apex (a s : ℝ) (ha : 0 < a) (hs : a < s) :
    ∃ h : ℝ, 0 < h ∧ a^2+h^2 = s^2 := by
  have hp : 0 < s^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < s+a by linarith)]
  refine ⟨Real.sqrt (s^2-a^2),Real.sqrt_pos.2 hp,?_⟩
  nlinarith only [Real.sq_sqrt hp.le]

/-- Exercise 10.9, RASS. With the common leg placed on the horizontal
axis, the hypotenuse determines the remaining leg up to reflection. -/
theorem exercise09_rass (a y v : ℝ) (h : a^2+y^2 = a^2+v^2) :
    y = v ∨ y = -v := by
  have he : (y-v)*(y+v) = 0 := by nlinarith only [h]
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp (fun hz => by linarith)

end Hartshorne.Hilbert.Section10
