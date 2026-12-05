import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §15 — Ordered Fields and Betweenness
Order and affine interpolation over an arbitrary ordered field.
-/
namespace Hartshorne.Fields.Section15

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Exercise 15.1. A positive element has positive inverse. -/
theorem exercise01 (a : K) (ha : 0 < a) : 0 < a⁻¹ := inv_pos.mpr ha

/-- Exercise 15.2. If a positive square root exists, all roots are its two signs. -/
theorem exercise02 (a r x : K) (hr : 0 < r) (h : r^2 = a) :
    (x^2 = a ↔ x = r ∨ x = -r) ∧ r ≠ -r := by
  refine ⟨?_,by intro he; linarith⟩
  constructor
  · intro hx
    have hz : (x-r)*(x+r) = 0 := by rw [← h] at hx; nlinarith only [hx]
    exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp (fun he => by linarith)
  · rintro (rfl | rfl) <;> simpa using h

/-- The point b is strictly between a and c precisely when it is a
strict convex combination of them (in the coordinate orientation a<c). -/
theorem between_iff_affine (a b c : K) (h : a < c) :
    a < b ∧ b < c ↔ ∃ t : K, 0 < t ∧ t < 1 ∧ b = (1-t)*a+t*c := by
  have hd := sub_pos.mpr h
  constructor
  · rintro ⟨ha,hc⟩
    let t := (b-a)/(c-a)
    have ht : t*(c-a) = b-a := div_mul_cancel₀ _ hd.ne'
    exact ⟨t, div_pos (sub_pos.mpr ha) hd, (div_lt_iff₀ hd).2 (by linarith), by nlinarith only [ht]⟩
  · rintro ⟨t,ht,ht',rfl⟩
    exact ⟨by nlinarith only [mul_pos ht hd],
      by nlinarith only [mul_pos (sub_pos.mpr ht') hd]⟩

end Hartshorne.Fields.Section15
