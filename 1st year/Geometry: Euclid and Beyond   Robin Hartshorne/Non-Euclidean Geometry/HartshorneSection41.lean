import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # Hartshorne §41 — Hilbert's arithmetic of ends

Algebraic laws for affine maps of finite boundary coordinates, fixing the
distinguished ideal point at infinity. Also, the metric implication in §41.1(a).
-/

namespace Hartshorne.Section41

def endMap (s t x : ℝ) : ℝ := s * x + t

theorem endMap_comp (s t a b x : ℝ) :
    endMap s t (endMap a b x) = endMap (s * a) (s * b + t) x := by
  unfold endMap
  ring

theorem endMap_preserves_normalized_difference (s t x y z : ℝ)
    (hs : s ≠ 0) :
    (endMap s t x - endMap s t y) / (endMap s t z - endMap s t y) =
      (x - y) / (z - y) := by
  have h (u : ℝ) : endMap s t u - endMap s t y = s * (u - y) := by
    unfold endMap
    ring
  rw [h x, h z, mul_div_mul_left _ _ hs]

theorem common_point_on_two_bisectors {P : Type*} (d : P → P → ℝ)
    (p a b c : P) (hab : d p a = d p b) (hbc : d p b = d p c) :
    ∃ r : ℝ, d p a = r ∧ d p b = r ∧ d p c = r :=
  ⟨d p b, hab, rfl, hbc.symm⟩

end Hartshorne.Section41
