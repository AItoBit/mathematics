import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! # Hartshorne §31 — Cubic and quartic equations -/

namespace Hartshorne.Section31

theorem cubic_from_trisection (θ b : ℝ) (h : 2 * Real.cos θ = b) :
    (2 * Real.cos (θ / 3)) ^ 3 - 3 * (2 * Real.cos (θ / 3)) - b = 0 := by
  have hcos := Real.cos_three_mul (θ / 3)
  rw [show 3 * (θ / 3) = θ by ring] at hcos
  linarith only [hcos, h]

theorem cardano {K : Type*} [CommRing K] (u v p q : K)
    (hp : p = -3 * u * v) (hq : u ^ 3 + v ^ 3 = -q) :
    (u + v) ^ 3 + p * (u + v) + q = 0 := by
  linear_combination (u + v) * hp + hq

theorem depressed_quartic_factorization {K : Type*} [CommRing K] (x a b c : K) :
    (x ^ 2 + a * x + b) * (x ^ 2 - a * x + c) =
      x ^ 4 + (b + c - a ^ 2) * x ^ 2 + a * (c - b) * x + b * c := by
  ring

theorem descartes_resolvent {K : Type*} [CommRing K] (a b c p q r : K)
    (hp : p = b + c - a ^ 2) (hq : q = a * (c - b)) (hr : r = b * c) :
    (a ^ 2) ^ 3 + 2 * p * (a ^ 2) ^ 2 + (p ^ 2 - 4 * r) * a ^ 2 - q ^ 2 = 0 := by
  rw [hp, hq, hr]
  ring

end Hartshorne.Section31
