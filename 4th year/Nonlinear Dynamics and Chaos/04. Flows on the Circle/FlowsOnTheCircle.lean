import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 4

Real lifts of circle fields are represented by functions of period 2π.
-/

open Function
open scoped Real

namespace Strogatz.Chapter04

/-- Exercise 4.1.1. -/
theorem sine_frequency_circle_iff (a : ℝ) :
    Periodic (fun θ : ℝ ↦ Real.sin (a * θ)) (2 * π) ↔ ∃ k : ℤ, a = (k : ℝ) := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    have hx : a * (π / (2 * a)) = π / 2 := by field_simp; ring
    have he := h (π / (2 * a))
    change Real.sin (a * (π / (2 * a) + 2 * π)) = Real.sin (a * (π / (2 * a))) at he
    rw [mul_add, hx, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two] at he
    simp only [one_mul, zero_mul, add_zero] at he
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp he
    exact ⟨k, mul_right_cancel₀ (by positivity : 2 * π ≠ 0) hk.symm⟩
  · rintro ⟨k, rfl⟩ θ
    change Real.sin ((k : ℝ) * (θ + 2 * π)) = Real.sin ((k : ℝ) * θ)
    rw [mul_add, Real.sin_add_int_mul_two_pi]

/-- The nonuniform oscillator has an equilibrium exactly in the locking range. -/
theorem oscillator_equilibrium_range (r : ℝ) :
    (∃ θ : ℝ, r - Real.sin θ = 0) ↔ -1 ≤ r ∧ r ≤ 1 := by
  constructor
  · rintro ⟨θ, h⟩
    rw [sub_eq_zero.mp h]
    exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  · rintro ⟨hl, hu⟩
    exact ⟨Real.arcsin r, sub_eq_zero.mpr (Real.sin_arcsin hl hu).symm⟩

/-- Exercise 4.1.8(a). -/
theorem cosine_periodic_potential :
    Periodic (fun θ ↦ -Real.sin θ) (2 * π) ∧
      ∀ θ, HasDerivAt (fun x ↦ -Real.sin x) (-Real.cos θ) θ :=
  ⟨fun θ ↦ congrArg Neg.neg (Real.sin_periodic θ), fun θ ↦ (Real.hasDerivAt_sin θ).neg⟩

/-- Exercise 4.1.8(b). -/
theorem constant_field_no_periodic_potential :
    ¬ ∃ V : ℝ → ℝ, Periodic V (2 * π) ∧ ∀ θ, HasDerivAt V (-1) θ := by
  rintro ⟨V, hp, hd⟩
  have hm := strictAnti_of_deriv_neg (f := V) (fun θ ↦ by rw [(hd θ).deriv]; norm_num)
  have he : V (2 * π) = V 0 := by simpa using hp 0
  exact (ne_of_lt (hm (show (0 : ℝ) < 2 * π by positivity))) he

/-- Exercise 4.6.3(a), with the Josephson equation scaled to
θ′ = r − sin θ. -/
theorem washboard_potential (r : ℝ) :
    (∀ θ, HasDerivAt (fun x ↦ -r * x - Real.cos x) (-(r - Real.sin θ)) θ) ∧
    (∀ θ, (-r * (θ + 2 * π) - Real.cos (θ + 2 * π)) -
      (-r * θ - Real.cos θ) = -(2 * π * r)) := by
  constructor
  · intro θ
    convert ((hasDerivAt_id θ).const_mul (-r)).sub (Real.hasDerivAt_cos θ) using 1
    ring
  · intro θ
    rw [Real.cos_periodic θ]
    ring

/-- A nonzero current yields a potential that does not descend to the circle. -/
theorem washboard_not_periodic {r : ℝ} (hr : r ≠ 0) :
    ¬ Periodic (fun x ↦ -r * x - Real.cos x) (2 * π) := by
  intro h
  have he := (washboard_potential r).2 0
  have h0 : (-r * (0 + 2 * π) - Real.cos (0 + 2 * π)) =
      (-r * 0 - Real.cos 0) := h 0
  rw [h0, sub_self] at he
  have hn : -(2 * π * r) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (by positivity) hr)
  exact hn he.symm

end Strogatz.Chapter04
