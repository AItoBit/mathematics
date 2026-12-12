import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 3

Equilibrium branches and linearizations of scalar bifurcation normal forms.
-/

namespace Strogatz.Chapter03

/-- Saddle-node normal form: the two equilibrium branches meet at r = 0. -/
theorem saddle_node_equilibrium (r x : ℝ) :
    r + x ^ 2 = 0 ↔ r ≤ 0 ∧ (x = Real.sqrt (-r) ∨ x = -Real.sqrt (-r)) := by
  constructor
  · intro h
    have hr : r ≤ 0 := by nlinarith [sq_nonneg x]
    have hs := Real.sq_sqrt (neg_nonneg.mpr hr)
    refine ⟨hr, ?_⟩
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linarith
  · rintro ⟨hr, hx | hx⟩ <;> rw [hx] <;>
      nlinarith [Real.sq_sqrt (neg_nonneg.mpr hr)]

/-- Exercise 3.1.1, completing the square displays the threshold. -/
theorem quadratic_saddle_node (r x : ℝ) :
    1 + r * x + x ^ 2 = 0 ↔ (x + r / 2) ^ 2 = r ^ 2 / 4 - 1 := by
  constructor <;> intro h <;> nlinarith

/-- Exercise 3.2.1, equilibrium branches and their exchanged linearizations. -/
theorem transcritical_normal_form (r : ℝ) :
    (∀ x : ℝ, r * x + x ^ 2 = 0 ↔ x = 0 ∨ x = -r) ∧
    deriv (fun x : ℝ ↦ r * x + x ^ 2) 0 = r ∧
    deriv (fun x : ℝ ↦ r * x + x ^ 2) (-r) = -r := by
  have hd (x : ℝ) : deriv (fun x : ℝ ↦ r * x + x ^ 2) x = r + 2 * x := by
    have h := (((hasDerivAt_id x).const_mul r).add ((hasDerivAt_id x).pow 2)).deriv
    simpa [id] using h
  refine ⟨fun x ↦ ?_, by simp [hd], by rw [hd]; ring⟩
  rw [show r * x + x ^ 2 = x * (x + r) by ring, mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- Exercise 3.4.3, the supercritical pitchfork branches. -/
theorem supercritical_pitchfork_equilibria (r x : ℝ) :
    r * x - 4 * x ^ 3 = 0 ↔ x = 0 ∨ r = 4 * x ^ 2 := by
  rw [show r * x - 4 * x ^ 3 = x * (r - 4 * x ^ 2) by ring, mul_eq_zero, sub_eq_zero]

/-- The linearization is r at the origin and −2r at nonzero equilibria. -/
theorem supercritical_pitchfork_linearization (r x : ℝ)
    (h : r * x - 4 * x ^ 3 = 0) :
    deriv (fun y : ℝ ↦ r * y - 4 * y ^ 3) x = if x = 0 then r else -2 * r := by
  have hd := (((hasDerivAt_id x).const_mul r).sub
    (((hasDerivAt_id x).pow 3).const_mul 4)).deriv
  simp [id] at hd
  rw [hd]
  rcases (supercritical_pitchfork_equilibria r x).mp h with hx | hr
  · simp [hx]
  · split_ifs with hx
    · simp [hx]
    · rw [hr]
      ring

/-- Exercise 3.6.2, the repeated-root locus of the imperfect transcritical field. -/
theorem imperfect_transcritical_fold (h r x : ℝ) :
    (h + r * x - x ^ 2 = 0 ∧ r - 2 * x = 0) ↔
      x = r / 2 ∧ h = -(r ^ 2 / 4) := by
  constructor
  · rintro ⟨he, hd⟩
    have hx : x = r / 2 := by linarith
    exact ⟨hx, by rw [hx] at he; nlinarith⟩
  · rintro ⟨rfl, hh⟩
    rw [hh]
    constructor <;> ring

end Strogatz.Chapter03
