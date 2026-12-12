import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 12: Strange Attractors -/

open scoped Matrix
namespace Strogatz.Chapter12

/-- Exercise 12.1.1. Explicit iterates of the uncoupled linear map. -/
theorem uncoupled_iterates (a b x y : ℝ) (n : ℕ) :
    (fun p : ℝ × ℝ ↦ (a * p.1, b * p.2))^[n] (x, y) =
      (a ^ n * x, b ^ n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ' a, pow_succ' b]
    simp [mul_assoc]

/-- The Hénon map in the coordinates of Section 12.2. -/
def henon (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 + 1 - a * p.1 ^ 2, b * p.1)

/-- Exercise 12.2.1. The shear, contraction, and reflection compose to the
Hénon map. -/
theorem henon_decomposition (a b x y : ℝ) :
    (fun p : ℝ × ℝ ↦ (p.2, p.1))
      ((fun p : ℝ × ℝ ↦ (b * p.1, p.2))
        ((fun p : ℝ × ℝ ↦ (p.1, p.2 + 1 - a * p.1 ^ 2)) (x, y))) =
      henon a b (x, y) := rfl

/-- Exercise 12.2.4. Fixed points satisfy one quadratic equation, including
the degenerate case a = 0. -/
theorem henon_fixed_iff (a b x y : ℝ) :
    henon a b (x, y) = (x, y) ↔ y = b * x ∧ a * x ^ 2 + (1 - b) * x = 1 := by
  simp only [henon, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₂.symm, ?_⟩
    rw [← h₂] at h₁
    linear_combination -h₁
  · rintro ⟨rfl, h⟩
    exact ⟨by linear_combination -h, rfl⟩

/-- Exercise 12.2.4. The discriminant gives the exact existence threshold
for nonzero quadratic coefficient. -/
theorem henon_fixed_exists_iff {a b : ℝ} (ha : a ≠ 0) :
    (∃ p, henon a b p = p) ↔ 0 ≤ (1 - b) ^ 2 + 4 * a := by
  constructor
  · rintro ⟨⟨x, y⟩, hp⟩
    have h := ((henon_fixed_iff a b x y).mp hp).2
    calc
      0 ≤ (2 * a * x + (1 - b)) ^ 2 := sq_nonneg _
      _ = (1 - b) ^ 2 + 4 * a := by linear_combination 4 * a * h
  · intro h
    let x := (Real.sqrt ((1 - b) ^ 2 + 4 * a) - (1 - b)) / (2 * a)
    refine ⟨(x, b * x), (henon_fixed_iff a b x (b * x)).mpr ⟨rfl, ?_⟩⟩
    have hs := Real.sq_sqrt h
    dsimp [x]
    field_simp [ha]
    linear_combination 2 * a ^ 2 * hs

/-- Exercise 12.2.5. Characteristic determinant of the Hénon Jacobian. -/
theorem henon_characteristic (a b x lam : ℝ) :
    Matrix.det (!![lam + 2 * a * x, -1; -b, lam] : Matrix (Fin 2) (Fin 2) ℝ) =
      lam ^ 2 + 2 * a * x * lam - b := by
  simp [Matrix.det_fin_two]
  ring

/-- Section 12.2. The Jacobian determinant is spatially constant. -/
theorem henon_jacobian_det (a b x : ℝ) :
    Matrix.det (!![-2 * a * x, 1; b, 0] : Matrix (Fin 2) (Fin 2) ℝ) = -b := by
  simp [Matrix.det_fin_two]

/-- Exercise 12.2.7, existence part. Above the flip threshold the Hénon map
has two distinct points interchanged by one iteration. -/
theorem henon_exists_two_cycle {a b : ℝ} (ha : 3 / 4 * (1 - b) ^ 2 < a) :
    ∃ p q : ℝ × ℝ, p ≠ q ∧ henon a b p = q ∧ henon a b q = p := by
  have ha₀ : 0 < a := lt_of_le_of_lt (by positivity) ha
  let D := 4 * a - 3 * (1 - b) ^ 2
  have hD : 0 < D := by dsimp [D]; linarith
  let u := (1 - b + Real.sqrt D) / 2
  let v := (1 - b - Real.sqrt D) / 2
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hne : u ≠ v := by
    have hp := Real.sqrt_pos.2 hD
    dsimp [u, v]
    intro h
    linarith
  have hu : u ^ 2 + (1 - b) * v = a := by
    dsimp [u, v] at *
    dsimp [D] at hs
    linear_combination hs / 4
  have hv : v ^ 2 + (1 - b) * u = a := by
    dsimp [u, v]
    dsimp [D] at hs
    linear_combination hs / 4
  refine ⟨(u / a, b * (v / a)), (v / a, b * (u / a)), ?_, ?_, ?_⟩
  · intro he
    exact hne ((div_left_inj' ha₀.ne').mp (congrArg Prod.fst he))
  · change (b * (v / a) + 1 - a * (u / a) ^ 2, b * (u / a)) = _
    refine Prod.ext ?_ rfl
    change b * (v / a) + 1 - a * (u / a) ^ 2 = v / a
    field_simp [ha₀.ne']
    linear_combination -a ^ 3 * hu
  · refine Prod.ext ?_ rfl
    change b * (u / a) + 1 - a * (v / a) ^ 2 = u / a
    field_simp [ha₀.ne']
    linear_combination -a ^ 3 * hv

/-- Exercise 12.2.11. With b = 0 the image lies on the horizontal axis,
where the map is quadratic. -/
theorem henon_zero_b (a x y : ℝ) : henon a 0 (x, y) = (y + 1 - a * x ^ 2, 0) := by
  simp [henon]

/-- Exercise 12.3.2. Equilibrium equations for the Rössler system. -/
theorem rossler_equilibria (a b c x y z : ℝ) :
    (-y - z = 0 ∧ x + a * y = 0 ∧ b + z * (x - c) = 0) ↔
      y = -z ∧ x = a * z ∧ a * z ^ 2 - c * z + b = 0 := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hy : y = -z := by linarith
    have hx : x = a * z := by rw [hy] at h₂; linarith
    refine ⟨hy, hx, ?_⟩
    rw [hx] at h₃
    linear_combination h₃
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨by ring, by ring, by linear_combination h⟩

/-- Exercise 12.4.1. The delay plot of a sine wave lies on an ellipse.
The expression is a positive definite quadratic form when sin τ is nonzero. -/
theorem sine_delay_ellipse (t τ : ℝ) :
    (Real.sin (t + τ) - Real.cos τ * Real.sin t) ^ 2 +
      Real.sin τ ^ 2 * Real.sin t ^ 2 = Real.sin τ ^ 2 := by
  rw [Real.sin_add]
  linear_combination Real.sin τ ^ 2 * Real.sin_sq_add_cos_sq t

end Strogatz.Chapter12
