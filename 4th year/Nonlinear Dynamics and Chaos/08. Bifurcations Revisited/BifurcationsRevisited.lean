import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 8: Bifurcations Revisited -/

open scoped Matrix
namespace Strogatz.Chapter08

/-- Exercise 8.1.2. Equilibria of the planar saddle-node normal form. -/
theorem saddle_node_equilibria (μ x y : ℝ) :
    (μ - x ^ 2 = 0 ∧ -y = 0) ↔ x ^ 2 = μ ∧ y = 0 := by
  simp [sub_eq_zero, eq_comm]

/-- Exercise 8.1.3. The two equilibrium branches intersect at μ = 0. -/
theorem transcritical_equilibria (μ x y : ℝ) :
    (μ * x - x ^ 2 = 0 ∧ -y = 0) ↔ (x = 0 ∨ x = μ) ∧ y = 0 := by
  rw [show μ * x - x ^ 2 = x * (x - μ) * (-1) by ring]
  simp [mul_eq_zero, sub_eq_zero]

/-- Exercise 8.1.4. Equilibrium branches of the subcritical pitchfork. -/
theorem pitchfork_equilibria (μ x y : ℝ) :
    (μ * x + x ^ 3 = 0 ∧ -y = 0) ↔ (x = 0 ∨ x ^ 2 = -μ) ∧ y = 0 := by
  rw [show μ * x + x ^ 3 = x * (x ^ 2 + μ) by ring]
  simp [mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- Section 8.2. The planar Hopf normal form gives the radial evolution of
the squared distance to the origin. -/
theorem hopf_squared_radius (μ ω : ℝ) {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x ((μ - (x t ^ 2 + y t ^ 2)) * x t - ω * y t) t)
    (hy : HasDerivAt y (ω * x t + (μ - (x t ^ 2 + y t ^ 2)) * y t) t) :
    HasDerivAt (fun s ↦ x s ^ 2 + y s ^ 2)
      (2 * (μ - (x t ^ 2 + y t ^ 2)) * (x t ^ 2 + y t ^ 2)) t := by
  convert (hx.pow 2).add (hy.pow 2) using 1
  norm_num
  ring

/-- Section 8.2. The squared radius increases below the positive Hopf radius
and decreases above it. -/
theorem hopf_radius_sign {μ ρ : ℝ} (hρ : 0 < ρ) :
    (0 < 2 * (μ - ρ) * ρ ↔ ρ < μ) ∧
    (2 * (μ - ρ) * ρ < 0 ↔ μ < ρ) := by
  rw [show 2 * (μ - ρ) * ρ = (2 * ρ) * (μ - ρ) by ring]
  have hp : 0 < 2 * ρ := by positivity
  constructor
  · rw [mul_pos_iff_of_pos_left hp, sub_pos]
  · constructor
    · intro h
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_gt hn)))) h
    · intro h
      exact mul_neg_of_pos_of_neg hp (sub_neg.mpr h)

/-- Exercise 8.3.1(a). The Brusselator has exactly one equilibrium. -/
theorem brusselator_equilibrium {a : ℝ} (ha : a ≠ 0) (b x y : ℝ) :
    (1 - (b + 1) * x + a * x ^ 2 * y = 0 ∧ b * x - a * x ^ 2 * y = 0) ↔
      x = 1 ∧ y = b / a := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx : x = 1 := by linarith
    rw [hx] at h₂
    refine ⟨hx, (eq_div_iff ha).mpr ?_⟩
    linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp [ha]

/-- Exercise 8.3.1(a,c). Trace and determinant of the Jacobian at equilibrium.
The trace crosses zero at b = 1 + a and the determinant there remains a. -/
theorem brusselator_jacobian_invariants (a b : ℝ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![b - 1, a; -b, -a]
    Matrix.trace J = b - 1 - a ∧ Matrix.det J = a := by
  dsimp
  constructor
  · simp [Matrix.trace_fin_two, sub_eq_add_neg]
  · simp [Matrix.det_fin_two]
    ring

/-- Exercise 8.7.2. The transverse solution is uniquely determined by the
initial value via an integrating factor. -/
theorem cylinder_transverse_solution (a : ℝ) {y : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (a * y t) t) (t : ℝ) :
    y t = Real.exp (a * t) * y 0 := by
  have h (u : ℝ) : HasDerivAt (fun s ↦ Real.exp (-a * s) * y s) 0 u := by
    have he := (Real.hasDerivAt_exp (-a * u)).comp u ((hasDerivAt_id u).const_mul (-a))
    convert he.mul (hy u) using 1
    simp only [Function.comp_apply, id_eq, mul_one]
    ring
  have hc := is_const_of_deriv_eq_zero (fun u ↦ (h u).differentiableAt)
    (fun u ↦ (h u).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at hc
  calc
    y t = Real.exp (a * t) * (Real.exp (-a * t) * y t) := by
      rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero, one_mul]
    _ = _ := by rw [hc]

/-- Exercise 8.7.2. The return map after one revolution. -/
noncomputable def cylinderReturn (a y : ℝ) : ℝ := Real.exp (a * (2 * Real.pi)) * y

theorem cylinder_return_formula (a : ℝ) {y : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (a * y t) t) :
    y (2 * Real.pi) = cylinderReturn a (y 0) :=
  cylinder_transverse_solution a hy _

/-- Exercise 8.7.2. Exact contraction and expansion conditions away from
the zero fixed point of the return map. -/
theorem cylinder_return_stability (a y : ℝ) (hy : y ≠ 0) :
    (|cylinderReturn a y| < |y| ↔ a < 0) ∧
      (|y| < |cylinderReturn a y| ↔ 0 < a) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hy' : 0 < |y| := abs_pos.mpr hy
  unfold cylinderReturn
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  constructor
  · rw [mul_lt_iff_lt_one_left hy', Real.exp_lt_one_iff]
    constructor
    · intro h
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg (le_of_not_gt hn) hp.le)) h
    · intro h
      exact mul_neg_of_neg_of_pos h hp
  · rw [lt_mul_iff_one_lt_left hy', Real.one_lt_exp_iff]
    exact mul_pos_iff_of_pos_right hp

/-- Exercise 8.7.2. The axis gives a fixed point for all parameters, and at
zero growth rate the entire transverse section is fixed. -/
theorem cylinder_return_fixed_iff (a y : ℝ) :
    cylinderReturn a y = y ↔ a = 0 ∨ y = 0 := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (by positivity)
  unfold cylinderReturn
  rw [← sub_eq_zero, show Real.exp (a * (2 * Real.pi)) * y - y =
    (Real.exp (a * (2 * Real.pi)) - 1) * y by ring]
  rw [mul_eq_zero, sub_eq_zero, Real.exp_eq_one_iff, mul_eq_zero]
  simp [hp]

end Strogatz.Chapter08
