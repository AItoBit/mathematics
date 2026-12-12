import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 9: Lorenz Equations -/

open scoped Matrix
namespace Strogatz.Chapter09

/-- The Lorenz vector field in coordinates. -/
def lorenz (σ b r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (σ * (p.2.1 - p.1), r * p.1 - p.2.1 - p.1 * p.2.2, p.1 * p.2.1 - b * p.2.2)

/-- Section 9.2. Reflection about the z-axis commutes with the vector field. -/
theorem lorenz_symmetry (σ b r x y z : ℝ) :
    lorenz σ b r (-x, -y, z) =
      (-(lorenz σ b r (x, y, z)).1, -(lorenz σ b r (x, y, z)).2.1,
        (lorenz σ b r (x, y, z)).2.2) := by
  simp [lorenz]
  exact ⟨by ring, by ring⟩

/-- Section 9.2. The origin and the two signed branches exhaust the equilibria. -/
theorem lorenz_equilibria {σ b : ℝ} (hσ : σ ≠ 0) (hb : b ≠ 0) (r x y z : ℝ) :
    lorenz σ b r (x, y, z) = (0, 0, 0) ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (y = x ∧ z = r - 1 ∧ x ^ 2 = b * (r - 1)) := by
  simp only [lorenz, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hy := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hσ)
    subst y
    by_cases hx : x = 0
    · subst x
      exact Or.inl ⟨rfl, rfl, (mul_eq_zero.mp (by linarith : b * z = 0)).resolve_left hb⟩
    · have hh : x * (r - 1 - z) = 0 := by linear_combination h₂
      have hz : z = r - 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hx)).symm
      exact Or.inr ⟨rfl, hz, by rw [hz] at h₃; linear_combination h₃⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h⟩)
    · simp
    · refine ⟨by ring, by ring, ?_⟩
      linear_combination h

/-- Section 9.2. The trace of the Lorenz linearization is constant. -/
theorem lorenz_jacobian_trace (σ b r x y z : ℝ) :
    Matrix.trace (!![-σ, σ, 0; r - z, -1, -x; y, x, -b] : Matrix (Fin 3) (Fin 3) ℝ) =
      -(σ + 1 + b) := by
  simp [Matrix.trace, Fin.sum_univ_three]
  ring

/-- Exercise 9.2.1(a). Characteristic determinant at either nonzero equilibrium. -/
theorem equilibrium_characteristic (σ b r x lam : ℝ) (hx : x ^ 2 = b * (r - 1)) :
    Matrix.det (!![lam + σ, -σ, 0; -1, lam + 1, x; -x, -x, lam + b] :
      Matrix (Fin 3) (Fin 3) ℝ) =
      lam ^ 3 + (σ + b + 1) * lam ^ 2 + (r + σ) * b * lam + 2 * b * σ * (r - 1) := by
  simp [Matrix.det_fin_three]
  linear_combination (lam + 2 * σ) * hx

/-- Exercise 9.2.1(b,c). At the critical parameter the cubic factors into the
imaginary-pair factor and the factor for the third eigenvalue. -/
theorem hopf_characteristic_factorization (σ b r : ℂ)
    (h : (σ - b - 1) * r = σ * (σ + b + 3)) (lam : ℂ) :
    lam ^ 3 + (σ + b + 1) * lam ^ 2 + (r + σ) * b * lam + 2 * b * σ * (r - 1) =
      (lam + (σ + b + 1)) * (lam ^ 2 + (r + σ) * b) := by
  linear_combination b * h

/-- Exercise 9.2.2. The centered ellipsoidal energy cancels the mixed terms. -/
theorem ellipsoidal_energy_derivative (σ b r : ℝ) {x y z : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (σ * (y t - x t)) t)
    (hy : HasDerivAt y (r * x t - y t - x t * z t) t)
    (hz : HasDerivAt z (x t * y t - b * z t) t) :
    HasDerivAt (fun s ↦ r * x s ^ 2 + σ * y s ^ 2 + σ * (z s - 2 * r) ^ 2)
      (-2 * r * σ * x t ^ 2 - 2 * σ * y t ^ 2 - 2 * σ * b * z t * (z t - 2 * r)) t := by
  convert (((hx.pow 2).const_mul r).add ((hy.pow 2).const_mul σ)).add
    (((hz.sub_const (2 * r)).pow 2).const_mul σ) using 1
  norm_num
  ring

/-- Exercise 9.2.3. Derivative of the squared distance to the center of the
proposed trapping sphere along a Lorenz trajectory. -/
theorem spherical_energy_derivative (σ b r : ℝ) {x y z : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (σ * (y t - x t)) t)
    (hy : HasDerivAt y (r * x t - y t - x t * z t) t)
    (hz : HasDerivAt z (x t * y t - b * z t) t) :
    HasDerivAt (fun s ↦ x s ^ 2 + y s ^ 2 + (z s - (r + σ)) ^ 2)
      (-2 * σ * x t ^ 2 - 2 * y t ^ 2 - 2 * b * z t * (z t - (r + σ))) t := by
  convert ((hx.pow 2).add (hy.pow 2)).add ((hz.sub_const (r + σ)).pow 2) using 1
  norm_num
  ring

/-- Exercise 9.2.3. A uniform dissipative estimate for the spherical energy. -/
theorem spherical_energy_bound {σ b k r x y z : ℝ}
    (hσ : k ≤ 2 * σ) (hk : k ≤ 2) (hb : k ≤ b) (hb₀ : 0 ≤ b) :
    -2 * σ * x ^ 2 - 2 * y ^ 2 - 2 * b * z * (z - (r + σ)) ≤
      b * (r + σ) ^ 2 - k * (x ^ 2 + y ^ 2 + (z - (r + σ)) ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (z - (r + σ))),
    mul_nonneg hb₀ (sq_nonneg z)]

/-- Exercise 9.2.4. The explicit solution through an initial point on the
z-axis stays on the axis. -/
theorem axis_solution (σ b r z₀ t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (σ * (0 - 0)) t ∧
    HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (r * 0 - 0 - 0 * (z₀ * Real.exp (-b * t))) t ∧
    HasDerivAt (fun s ↦ z₀ * Real.exp (-b * s)) (0 * 0 - b * (z₀ * Real.exp (-b * t))) t := by
  refine ⟨by simpa using hasDerivAt_const t (0 : ℝ), by simpa using hasDerivAt_const t (0 : ℝ), ?_⟩
  have he := (Real.hasDerivAt_exp (-b * t)).comp t ((hasDerivAt_id t).const_mul (-b))
  convert he.const_mul z₀ using 1
  ring

end Strogatz.Chapter09
