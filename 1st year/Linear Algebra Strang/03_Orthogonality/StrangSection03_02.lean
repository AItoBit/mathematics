import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! # Strang §3.2 — Cosines and Projections onto Lines
Fourth edition. The projection coefficient, perpendicular residual and minimization.
-/
namespace Strang.Section03_02
open Matrix

variable {n : Type*} [Fintype n]

noncomputable def lineProjection (a b : n → ℝ) : n → ℝ :=
  ((a ⬝ᵥ b) / (a ⬝ᵥ a)) • a

theorem residual_orthogonal (a b : n → ℝ) (ha : a ⬝ᵥ a ≠ 0) :
    a ⬝ᵥ (b - lineProjection a b) = 0 := by
  rw [lineProjection, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ha, sub_self]

/-- The residual norm is minimized at the projection's coefficient. -/
theorem closest_coefficient (aa ab bb t : ℝ) (h : 0 < aa) :
    bb - 2*(ab/aa)*ab + (ab/aa)^2*aa ≤ bb - 2*t*ab + t^2*aa := by
  have he : ab/aa*aa = ab := div_mul_cancel₀ _ h.ne'
  have hexpand :
      bb - 2*t*ab + t^2*aa =
        (bb - 2*(ab/aa)*ab + (ab/aa)^2*aa) + (t-ab/aa)^2*aa := by
    calc
      _ = bb - 2*t*(ab/aa*aa) + t^2*aa := by rw [he]
      _ = (bb - 2*(ab/aa)*(ab/aa*aa) + (ab/aa)^2*aa) + (t-ab/aa)^2*aa := by ring1
      _ = _ := by conv_lhs => rw [he]
  rw [hexpand]
  linarith [mul_nonneg (sq_nonneg (t-ab/aa)) h.le]

/-- The squared Cauchy–Schwarz bound on the cosine numerator. -/
theorem cauchy_schwarz (a b : n → ℝ) :
    (a ⬝ᵥ b)^2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  simpa only [dotProduct, pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)

/-- Exercise 3. The coefficients in both directions. -/
theorem exercise03 :
    let a : Fin 3 → ℚ := ![1, 1, 1]
    let b : Fin 3 → ℚ := ![2, 4, 4]
    ((a ⬝ᵥ b)/(a ⬝ᵥ a)) • a = ![10/3, 10/3, 10/3] ∧
      ((b ⬝ᵥ a)/(b ⬝ᵥ b)) • b = ![5/9, 10/9, 10/9] := by
  decide +kernel

end Strang.Section03_02
