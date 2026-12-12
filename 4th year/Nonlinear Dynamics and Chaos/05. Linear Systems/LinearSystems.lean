import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! # Strogatz, Nonlinear Dynamics and Chaos, Chapter 5 -/

open scoped Matrix

namespace Strogatz.Chapter05

/-- Exercise 5.1.1. All points of a harmonic oscillator trajectory lie on
the same energy level. -/
theorem oscillator_energy_constant {x v : ℝ → ℝ} (ω : ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-(ω ^ 2) * x t) t) (t s : ℝ) :
    ω ^ 2 * x t ^ 2 + v t ^ 2 = ω ^ 2 * x s ^ 2 + v s ^ 2 := by
  have h (u : ℝ) : HasDerivAt (fun a ↦ ω ^ 2 * x a ^ 2 + v a ^ 2) 0 u := by
    convert (((hx u).pow 2).const_mul (ω ^ 2)).add ((hv u).pow 2) using 1
    norm_num; ring
  exact is_const_of_deriv_eq_zero (fun u ↦ (h u).differentiableAt)
    (fun u ↦ (h u).deriv) t s

/-- The decoupling in Exercise 5.1.9(d). -/
theorem saddle_decoupling {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (-y t) t) (hy : HasDerivAt y (-x t) t) :
    HasDerivAt (x + y) (-(x t + y t)) t ∧ HasDerivAt (x - y) (x t - y t) t := by
  exact ⟨by simpa [neg_add] using hx.add hy, by simpa [sub_eq_add_neg, add_comm] using hx.sub hy⟩

/-- The trace–determinant characteristic equation for planar linear systems. -/
theorem planar_characteristic (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) =
      lam ^ 2 - Matrix.trace A * lam + Matrix.det A := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

/-- Eigenvector equation for the defective Jordan block in Exercise 5.2.11. -/
theorem jordan_eigenvectors (a b : ℝ) (hb : b ≠ 0) (v : Fin 2 → ℝ) :
    (!![a, b; 0, a] : Matrix (Fin 2) (Fin 2) ℝ).mulVec v = a • v ↔ v 1 = 0 := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h₀
    exact h₀.resolve_left hb
  · intro h
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, h]

end Strogatz.Chapter05
