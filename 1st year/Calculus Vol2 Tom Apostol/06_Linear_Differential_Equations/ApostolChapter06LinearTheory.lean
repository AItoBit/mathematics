import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Apostol, Calculus II, Chapter 6 — Linear theory

The integrating-factor calculation, the dimension consequence of an
initial-value isomorphism, and the polynomial algebra of an endomorphism.
-/

namespace Apostol.Chapter06.LinearTheory

open Module Polynomial

/-- Pointwise integrating-factor identity underlying §6.2. -/
theorem integrating_factor_identity {P y : ℝ → ℝ} {p q x : ℝ}
    (hP : HasDerivAt P p x) (hy : HasDerivAt y (q - p * y x) x) :
    HasDerivAt (fun t => Real.exp (P t) * y t) (Real.exp (P x) * q) x := by
  convert hP.exp.mul hy using 1
  ring

/-- Verification of the integrating-factor formula with a given antiderivative. -/
theorem integrating_factor_solution {P G p q : ℝ → ℝ}
    (hP : ∀ x, HasDerivAt P (p x) x)
    (hG : ∀ x, HasDerivAt G (Real.exp (P x) * q x) x) (c x : ℝ) :
    HasDerivAt (fun t => Real.exp (-P t) * (c + G t))
      (q x - p x * (Real.exp (-P x) * (c + G x))) x := by
  have hd := (hP x).neg.exp.mul ((hG x).const_add c)
  convert hd using 1
  have he : Real.exp (-P x) * Real.exp (P x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -(q x) * he

/-- Abel's Wronskian differential identity in order two (§6.12). -/
theorem wronskian_derivative_order_two {f g df dg : ℝ → ℝ} {p q x : ℝ}
    (hf : HasDerivAt f (df x) x) (hg : HasDerivAt g (dg x) x)
    (hdf : HasDerivAt df (-p * df x - q * f x) x)
    (hdg : HasDerivAt dg (-p * dg x - q * g x) x) :
    HasDerivAt (fun t => f t * dg t - df t * g t)
      (-p * (f x * dg x - df x * g x)) x := by
  convert (hf.mul hdg).sub (hdf.mul hg) using 1
  ring

/-- §6.6: once the initial-jet map on the homogeneous solutions is bijective,
dimension is determined by the number of initial conditions. -/
theorem dimension_from_initial_values {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) (n : ℕ)
    (jet : LinearMap.ker L →ₗ[ℝ] (Fin n → ℝ)) (h : Function.Bijective jet) :
    finrank ℝ (LinearMap.ker L) = n := by
  rw [(LinearEquiv.ofBijective jet h).finrank_eq]
  simp

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem polynomial_operators_add (D : End ℝ V) (p q : ℝ[X]) :
    aeval D (p + q) = aeval D p + aeval D q := map_add (aeval D) p q

theorem polynomial_operators_compose (D : End ℝ V) (p q : ℝ[X]) :
    aeval D (p * q) = (aeval D p).comp (aeval D q) := map_mul (aeval D) p q

theorem solution_of_factor_is_solution_of_product (D : End ℝ V) (p q : ℝ[X])
    (x : V) (h : aeval D q x = 0) : aeval D (p * q) x = 0 := by
  rw [polynomial_operators_compose, LinearMap.comp_apply, h, map_zero]

end Apostol.Chapter06.LinearTheory
