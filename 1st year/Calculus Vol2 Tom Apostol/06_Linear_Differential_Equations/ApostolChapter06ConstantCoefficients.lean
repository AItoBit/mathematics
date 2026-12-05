import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-! # Apostol, Calculus II, Chapter 6 — Constant-coefficient linear differential equations

Selected results from §§6.7–6.10. The coefficient of X^k multiplies
the k-th derivative. These statements use functions defined on all of ℝ.
-/

namespace Apostol.Chapter06

open Polynomial

noncomputable def applyOperator (p : ℝ[X]) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  p.sum fun k a => a * iteratedDeriv k f x

theorem polynomial_operator_on_exponential (p : ℝ[X]) (r x : ℝ) :
    applyOperator p (fun t => Real.exp (r * t)) x = p.eval r * Real.exp (r * x) := by
  unfold applyOperator
  simp only [iteratedDeriv_exp_const_mul, eval_eq_sum, Polynomial.sum, Finset.sum_mul, mul_assoc]

theorem characteristic_root_gives_solution (p : ℝ[X]) (r : ℝ) (h : p.IsRoot r) :
    ∀ x, applyOperator p (fun t => Real.exp (r * t)) x = 0 := by
  intro x
  rw [polynomial_operator_on_exponential, show p.eval r = 0 from h, zero_mul]

noncomputable def shiftedDerivative (r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x - r * f x

/-- The conjugation identity used in the repeated-root construction of §6.8. -/
theorem shifted_derivative_exp_mul (r : ℝ) (f : ℝ → ℝ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    shiftedDerivative r (fun t => Real.exp (r * t) * f t) x =
      Real.exp (r * x) * deriv f x := by
  have h := ((hasDerivAt_id x).const_mul r).exp.mul hf.hasDerivAt
  change HasDerivAt (fun t => Real.exp (r * t) * f t) _ x at h
  unfold shiftedDerivative
  rw [h.deriv]
  simp only [id_eq, mul_one]
  ring

theorem repeated_root_linear_factor_twice (r : ℝ) :
    shiftedDerivative r (shiftedDerivative r (fun t => t * Real.exp (r * t))) = 0 := by
  have h₁ : shiftedDerivative r (fun t => t * Real.exp (r * t)) =
      (fun t => Real.exp (r * t)) := by
    funext x
    rw [show (fun t => t * Real.exp (r * t)) = (fun t => Real.exp (r * t) * id t) by
      funext t; exact mul_comm _ _]
    rw [shifted_derivative_exp_mul r id x differentiableAt_id, deriv_id, mul_one]
  rw [h₁]
  funext x
  have hd := ((hasDerivAt_id x).const_mul r).exp
  change HasDerivAt (fun t => Real.exp (r * t)) _ x at hd
  unfold shiftedDerivative
  rw [hd.deriv]
  simp [mul_comm]

theorem forced_solution_iff_homogeneous_difference (p : ℝ[X]) (f g q : ℝ → ℝ)
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (h : ∀ x, applyOperator p g x = q x) :
    (∀ x, applyOperator p f x = q x) ↔ (∀ x, applyOperator p (f - g) x = 0) := by
  have hs (x : ℝ) : applyOperator p (f - g) x = applyOperator p f x - applyOperator p g x := by
    unfold applyOperator Polynomial.sum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [iteratedDeriv_sub (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), mul_sub]
  constructor
  · intro h₁ x
    rw [hs, h₁, h, sub_self]
  · intro h₁ x
    have hh := h₁ x
    rw [hs, h, sub_eq_zero] at hh
    exact hh

end Apostol.Chapter06
