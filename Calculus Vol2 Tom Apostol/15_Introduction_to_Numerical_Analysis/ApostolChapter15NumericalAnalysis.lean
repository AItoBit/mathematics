import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Apostol, Calculus II, Chapter 15: introduction to numerical analysis

Selected results on polynomial interpolation, Chebyshev polynomials,
the composite trapezoidal rule, and Stirling's asymptotic formula.
-/

namespace Apostol.Chapter15.NumericalAnalysis

open Polynomial Polynomial.Chebyshev Set Filter
open scoped Interval Asymptotics

/-- Distinct interpolation nodes determine a unique polynomial of degree
strictly less than the number of nodes (Theorems 15.1 and 15.2). -/
theorem existsUnique_interpolating_polynomial {ι : Type*} (s : Finset ι)
    (x y : ι → ℝ) (hx : Set.InjOn x (↑s : Set ι)) :
    ∃! p : ℝ[X], p.degree < (↑s.card : WithBot ℕ) ∧
      ∀ i ∈ s, p.eval (x i) = y i := by
  classical
  refine ⟨Lagrange.interpolate s x y, ?_, ?_⟩
  · exact (Lagrange.eq_interpolate_iff y hx).mpr rfl
  · intro p hp
    exact (Lagrange.eq_interpolate_iff y hx).mp hp

/-- The cosine representation of the first-kind Chebyshev polynomials
(Theorem 15.7 in angular coordinates). -/
theorem chebyshev_eval_cos (n : ℕ) (θ : ℝ) :
    (T ℝ (n : ℤ)).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  simp

/-- First-kind Chebyshev polynomials are bounded by one on `[-1, 1]`. -/
theorem chebyshev_abs_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    |(T ℝ (n : ℤ)).eval x| ≤ 1 :=
  abs_eval_T_real_le_one (n : ℤ) (abs_le.mpr hx)

/-- A polynomial bounded by one on `[-1, 1]` has its leading coefficient
bounded above by the Chebyshev bound for the given degree. -/
theorem leading_coefficient_le_chebyshev {n : ℕ} {p : ℝ[X]}
    (hd : p.degree ≤ (n : WithBot ℕ))
    (hbound : ∀ x ∈ Icc (-1) 1, |p.eval x| ≤ 1) :
    p.leadingCoeff ≤ 2 ^ (n - 1) :=
  leadingCoeff_le_of_forall_abs_le_one hd hbound

/-- The absolute error bound derived from the composite trapezoidal rule
(Theorem 15.13). The hypothesis bounds the second derivative within
the unordered integration interval. -/
theorem composite_trapezoid_error_bound {f : ℝ → ℝ} {a b M : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ 2 f [[a, b]]) (hn : 0 < n)
    (hM : ∀ x, |iteratedDerivWithin 2 f [[a, b]] x| ≤ M) :
    |trapezoidal_integral f n a b - ∫ t in a..b, f t| ≤
      |b - a| ^ 3 * M / (12 * (n : ℝ) ^ 2) :=
  trapezoidal_error_le_of_c2 hf hM hn

/-- Stirling's formula in the asymptotic form derived in §15.22. -/
theorem factorial_asymptotic :
    (fun n : ℕ => (n.factorial : ℝ)) ~[atTop]
      (fun n => Real.sqrt (2 * n * Real.pi) * (n / Real.exp 1) ^ n) :=
  Stirling.factorial_isEquivalent_stirling

end Apostol.Chapter15.NumericalAnalysis
