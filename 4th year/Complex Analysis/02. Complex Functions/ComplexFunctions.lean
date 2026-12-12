import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Topology.MetricSpace.Bounded

/-! # Ahlfors, Complex Analysis, Chapter 2

Selected results and exercises on analyticity, sequences and power series,
and complex exponential and trigonometric functions.
-/

open Filter Set Topology

namespace Ahlfors.Chapter02

/-- Section 1.2, Exercise 1. -/
theorem analytic_composition {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (g ∘ f) z :=
  hg.comp hf

/-- Section 2.1, Exercise 1. -/
theorem convergent_sequence_bounded {z : ℕ → ℂ} {w : ℂ}
    (h : Tendsto z atTop (𝓝 w)) : Bornology.IsBounded (range z) :=
  Metric.isBounded_range_of_tendsto z h

/-- The geometric series on the open unit disc. -/
theorem geometric_series {z : ℂ} (h : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n) (1 - z)⁻¹ :=
  hasSum_geometric_of_norm_lt_one h

theorem exp_analytic (z : ℂ) : AnalyticAt ℂ Complex.exp z :=
  analyticAt_cexp

theorem exp_add (z w : ℂ) :
    Complex.exp (z + w) = Complex.exp z * Complex.exp w :=
  Complex.exp_add z w

theorem exp_nonzero (z : ℂ) : Complex.exp z ≠ 0 :=
  Complex.exp_ne_zero z

/-- Section 3.1, Exercise 3, sine. -/
theorem sine_components (x y : ℝ) :
    (Complex.sin (x + y * Complex.I)).re = Real.sin x * Real.cosh y ∧
    (Complex.sin (x + y * Complex.I)).im = Real.cos x * Real.sinh y := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]

/-- Section 3.1, Exercise 3, cosine. -/
theorem cosine_components (x y : ℝ) :
    (Complex.cos (x + y * Complex.I)).re = Real.cos x * Real.cosh y ∧
    (Complex.cos (x + y * Complex.I)).im = -(Real.sin x * Real.sinh y) := by
  rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sin, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]

end Ahlfors.Chapter02
