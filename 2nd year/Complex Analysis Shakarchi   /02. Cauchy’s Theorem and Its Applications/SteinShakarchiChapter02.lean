import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Stein and Shakarchi, Chapter 2: Cauchy's Theorem and Its Applications -/

open Complex Set Metric Filter MeasureTheory
open scoped Real NNReal Topology FourierTransform ComplexConjugate

namespace SteinShakarchi.Chapter02

variable {f g : ℂ → ℂ} {c w : ℂ} {r : ℝ} {U : Set ℂ}

/-- Theorem 1.1. The triangle boundary integral vanishes whenever the
vertices belong to a convex set contained in the holomorphy domain. -/
theorem goursat_triangle {S : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hS : Convex ℝ S) (hSU : S ⊆ U) {a b d : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) :
    (∫ᶜ z in Path.segment a b, ContinuousLinearMap.mul ℂ ℂ (f z)) +
      (∫ᶜ z in Path.segment b d, ContinuousLinearMap.mul ℂ ℂ (f z)) +
      (∫ᶜ z in Path.segment d a, ContinuousLinearMap.mul ℂ ℂ (f z)) = 0 := by
  let D (z : ℂ) := ((ContinuousLinearMap.mul ℂ ℂ).comp
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z))).restrictScalars ℝ
  have hD (z : ℂ) (hz : z ∈ S) :
      HasFDerivWithinAt (fun x => ContinuousLinearMap.mul ℂ ℂ (f x)) (D z) S z := by
    have h := (ContinuousLinearMap.mul ℂ ℂ).hasFDerivAt.comp z
      (hf.differentiableAt (hU.mem_nhds (hSU hz))).hasDerivAt.hasFDerivAt
    exact (h.restrictScalars ℝ).hasFDerivWithinAt
  have hsym (z : ℂ) (_ : z ∈ S) (v : ℂ) (_ : v ∈ tangentConeAt ℝ S z)
      (q : ℂ) (_ : q ∈ tangentConeAt ℝ S z) : D z v q = D z q v := by
    change (v * deriv f z) * q = (q * deriv f z) * v
    ring
  rw [hS.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric hD hsym ha hb hd,
    ← Path.segment_symm a d, curveIntegral_symm, add_neg_cancel]

/-- Corollary 1.2, with the four sides written as coordinate integrals. -/
theorem goursat_rectangle (z w : ℂ) (hf : DifferentiableOn ℂ f (Rectangle z w)) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) -
      (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w hf

/-- Theorem 2.1. A holomorphic function on a disk has a primitive. -/
theorem disk_primitive (hf : DifferentiableOn ℂ f (ball c r)) :
    ∃ F, ∀ z ∈ ball c r, HasDerivAt F (f z) z :=
  hf.isExactOn_ball

/-- Corollary 2.3 for the positively oriented boundary circle. -/
theorem cauchy_circle_zero (hr : 0 ≤ r) (hf : DifferentiableOn ℂ f (closedBall c r)) :
    (∮ z in C(c, r), f z) = 0 :=
  (hf.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr

/-- The normalized Gaussian in the first example of Section 3 is its own Fourier transform. -/
theorem gaussian_fourier_fixed :
    (𝓕 fun x : ℝ => Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2)) =
      fun t : ℝ => Complex.exp (-(π : ℂ) * (t : ℂ) ^ 2) := by
  simpa using (fourier_gaussian_pi (b := (1 : ℂ)) (by simp))

/-- Theorem 4.1. The circle Cauchy integral formula. -/
theorem cauchy_integral_formula (hf : DifferentiableOn ℂ f (closedBall c r))
    (hw : w ∈ ball c r) :
    (∮ z in C(c, r), f z / (z - w)) = 2 * π * I * f w := by
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hf.circleIntegral_sub_inv_smul hw

/-- Corollary 4.2. The higher derivative formula. -/
theorem cauchy_integral_higher_derivative (hf : DifferentiableOn ℂ f (closedBall c r))
    (n : ℕ) (hw : w ∈ ball c r) :
    (∮ z in C(c, r), f z / (z - w) ^ (n + 1)) =
      (2 * π * I / n.factorial) * iteratedDeriv n f w := by
  simpa only [smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm] using
    hf.circleIntegral_one_div_sub_pow_smul n hw

theorem cauchy_derivative_bound {M : ℝ} (n : ℕ) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall c r)) (hM : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) :
    ‖iteratedDeriv n f c‖ ≤ n.factorial * M / r ^ n :=
  norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.mono closure_ball_subset_closedBall).diffContOnCl hM

/-- Theorem 4.4. Cauchy coefficients give the power series throughout the disk. -/
theorem cauchy_taylor_series {R : ℝ≥0} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) :
    HasFPowerSeriesOnBall f (cauchyPowerSeries f c R) c R :=
  hf.hasFPowerSeriesOnBall hR

theorem holomorphic_is_analytic (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U :=
  hf.analyticOnNhd hU

theorem liouville (hf : Differentiable ℂ f) (hb : Bornology.IsBounded (range f)) :
    ∃ a, ∀ z, f z = a :=
  hf.exists_const_forall_eq_of_bounded hb

theorem fundamental_theorem_of_algebra (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ z : ℂ, p.IsRoot z :=
  Complex.exists_root hp

/-- Corollary 4.9, expressed using a punctured neighborhood. -/
theorem holomorphic_identity (hU : IsOpen U) (hc : IsPreconnected U) (hw : w ∈ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (h : ∃ᶠ z in 𝓝[≠] w, f z = g z) : EqOn f g U :=
  (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hc hw h

/-- Theorem 5.1. Rectangle form of Morera's theorem. -/
theorem morera_rectangles (hU : IsOpen U) (hc : ContinuousOn f U)
    (hi : IsConservativeOn f U) : DifferentiableOn ℂ f U :=
  (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨hi, hc⟩

theorem locally_uniform_limit_holomorphic {F : ℕ → ℂ → ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) :
    DifferentiableOn ℂ f U :=
  h.differentiableOn (Eventually.of_forall hF) hU

theorem locally_uniform_limit_derivatives {F : ℕ → ℂ → ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) :
    TendstoLocallyUniformlyOn (fun n => deriv (F n)) (deriv f) atTop U :=
  h.deriv (Eventually.of_forall hF) hU

/-- A finite-interval parameter integral is complex differentiable when the
parameter derivative is also jointly continuous. -/
theorem holomorphic_parameter_integral (F : ℂ → ℝ → ℂ) (hU : IsOpen U)
    (hF : ContinuousOn F.uncurry (U ×ˢ Icc (0 : ℝ) 1))
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z => F z t) U)
    (hd : ContinuousOn (fun p : ℂ × ℝ => fderiv ℂ (fun z => F z p.2) p.1)
      (U ×ˢ Icc (0 : ℝ) 1)) :
    DifferentiableOn ℂ (fun z => ∫ t in Icc (0 : ℝ) 1, F z t) U := by
  intro z hz
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (hU.mem_nhds hz)
    (k := Icc (0 : ℝ) 1) (s := Icc (0 : ℝ) 1) isCompact_Icc measurableSet_Icc
    (measure_Icc_lt_top.ne) (Subset.rfl) hF hh hd
  exact h.differentiableAt.differentiableWithinAt

/-- The holomorphicity of the reflected branch away from the real axis. -/
theorem reflected_branch (hf : DifferentiableAt ℂ f (conj w)) :
    DifferentiableAt ℂ (fun z => conj (f (conj z))) w :=
  differentiableAt_conj_conj_iff.mpr hf

end SteinShakarchi.Chapter02
