import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Tactic.Ring

/-! # Axler, Measure, Integration & Real Analysis, Chapter 11 -/

open Filter MeasureTheory
open scoped Topology FourierTransform Real

namespace Axler.Chapter11

/-- Theorem 11.31, on the circle of period T with normalized Haar measure. -/
theorem fourier_series_L2 {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle T _)) :
    HasSum (fun n : ℤ ↦ fourierCoeff f n • fourierLp 2 n) f :=
  hasSum_fourier_series_L2 f

/-- Theorem 11.49. -/
theorem riemann_lebesgue (f : ℝ → ℂ) (_hf : Integrable f) :
    Tendsto (𝓕 f) (cocompact ℝ) (𝓝 0) :=
  Real.zero_at_infty_fourierIntegral f

/-- Theorem 11.76, at any point of continuity. -/
theorem inversion_at {f : ℝ → ℂ} (hf : Integrable f) (hF : Integrable (𝓕 f))
    {x : ℝ} (hx : ContinuousAt f x) :
    𝓕⁻ (𝓕 f) x = f x :=
  hf.fourier_inversion hF hx

/-- Exercise 11C.7, translation. -/
theorem fourier_translation (f : ℝ → ℂ) (b t : ℝ) :
    𝓕 (fun x ↦ f (x - b)) t = Complex.exp (↑(-2 * π * b * t) * Complex.I) * 𝓕 f t := by
  have h := congrFun (Fourier.fourierIntegral_comp_add_right
    Real.fourierChar volume f (-b)) t
  simpa [Real.fourierIntegral_real_eq, Fourier.fourierIntegral_def, Real.fourierChar_apply,
    sub_eq_add_neg, Circle.smul_def, smul_eq_mul, mul_neg, neg_mul, mul_assoc] using h

/-- Exercise 11C.7, modulation. -/
theorem fourier_modulation (f : ℝ → ℂ) (b t : ℝ) :
    𝓕 (fun x ↦ Complex.exp (↑(2 * π * b * x) * Complex.I) * f x) t = 𝓕 f (t - b) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul, Real.fourierIntegral_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end Axler.Chapter11
