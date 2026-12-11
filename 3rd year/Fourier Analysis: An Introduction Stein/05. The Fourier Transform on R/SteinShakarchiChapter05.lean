import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

open MeasureTheory
open scoped FourierTransform Real

namespace SteinShakarchi.Chapter05

/-- Lebesgue measure and the negative exponential of the book's convention. -/
theorem transform_formula (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * f x := by
  simpa only [smul_eq_mul] using Real.fourierIntegral_real_eq_integral_exp_smul f ξ

theorem transform_derivative (f : ℝ → ℂ) (hf : Integrable f)
    (hd : Differentiable ℝ f) (hi : Integrable (deriv f)) :
    𝓕 (deriv f) = fun ξ : ℝ => (2 * π * Complex.I * ξ) * 𝓕 f ξ := by
  simpa only [smul_eq_mul] using Real.fourierIntegral_deriv hf hd hi

theorem derivative_transform (f : ℝ → ℂ) (hf : Integrable f)
    (hi : Integrable (fun x : ℝ => x • f x)) :
    deriv (𝓕 f) = 𝓕 (fun x : ℝ => (-2 * π * Complex.I * x) * f x) := by
  simpa only [smul_eq_mul] using Real.deriv_fourierIntegral hf hi

/-- The Schwartz Fourier transform, with inversion given by the opposite phase. -/
noncomputable def schwartzFourier : SchwartzMap ℝ ℂ ≃L[ℂ] SchwartzMap ℝ ℂ :=
  SchwartzMap.fourierTransformCLE ℂ

theorem schwartzFourier_apply (f : SchwartzMap ℝ ℂ) :
    ⇑(schwartzFourier f) = 𝓕 (f : ℝ → ℂ) :=
  SchwartzMap.fourierTransformCLE_apply ℂ f

theorem schwartz_inversion (f : SchwartzMap ℝ ℂ) :
    𝓕⁻ (𝓕 (f : ℝ → ℂ)) = f := by
  exact f.continuous.fourier_inversion f.integrable (schwartzFourier f).integrable

/-- The Gaussian with positive scale parameter, in the chapter's normalization. -/
theorem gaussian_transform {b : ℂ} (hb : 0 < b.re) :
    (𝓕 fun x : ℝ => Complex.exp (-π * b * x ^ 2)) =
      fun ξ : ℝ => 1 / b ^ (1 / 2 : ℂ) * Complex.exp (-π / b * ξ ^ 2) :=
  fourierIntegral_gaussian_pi hb

theorem gaussian_fixed :
    (𝓕 fun x : ℝ => Complex.exp (-π * (x : ℂ) ^ 2)) =
      fun x : ℝ => Complex.exp (-π * (x : ℂ) ^ 2) := by
  simpa using gaussian_transform (b := 1) (by simp)

theorem poisson_periodization (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    (∑' n : ℤ, f (x + n)) =
      ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) n * fourier n (x : UnitAddCircle) :=
  f.tsum_eq_tsum_fourierIntegral x

theorem poisson_summation (f : SchwartzMap ℝ ℂ) :
    (∑' n : ℤ, f n) = ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) n := by
  simpa [fourier_eval_zero] using poisson_periodization f 0

theorem theta_transformation {s : ℝ} (hs : 0 < s) :
    (∑' n : ℤ, Real.exp (-π * s * (n : ℝ) ^ 2)) =
      1 / s ^ (1 / 2 : ℝ) * (∑' n : ℤ, Real.exp (-π / s * (n : ℝ) ^ 2)) :=
  Real.tsum_exp_neg_mul_int_sq hs

/-- Multiplication by a negative phase shifts the transform by +h. -/
theorem modulation (f : ℝ → ℂ) (h ξ : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp (↑(-2 * π * x * h) * Complex.I) * f x) ξ =
      𝓕 f (ξ + h) := by
  rw [transform_formula, transform_formula]
  congr 1
  funext x
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The positive Gaussian kernel used in the proof of inversion. -/
noncomputable def gaussianKernel (δ x : ℝ) : ℝ :=
  (Real.sqrt δ)⁻¹ * Real.exp (-(π / δ) * x ^ 2)

theorem gaussianKernel_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 < gaussianKernel δ x :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hδ)) (Real.exp_pos _)

theorem gaussianKernel_mass {δ : ℝ} (hδ : 0 < δ) :
    (∫ x : ℝ, gaussianKernel δ x) = 1 := by
  unfold gaussianKernel
  rw [integral_const_mul, integral_gaussian, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, inv_mul_cancel₀ (Real.sqrt_pos.2 hδ).ne']

end SteinShakarchi.Chapter05
