import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Tactic

open MeasureTheory
open scoped FourierTransform Real InnerProductSpace ComplexConjugate

namespace SteinShakarchi.Chapter06

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The book's normalization, with Euclidean volume and phase −2π i ⟪x,ξ⟫. -/
theorem transform_formula (f : V → ℂ) (ξ : V) :
    𝓕 f ξ = ∫ x : V, Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) * f x := by
  simpa only [smul_eq_mul] using Real.fourierIntegral_eq' f ξ

theorem modulation (f : V → ℂ) (h ξ : V) :
    𝓕 (fun x => Complex.exp (↑(-2 * π * ⟪x, h⟫_ℝ) * Complex.I) * f x) ξ =
      𝓕 f (ξ + h) := by
  rw [transform_formula, transform_formula]
  congr 1
  funext x
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_add_right]
  push_cast
  ring

/-- Equivariance under orthogonal transformations, including rotations. -/
theorem transform_isometry (A : V ≃ₗᵢ[ℝ] V) (f : V → ℂ) (ξ : V) :
    𝓕 (f ∘ A) ξ = 𝓕 f (A ξ) :=
  Real.fourierIntegral_comp_linearIsometry A f ξ

/-- Orthogonal invariance is preserved by the Fourier transform. -/
theorem transform_preserves_orthogonal_invariance (f : V → ℂ)
    (hf : ∀ A : V ≃ₗᵢ[ℝ] V, f ∘ A = f) (A : V ≃ₗᵢ[ℝ] V) :
    (𝓕 f) ∘ A = 𝓕 f := by
  funext ξ
  exact (transform_isometry A f ξ).symm.trans (congrFun (congrArg Real.fourierIntegral (hf A)) ξ)

noncomputable def schwartzFourier : SchwartzMap V ℂ ≃L[ℂ] SchwartzMap V ℂ :=
  SchwartzMap.fourierTransformCLE ℂ

theorem schwartz_transform (f : SchwartzMap V ℂ) :
    ⇑(schwartzFourier f) = 𝓕 (f : V → ℂ) :=
  SchwartzMap.fourierTransformCLE_apply ℂ f

theorem schwartz_inversion (f : SchwartzMap V ℂ) :
    𝓕⁻ (𝓕 (f : V → ℂ)) = f :=
  f.continuous.fourier_inversion f.integrable (schwartzFourier f).integrable

theorem inversion_formula (f : SchwartzMap V ℂ) (x : V) :
    f x = ∫ ξ : V, Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I) * 𝓕 (f : V → ℂ) ξ := by
  rw [← congrFun (schwartz_inversion f) x, Real.fourierIntegralInv_eq']
  rfl

theorem gaussian_fixed (ξ : V) :
    𝓕 (fun x : V => Complex.exp (-π * (‖x‖ : ℂ) ^ 2)) ξ =
      Complex.exp (-π * (‖ξ‖ : ℂ) ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := fourierIntegral_gaussian_innerProductSpace (b := (π : ℂ))
    (by simpa using Real.pi_pos) ξ
  rw [div_self hπ, Complex.one_cpow, one_mul] at h
  convert h using 2
  field_simp
  ring

/-- The rotation identity used for energy conservation of the wave modes. -/
theorem wave_mode_energy (a b : ℂ) (θ : ℝ) :
    Complex.normSq (a * Real.cos θ + b * Real.sin θ) +
      Complex.normSq (-a * Real.sin θ + b * Real.cos θ) =
        Complex.normSq a + Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    mul_zero, zero_mul, sub_zero, add_zero]
  linear_combination ((a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2)) *
    Real.sin_sq_add_cos_sq θ

private theorem transform_conj (g : V → ℂ) (x : V) :
    𝓕 (fun ξ => conj (g ξ)) x = conj (𝓕⁻ g x) := by
  rw [transform_formula, Real.fourierIntegralInv_eq', ← integral_conj]
  congr 1
  funext ξ
  rw [smul_eq_mul, map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul,
    Complex.ofReal_neg, neg_mul]

/-- The squared L² norms of a Schwartz function and its transform agree. -/
theorem schwartz_plancherel (f : SchwartzMap V ℂ) :
    (∫ ξ : V, ‖𝓕 (f : V → ℂ) ξ‖ ^ 2) = ∫ x : V, ‖f x‖ ^ 2 := by
  have hg : Integrable (fun ξ => conj (𝓕 (f : V → ℂ) ξ)) :=
    ((@RCLike.conjLIE ℂ _).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (schwartzFourier f).integrable)
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure V)) (ν := (volume : Measure V)) (L := innerₗ V)
    Real.continuous_fourierChar
    (by simpa only [innerₗ_apply] using (continuous_fst.inner continuous_snd :
      Continuous (fun p : V × V => ⟪p.1, p.2⟫_ℝ))) f.integrable hg
  rw [flip_innerₗ] at h
  change (∫ ξ : V, 𝓕 (f : V → ℂ) ξ * conj (𝓕 (f : V → ℂ) ξ)) =
    ∫ x : V, f x * 𝓕 (fun ξ => conj (𝓕 (f : V → ℂ) ξ)) x at h
  simp only [transform_conj, schwartz_inversion, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-- A transform of a radial function is constant on each sphere. -/
theorem transform_radial (f : V → ℂ)
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {x y : V} (hxy : ‖x‖ = ‖y‖) :
    𝓕 f x = 𝓕 f y := by
  let A : V ≃ₗᵢ[ℝ] V := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have hinv (B : V ≃ₗᵢ[ℝ] V) : f ∘ B = f :=
    funext fun z => hf (B z) z (B.norm_map z)
  have h := congrFun (transform_preserves_orthogonal_invariance f hinv A) x
  change 𝓕 f (A x) = 𝓕 f x at h
  have ha : A x = y := Submodule.reflection_sub hxy
  rwa [ha, eq_comm] at h

end SteinShakarchi.Chapter06
