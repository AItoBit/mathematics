import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Stein and Shakarchi, Chapter 4: The Fourier Transform -/

open Complex Real Set Filter MeasureTheory Asymptotics
open scoped FourierTransform Topology

namespace SteinShakarchi.Chapter04

def horizontalStrip (a : ℝ) : Set ℂ := {z | |z.im| < a}

def ModerateDecrease (f : ℝ → ℂ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ x, ‖f x‖ ≤ A / (1 + x ^ 2)

def StripClass (a : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < a ∧ DifferentiableOn ℂ f (horizontalStrip a) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ z ∈ horizontalStrip a, ‖f z‖ ≤ A / (1 + z.re ^ 2)

theorem stripClass_real_decrease {a : ℝ} {f : ℂ → ℂ} (hf : StripClass a f) :
    ModerateDecrease (fun x : ℝ => f x) := by
  obtain ⟨ha, _, A, hA, h⟩ := hf
  refine ⟨A, hA, fun x => ?_⟩
  simpa using h (x : ℂ) (by simpa [horizontalStrip] using ha)

theorem integrable_of_moderateDecrease {f : ℝ → ℂ} (hf : Continuous f)
    (hd : ModerateDecrease f) : Integrable f := by
  obtain ⟨A, _, h⟩ := hd
  apply (integrable_inv_one_add_sq.const_mul A).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun x => by simpa [div_eq_mul_inv] using h x

theorem fourier_bounded (f : ℝ → ℂ) (x : ℝ) :
    ‖𝓕 f x‖ ≤ ∫ t : ℝ, ‖f t‖ :=
  Real.norm_fourier_le_integral_norm f x

/-- Theorem 2.2 under moderate decay of both the function and its transform. -/
theorem inversion_of_moderateDecrease {f : ℝ → ℂ} (hf : Continuous f)
    (hd : ModerateDecrease f) (hFd : ModerateDecrease (𝓕 f)) :
    𝓕⁻ (𝓕 f) = f := by
  have hi := integrable_of_moderateDecrease hf hd
  have hFc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  exact hf.fourierInv_fourier_eq hi (integrable_of_moderateDecrease hFc hFd)

/-- Lemma 2.3, the complex Laplace integral on the positive half-line. -/
theorem laplace_halfLine {a : ℂ} (ha : 0 < a.re) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-a * t)) = a⁻¹ := by
  simpa [div_eq_mul_inv] using
    (integral_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0)

/-- Theorem 2.4 under the standard power-decay assumptions for Poisson summation. -/
theorem poisson_integer_samples {f : ℝ → ℂ} (hf : Continuous f) {b : ℝ} (hb : 1 < b)
    (hd : f =O[cocompact ℝ] (|·| ^ (-b)))
    (hFd : (𝓕 f) =O[cocompact ℝ] (|·| ^ (-b))) :
    (∑' n : ℤ, f n) = ∑' n : ℤ, 𝓕 f n := by
  simpa using Real.tsum_eq_tsum_fourier_of_rpow_decay hf hb hd hFd 0

theorem moderateDecrease_isBigO {f : ℝ → ℂ} (hf : ModerateDecrease f) :
    f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  obtain ⟨A, hA, h⟩ := hf
  refine isBigO_iff.mpr ⟨A, ?_⟩
  rw [← Metric.cobounded_eq_cocompact]
  filter_upwards [eventually_cobounded_le_norm (E := ℝ) 1] with x hx
  have hsq : 0 < x ^ 2 := by
    have hx' : x ≠ 0 := by rintro rfl; norm_num at hx
    exact sq_pos_of_ne_zero hx'
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hsq.le)]
  exact (h x).trans (by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hA.le hsq (by linarith))

theorem poisson_of_moderateDecrease {f : ℝ → ℂ} (hf : Continuous f)
    (hd : ModerateDecrease f) (hFd : ModerateDecrease (𝓕 f)) :
    (∑' n : ℤ, f n) = ∑' n : ℤ, 𝓕 f n :=
  poisson_integer_samples hf (by norm_num : (1 : ℝ) < 2)
    (moderateDecrease_isBigO hd) (moderateDecrease_isBigO hFd)

/-- The Fourier inversion kernel with a complex argument. -/
noncomputable def inverseKernel (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I * z)

theorem inverseKernel_norm (t : ℝ) (z : ℂ) :
    ‖inverseKernel t z‖ = Real.exp (-(2 * Real.pi * t * z.im)) := by
  rw [inverseKernel, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem hasDerivAt_inverse_integrand (g : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w => g t * inverseKernel t w)
      (g t * (inverseKernel t z * (((2 * Real.pi * t : ℝ) : ℂ) * I))) z := by
  simpa only [inverseKernel, id_eq, mul_one, Function.comp_apply] using
    (((Complex.hasDerivAt_exp _).comp z
      ((hasDerivAt_id z).const_mul (((2 * Real.pi * t : ℝ) : ℂ) * I))).const_mul (g t))

theorem inverseKernel_strip_bound {b : ℝ} (t : ℝ) {z : ℂ}
    (hz : |z.im| ≤ b) :
    ‖inverseKernel t z‖ ≤ Real.exp (2 * Real.pi * |t| * b) := by
  rw [inverseKernel_norm]
  apply Real.exp_le_exp.mpr
  have h : -(t * z.im) ≤ |t| * b := calc
    _ ≤ |t * z.im| := neg_le_abs _
    _ = |t| * |z.im| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)]

/-- Weighted integrability of the inverse Fourier kernel and its derivative
gives a holomorphic inverse integral in the open strip. -/
theorem weighted_inverse_holomorphic {g : ℝ → ℂ} (hg : Continuous g) {b : ℝ}
    (h₀ : Integrable (fun t : ℝ => ‖g t‖ * Real.exp (2 * Real.pi * |t| * b)))
    (h₁ : Integrable (fun t : ℝ =>
      (‖g t‖ * Real.exp (2 * Real.pi * |t| * b)) * (2 * Real.pi * |t|))) :
    DifferentiableOn ℂ (fun z => ∫ t : ℝ, g t * inverseKernel t z) (horizontalStrip b) := by
  let F (z : ℂ) (t : ℝ) := g t * inverseKernel t z
  let D (z : ℂ) (t : ℝ) := g t * (inverseKernel t z * (((2 * Real.pi * t : ℝ) : ℂ) * I))
  intro z hz
  have hopen : IsOpen (horizontalStrip b) := isOpen_lt Complex.continuous_im.abs continuous_const
  have hm (w : ℂ) : Continuous (F w) := by
    dsimp [F, inverseKernel]
    fun_prop
  have hDm : Continuous (D z) := by
    dsimp [D, inverseKernel]
    fun_prop
  have hz' : |z.im| < b := hz
  have hi : Integrable (F z) := h₀.mono' (hm z).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      change ‖g t * inverseKernel t z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (inverseKernel_strip_bound t hz'.le) (norm_nonneg _))
  have hbound : ∀ᵐ t ∂volume, ∀ w ∈ horizontalStrip b,
      ‖D w t‖ ≤ (‖g t‖ * Real.exp (2 * Real.pi * |t| * b)) * (2 * Real.pi * |t|) := by
    refine Eventually.of_forall fun t w hw => ?_
    have hw' : |w.im| < b := hw
    have hnorm : ‖(((2 * Real.pi * t : ℝ) : ℂ) * I)‖ = 2 * Real.pi * |t| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    change ‖g t * (inverseKernel t w * (((2 * Real.pi * t : ℝ) : ℂ) * I))‖ ≤ _
    rw [norm_mul, norm_mul, hnorm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inverseKernel_strip_bound t hw'.le) (norm_nonneg _))
      (by positivity)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (hopen.mem_nhds hz) (Eventually.of_forall fun w => (hm w).aestronglyMeasurable)
    hi hDm.aestronglyMeasurable hbound h₁
    (Eventually.of_forall fun t w _ => hasDerivAt_inverse_integrand g w t)
  exact h.2.differentiableAt.differentiableWithinAt

/-- Strip extension from exponentially weighted integrability of the transform. -/
theorem fourier_strip_extension {f : ℝ → ℂ} (hf : Continuous f) (hi : Integrable f)
    (hFi : Integrable (𝓕 f)) {b : ℝ}
    (h₀ : Integrable (fun t : ℝ => ‖𝓕 f t‖ * Real.exp (2 * Real.pi * |t| * b)))
    (h₁ : Integrable (fun t : ℝ =>
      (‖𝓕 f t‖ * Real.exp (2 * Real.pi * |t| * b)) * (2 * Real.pi * |t|))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (horizontalStrip b) ∧ ∀ x : ℝ, F x = f x := by
  have hFc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  refine ⟨fun z => ∫ t : ℝ, 𝓕 f t * inverseKernel t z,
    weighted_inverse_holomorphic hFc h₀ h₁, fun x => ?_⟩
  have h := congrFun (hf.fourierInv_fourier_eq hi hFi) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [inverseKernel, smul_eq_mul, mul_comm (𝓕 f t)]
  congr 2
  push_cast
  ring

/-- The quadrant version of the sector Phragmén–Lindelöf bound. -/
theorem phragmenLindelof_quadrant {f : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hd : DiffContOnCl ℂ f (Ioi 0 ×ℂ Ioi 0))
    (hg : ∃ c < (2 : ℝ), ∃ B,
      f =O[Bornology.cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Ioi 0)] fun w => Real.exp (B * ‖w‖ ^ c))
    (hre : ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ C)
    (him : ∀ x : ℝ, 0 ≤ x → ‖f (x * I)‖ ≤ C) (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) :
    ‖f z‖ ≤ C :=
  PhragmenLindelof.quadrant_I hd hg hre him hr hi

noncomputable def bandlimitedExtension (g : ℝ → ℂ) (M : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Icc (-M) M, g t * inverseKernel t z

/-- The compact-frequency inverse integral is entire. -/
theorem bandlimitedExtension_entire {g : ℝ → ℂ} (hg : Continuous g) (M : ℝ) :
    Differentiable ℂ (bandlimitedExtension g M) := by
  let F (z : ℂ) (t : ℝ) := g t * inverseKernel t z
  have hD (z : ℂ) (t : ℝ) := hasDerivAt_inverse_integrand g z t
  intro z
  have hF : Continuous F.uncurry := by
    dsimp [F, Function.uncurry, inverseKernel]
    fun_prop
  have hd : Continuous (fun p : ℂ × ℝ => fderiv ℂ (fun y => F y p.2) p.1) := by
    have hderiv (p : ℂ × ℝ) : fderiv ℂ (fun y => F y p.2) p.1 =
        ContinuousLinearMap.toSpanSingleton ℂ
          (g p.2 * (inverseKernel p.2 p.1 * (((2 * Real.pi * p.2 : ℝ) : ℂ) * I))) :=
      (hD p.1 p.2).hasFDerivAt.fderiv
    simp_rw [hderiv]
    change Continuous (fun p : ℂ × ℝ => ContinuousLinearMap.toSpanSingleton ℂ
      (g p.2 * (inverseKernel p.2 p.1 * (((2 * Real.pi * p.2 : ℝ) : ℂ) * I))))
    have hspan (a : ℂ) : ContinuousLinearMap.toSpanSingleton ℂ a =
        a • ContinuousLinearMap.id ℂ ℂ := by
      apply ContinuousLinearMap.ext
      intro x
      change x * a = a * x
      exact mul_comm _ _
    simp_rw [hspan]
    unfold inverseKernel
    fun_prop
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (Filter.univ_mem : (univ : Set ℂ) ∈ 𝓝 z) (k := Icc (-M) M) (s := Icc (-M) M)
    isCompact_Icc measurableSet_Icc measure_Icc_lt_top.ne Subset.rfl hF.continuousOn
    (fun t _ z _ => (hD z t).differentiableAt.differentiableWithinAt) hd.continuousOn
  exact h.differentiableAt

theorem bandlimitedExtension_bound {g : ℝ → ℂ} {M B : ℝ} (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hg : ∀ t ∈ Icc (-M) M, ‖g t‖ ≤ B) (z : ℂ) :
    ‖bandlimitedExtension g M z‖ ≤
      (B * volume.real (Icc (-M) M)) * Real.exp (2 * Real.pi * M * ‖z‖) := by
  have hk (t : ℝ) (ht : t ∈ Icc (-M) M) :
      ‖inverseKernel t z‖ ≤ Real.exp (2 * Real.pi * M * ‖z‖) := by
    rw [inverseKernel_norm]
    apply Real.exp_le_exp.mpr
    have h : -(t * z.im) ≤ M * ‖z‖ := calc
      _ ≤ |t * z.im| := neg_le_abs _
      _ = |t| * |z.im| := abs_mul _ _
      _ ≤ M * ‖z‖ := mul_le_mul (abs_le.mpr ht) (Complex.abs_im_le_norm z)
        (abs_nonneg _) hM
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)]
  calc
    _ ≤ (B * Real.exp (2 * Real.pi * M * ‖z‖)) * volume.real (Icc (-M) M) :=
      norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun t ht => by
        rw [norm_mul]
        exact mul_le_mul (hg t ht) (hk t ht) (norm_nonneg _) hB
    _ = _ := by ring

/-- Forward Paley–Wiener: compact support of the Fourier transform gives
an entire extension of exponential type. -/
theorem paleyWiener_forward {f : ℝ → ℂ} (hf : Continuous f) (hdec : ModerateDecrease f)
    {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ t ∉ Icc (-M) M, 𝓕 f t = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = f x) ∧
      ∃ A > 0, ∀ z, ‖F z‖ ≤ A * Real.exp (2 * Real.pi * M * ‖z‖) := by
  have hfi := integrable_of_moderateDecrease hf hdec
  have hFc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfi
  have hFs : HasCompactSupport (𝓕 f) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun t ht => by_contra fun hn => ht (hs t hn))
  have hFi : Integrable (𝓕 f) := hFc.integrable_of_hasCompactSupport hFs
  refine ⟨bandlimitedExtension (𝓕 f) M, bandlimitedExtension_entire hFc M, ?_, ?_⟩
  · intro x
    have h := congrFun (hf.fourierInv_fourier_eq hfi hFi) x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
    rw [bandlimitedExtension, ← integral_indicator measurableSet_Icc, ← h]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : t ∈ Icc (-M) M
    · rw [indicator_of_mem ht, inverseKernel, smul_eq_mul, mul_comm (𝓕 f t)]
      congr 2
      push_cast
      ring
    · simp [indicator_of_notMem ht, hs t ht]
  · let B : ℝ := ∫ t : ℝ, ‖f t‖
    have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
    refine ⟨1 + B * volume.real (Icc (-M) M), by positivity, fun z => ?_⟩
    exact (bandlimitedExtension_bound hM hB (fun t _ => fourier_bounded f t) z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

end SteinShakarchi.Chapter04
