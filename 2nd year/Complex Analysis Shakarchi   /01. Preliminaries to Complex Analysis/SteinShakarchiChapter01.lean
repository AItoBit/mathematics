import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Calculus.MeanValue

/-! # Stein and Shakarchi, Chapter 1: Preliminaries to Complex Analysis -/

open Set Filter FormalMultilinearSeries
open scoped Topology NNReal ENNReal BigOperators

namespace SteinShakarchi.Chapter01

theorem complex_complete : CompleteSpace ℂ := inferInstance

theorem complex_compact_iff_closed_bounded (s : Set ℂ) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

theorem complex_compact_iff_sequences (s : Set ℂ) :
    IsCompact s ↔ IsSeqCompact s :=
  isCompact_iff_isSeqCompact

theorem complex_compact_iff_finite_subcover (s : Set ℂ) :
    IsCompact s ↔ ∀ {ι : Type} (U : ι → Set ℂ), (∀ i, IsOpen (U i)) →
      s ⊆ ⋃ i, U i → ∃ t : Finset ι, s ⊆ ⋃ i ∈ t, U i :=
  isCompact_iff_finite_subcover

theorem nested_compact_nonempty (s : ℕ → Set ℂ) (hdec : ∀ i, s (i + 1) ⊆ s i)
    (hne : ∀ i, (s i).Nonempty) (hc : ∀ i, IsCompact (s i)) :
    (⋂ i, s i).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s hdec hne
    (hc 0) (fun i => (hc i).isClosed)

theorem compact_continuous_bounded_uniform {s : Set ℂ} {f : ℂ → ℂ}
    (hs : IsCompact s) (hf : ContinuousOn f s) :
    Bornology.IsBounded (f '' s) ∧ UniformContinuousOn f s :=
  ⟨(hs.image_of_continuousOn hf).isBounded, hs.uniformContinuousOn_of_continuous hf⟩

section Derivatives

variable {f g : ℂ → ℂ} {z df dg : ℂ}

theorem complex_deriv_add (hf : HasDerivAt f df z) (hg : HasDerivAt g dg z) :
    HasDerivAt (fun w => f w + g w) (df + dg) z :=
  hf.add hg

theorem complex_deriv_mul (hf : HasDerivAt f df z) (hg : HasDerivAt g dg z) :
    HasDerivAt (fun w => f w * g w) (df * g z + f z * dg) z :=
  hf.mul hg

theorem complex_deriv_div (hf : HasDerivAt f df z) (hg : HasDerivAt g dg z) (hn : g z ≠ 0) :
    HasDerivAt (fun w => f w / g w) ((df * g z - f z * dg) / (g z) ^ 2) z :=
  hf.div hg hn

theorem complex_deriv_comp (hf : HasDerivAt f df z) (hg : HasDerivAt g dg (f z)) :
    HasDerivAt (g ∘ f) (dg * df) z :=
  hg.comp z hf

/-- The Cauchy–Riemann condition, expressed as complex linearity of the real derivative. -/
theorem cauchyRiemann_iff :
    DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧
      fderiv ℝ f z Complex.I = Complex.I • fderiv ℝ f z 1 :=
  differentiableAt_complex_iff_differentiableAt_real

theorem cauchyRiemann_coordinates :
    DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧
      (fderiv ℝ f z 1).re = (fderiv ℝ f z Complex.I).im ∧
      (fderiv ℝ f z 1).im = -(fderiv ℝ f z Complex.I).re := by
  rw [cauchyRiemann_iff, Complex.ext_iff]
  simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add]
  constructor
  · rintro ⟨h, hr, hi⟩
    exact ⟨h, hi.symm, by rw [hr, neg_neg]⟩
  · rintro ⟨h, hr, hi⟩
    exact ⟨h, by rw [hi, neg_neg], hr.symm⟩

theorem cauchyRiemann_derivative (hf : DifferentiableAt ℂ f z) :
    deriv f z = fderiv ℝ f z 1 :=
  complexOfReal_deriv (cauchyRiemann_iff.mp hf).1 (cauchyRiemann_iff.mp hf).2

theorem constant_of_deriv_zero {s : Set ℂ} (hs : IsOpen s) (hc : IsPreconnected s)
    (hf : DifferentiableOn ℂ f s) (hz : z ∈ s) (hd : ∀ w ∈ s, deriv f w = 0) :
    ∀ w ∈ s, f w = f z := by
  apply hs.eqOn_of_deriv_eq hc hf (differentiableOn_const (f z)) (x := z)
  · intro w hw
    simpa using hd w hw
  · exact hz
  · rfl

end Derivatives

/-- The scalar series converges absolutely inside its power-series radius. -/
theorem powerSeries_abs_summable (a : ℕ → ℂ) {z : ℂ}
    (hz : z ∈ Metric.eball 0 (ofScalars ℂ a).radius) :
    Summable (fun n => ‖a n * z ^ n‖) := by
  simpa only [ofScalars_apply_eq, smul_eq_mul] using (ofScalars ℂ a).summable_norm_apply hz

/-- The terms fail to tend to zero outside the convergence radius. -/
theorem powerSeries_not_summable (a : ℕ → ℂ) {z : ℂ}
    (hz : (ofScalars ℂ a).radius < ‖z‖₊) :
    ¬ Summable (fun n => a n * z ^ n) := by
  intro hs
  apply not_le_of_gt hz
  apply (ofScalars ℂ a).le_radius_of_tendsto (r := ‖z‖₊)
  simpa [ofScalars_norm, norm_mul, norm_pow] using hs.tendsto_atTop_zero.norm

/-- The Cauchy–Hadamard formula, with extended nonnegative radii. -/
theorem powerSeries_radius_inv (a : ℕ → ℂ) :
    (ofScalars ℂ a).radius⁻¹ =
      limsup (fun n : ℕ => ((‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop := by
  have h (n : ℕ) : ‖ofScalars ℂ a n‖₊ = ‖a n‖₊ := by
    apply Subtype.ext
    exact ofScalars_norm ℂ a n
  simpa only [h] using (ofScalars ℂ a).radius_inv_eq_limsup

theorem powerSeries_analytic (a : ℕ → ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' n, a n * z ^ n)
      (Metric.eball 0 (ofScalars ℂ a).radius) := by
  rw [show (fun z : ℂ => ∑' n, a n * z ^ n) = (ofScalars ℂ a).sum from
    funext fun z => by simpa only [ofScalarsSum, smul_eq_mul] using (ofScalars_sum_eq a z).symm]
  exact (ofScalars ℂ a).analyticOnNhd

theorem powerSeries_holomorphic (a : ℕ → ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' n, a n * z ^ n)
      (Metric.eball 0 (ofScalars ℂ a).radius) :=
  (powerSeries_analytic a).differentiableOn

theorem powerSeries_smooth (a : ℕ → ℂ) :
    ContDiffOn ℂ ⊤ (fun z : ℂ => ∑' n, a n * z ^ n)
      (Metric.eball 0 (ofScalars ℂ a).radius) :=
  (powerSeries_analytic a).contDiffOn_of_completeSpace

section Integration

/-- The integral of `f(z) dz` along a differentiable parametrization. -/
noncomputable def contourIntegral (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, f (γ t) * deriv γ t

theorem contourIntegral_add (f g : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ)
    (hf : IntervalIntegrable (fun t => f (γ t) * deriv γ t) MeasureTheory.volume a b)
    (hg : IntervalIntegrable (fun t => g (γ t) * deriv γ t) MeasureTheory.volume a b) :
    contourIntegral (fun z => f z + g z) γ a b =
      contourIntegral f γ a b + contourIntegral g γ a b := by
  simpa only [contourIntegral, add_mul] using intervalIntegral.integral_add hf hg

theorem contourIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    contourIntegral (fun z => c * f z) γ a b = c * contourIntegral f γ a b := by
  simp only [contourIntegral, mul_assoc, intervalIntegral.integral_const_mul]

theorem contourIntegral_reverse_limits (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    contourIntegral f γ b a = -contourIntegral f γ a b :=
  intervalIntegral.integral_symm a b

/-- The ML estimate for a parametrized contour. -/
theorem contourIntegral_norm_le (f : ℂ → ℂ) (γ : ℝ → ℂ) {a b M : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun t => f (γ t) * deriv γ t) MeasureTheory.volume a b)
    (hγ : IntervalIntegrable (fun t => ‖deriv γ t‖) MeasureTheory.volume a b)
    (hM : ∀ t ∈ Icc a b, ‖f (γ t)‖ ≤ M) :
    ‖contourIntegral f γ a b‖ ≤ M * ∫ t in a..b, ‖deriv γ t‖ := by
  calc
    _ ≤ ∫ t in a..b, ‖f (γ t) * deriv γ t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..b, M * ‖deriv γ t‖ :=
      intervalIntegral.integral_mono_on hab hf.norm (hγ.const_mul M) fun t ht => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _)
    _ = _ := intervalIntegral.integral_const_mul M _

/-- Theorem 3.2 for a smooth parametrization whose derivative is integrable
after multiplication by the integrand. -/
theorem contourIntegral_primitive (F f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ)
    (hF : ∀ t ∈ uIcc a b, HasDerivAt F (f (γ t)) (γ t))
    (hγ : ∀ t ∈ uIcc a b, DifferentiableAt ℝ γ t)
    (hi : IntervalIntegrable (fun t => f (γ t) * deriv γ t) MeasureTheory.volume a b) :
    contourIntegral f γ a b = F (γ b) - F (γ a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ γ) _ hi
  intro t ht
  exact (hF t ht).comp t (hγ t ht).hasDerivAt

theorem contourIntegral_primitive_closed (F f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ)
    (hF : ∀ t ∈ uIcc a b, HasDerivAt F (f (γ t)) (γ t))
    (hγ : ∀ t ∈ uIcc a b, DifferentiableAt ℝ γ t)
    (hi : IntervalIntegrable (fun t => f (γ t) * deriv γ t) MeasureTheory.volume a b)
    (hc : γ b = γ a) : contourIntegral f γ a b = 0 := by
  rw [contourIntegral_primitive F f γ a b hF hγ hi, hc, sub_self]

/-- A finite chain of smooth pieces telescopes when consecutive endpoints agree. -/
theorem piecewiseContour_primitive (F f : ℂ → ℂ) (γ : ℕ → ℝ → ℂ)
    (a b : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ)
    (ha : ∀ i < n, γ i (a i) = z i) (hb : ∀ i < n, γ i (b i) = z (i + 1))
    (hF : ∀ i < n, ∀ t ∈ uIcc (a i) (b i), HasDerivAt F (f (γ i t)) (γ i t))
    (hγ : ∀ i < n, ∀ t ∈ uIcc (a i) (b i), DifferentiableAt ℝ (γ i) t)
    (hi : ∀ i < n, IntervalIntegrable (fun t => f (γ i t) * deriv (γ i) t)
      MeasureTheory.volume (a i) (b i)) :
    (∑ i ∈ Finset.range n, contourIntegral f (γ i) (a i) (b i)) = F (z n) - F (z 0) := by
  calc
    _ = ∑ i ∈ Finset.range n, (F (z (i + 1)) - F (z i)) := by
      apply Finset.sum_congr rfl
      intro i h
      have hn := Finset.mem_range.mp h
      rw [contourIntegral_primitive F f _ _ _ (hF i hn) (hγ i hn) (hi i hn), ha i hn, hb i hn]
    _ = _ := Finset.sum_range_sub (F ∘ z) n

end Integration
end SteinShakarchi.Chapter01
