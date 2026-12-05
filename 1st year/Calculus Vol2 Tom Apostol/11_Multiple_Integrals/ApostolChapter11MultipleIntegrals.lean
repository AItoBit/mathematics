import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Ring

/-!
# Apostol, Calculus II, Chapter 11: multiple integrals

Bochner-integral versions of selected results on rectangles, Green's theorem
on a rectangle, and the Jacobian change-of-variables formula.
-/

namespace Apostol.Chapter11.MultipleIntegrals

open MeasureTheory Set

/-- A scalar function continuous on a closed rectangle is integrable there
(cf. Theorem 11.6). -/
theorem continuousOn_integrableOn_rectangle {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    IntegrableOn f (Icc a b ×ˢ Icc c d) :=
  hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Fubini's formula for a continuous scalar function on a closed rectangle
(cf. Theorems 11.5 and 11.6). -/
theorem integral_rectangle_eq_iterated {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    (∫ z in Icc a b ×ˢ Icc c d, f z) = ∫ x in Icc a b, ∫ y in Icc c d, f (x, y) :=
  setIntegral_prod f (continuousOn_integrableOn_rectangle hf)

/-- For a separable integrand the double integral factors as a product. -/
theorem integral_rectangle_separable (f g : ℝ → ℝ) (a b c d : ℝ) :
    (∫ z in Icc a b ×ˢ Icc c d, f z.1 * g z.2) =
      (∫ x in Icc a b, f x) * (∫ y in Icc c d, g y) :=
  setIntegral_prod_mul f g (Icc a b) (Icc c d)

/-- Green's circulation formula on a rectangle (Theorem 11.10, rectangular
case). The four edge integrals are ordered counterclockwise from the bottom. -/
theorem green_rectangle (P Q : ℝ × ℝ → ℝ) (DP DQ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ)
    {a b : ℝ × ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hDP : ∀ z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, HasFDerivAt P (DP z) z)
    (hDQ : ∀ z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, HasFDerivAt Q (DQ z) z)
    (hi : IntegrableOn (fun z => DQ z (1, 0) - DP z (0, 1)) (Icc a b)) :
    (∫ z in Icc a b, DQ z (1, 0) - DP z (0, 1)) =
      (∫ x in a.1..b.1, P (x, a.2)) + (∫ y in a.2..b.2, Q (b.1, y)) -
        (∫ x in a.1..b.1, P (x, b.2)) - (∫ y in a.2..b.2, Q (a.1, y)) := by
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le Q (fun z => -P z)
    DQ (fun z => -DP z) a b hab hQ hP.neg hDQ (fun z hz => (hDP z hz).neg)
    (by simpa only [ContinuousLinearMap.neg_apply, ← sub_eq_add_neg] using hi)
  simp only [ContinuousLinearMap.neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg] at h
  rw [h]
  ring

/-- The absolute-Jacobian formula in finite dimension (§11.32), using the
same additive Haar measure in the source and target. -/
theorem integral_change_of_variables {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {s : Set E} {T : E → E} {DT : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hDT : ∀ x ∈ s, HasFDerivWithinAt T (DT x) s x)
    (hT : InjOn T s) (g : E → ℝ) :
    (∫ y in T '' s, g y ∂μ) = ∫ x in s, |(DT x).det| * g (T x) ∂μ := by
  simpa only [smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul μ hs hDT hT g

end Apostol.Chapter11.MultipleIntegrals
