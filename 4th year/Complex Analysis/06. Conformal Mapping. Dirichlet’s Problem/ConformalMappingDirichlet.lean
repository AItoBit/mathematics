import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

/-! # Ahlfors, Complex Analysis, Chapter 6

An elementary conformal mapping estimate and closure properties of the
submean inequality used in the Dirichlet problem.
-/

open Metric Set
open scoped Real

namespace Ahlfors.Chapter06

/-- The Cayley expression sends the right half-plane into the unit disc. -/
theorem cayley_mem_unit_disc {z : ℂ} (hz : 0 < z.re) :
    (z - 1) / (z + 1) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_div]
  have hs : ‖z - 1‖ ^ 2 < ‖z + 1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, add_zero, sub_zero]
    nlinarith
  have hlt : ‖z - 1‖ < ‖z + 1‖ := by
    by_contra! h
    nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
  exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)).mpr hlt

/-- The Schwarz inequalities in both directions make an inverse pair of disc
maps fixing the origin preserve the modulus. -/
theorem disk_inverse_preserves_norm {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (fm : MapsTo f (ball 0 1) (ball 0 1)) (gm : MapsTo g (ball 0 1) (ball 0 1))
    (f0 : f 0 = 0) (g0 : g 0 = 0) (hgf : LeftInvOn g f (ball 0 1))
    (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ = ‖z‖ := by
  apply le_antisymm (Complex.norm_le_norm_of_mapsTo_ball_self hf fm f0 (mem_ball_zero_iff.mp hz))
  have h := Complex.norm_le_norm_of_mapsTo_ball_self hg gm g0 (mem_ball_zero_iff.mp (fm hz))
  rwa [hgf hz] at h

/-- The submean inequality of Section 4, with the positive normalization
factor moved to the left side. -/
def SubmeanOn (v : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ z r, 0 < r → closedBall z r ⊆ U →
    (2 * π) * v z ≤ ∫ θ in (0 : ℝ)..(2 * π), v (circleMap z r θ)

/-- The submean inequality is closed under addition. -/
theorem submean_add {u v : ℂ → ℝ} {U : Set ℂ} (hu : SubmeanOn u U)
    (hv : SubmeanOn v U) (cu : Continuous u) (cv : Continuous v) :
    SubmeanOn (fun z ↦ u z + v z) U := by
  intro z r hr hU
  dsimp only
  rw [mul_add]
  rw [show (∫ θ in (0 : ℝ)..(2 * π), u (circleMap z r θ) + v (circleMap z r θ)) = _ from intervalIntegral.integral_add
    ((cu.comp (continuous_circleMap z r)).intervalIntegrable _ _)
    ((cv.comp (continuous_circleMap z r)).intervalIntegrable _ _)]
  exact add_le_add (hu z r hr hU) (hv z r hr hU)

/-- The pointwise maximum of two continuous functions satisfying the submean
inequality also satisfies it. -/
theorem submean_max {u v : ℂ → ℝ} {U : Set ℂ} (hu : SubmeanOn u U)
    (hv : SubmeanOn v U) (cu : Continuous u) (cv : Continuous v) :
    SubmeanOn (fun z ↦ max (u z) (v z)) U := by
  intro z r hr hU
  dsimp only
  have hπ : 0 ≤ 2 * π := by positivity
  have hi := ((cu.max cv).comp (continuous_circleMap z r)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * π)
  rcases le_total (u z) (v z) with h | h
  · rw [max_eq_right h]
    exact (hv z r hr hU).trans (intervalIntegral.integral_mono_on hπ
      ((cv.comp (continuous_circleMap z r)).intervalIntegrable _ _) hi
      (fun _ _ ↦ le_max_right _ _))
  · rw [max_eq_left h]
    exact (hu z r hr hU).trans (intervalIntegral.integral_mono_on hπ
      ((cu.comp (continuous_circleMap z r)).intervalIntegrable _ _) hi
      (fun _ _ ↦ le_max_left _ _))

/-- Section 4.1, Exercise 5, for continuous functions satisfying the
submean characterization, with a continuous uniform limit. -/
theorem submean_uniform_limit {U : Set ℂ} {v : ℂ → ℝ} {F : ℕ → ℂ → ℝ}
    (h : TendstoUniformlyOn F v Filter.atTop U) (hv : Continuous v)
    (hc : ∀ n, Continuous (F n)) (hs : ∀ n, SubmeanOn (F n) U) :
    SubmeanOn v U := by
  intro z r hr hU
  let B : ℝ := 2 * π
  have hB : 0 < B := by dsimp [B]; positivity
  change B * v z ≤ ∫ θ in (0 : ℝ)..B, v (circleMap z r θ)
  by_contra! hbad
  let A := ∫ θ in (0 : ℝ)..B, v (circleMap z r θ)
  let ε := (B * v z - A) / (4 * B)
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h ε he).exists
  have hz := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using (hn z (hU (mem_closedBall_self hr.le))) : |v z - F n z| < ε)
  have hvI := (hv.comp (continuous_circleMap z r)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 B
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ ε) MeasureTheory.volume 0 B :=
    continuous_const.intervalIntegrable _ _
  have hI : (∫ θ in (0 : ℝ)..B, F n (circleMap z r θ)) ≤ A + B * ε := by
    calc
      _ ≤ ∫ θ in (0 : ℝ)..B, v (circleMap z r θ) + ε := by
        apply intervalIntegral.integral_mono_on hB.le
          (((hc n).comp (continuous_circleMap z r)).intervalIntegrable _ _)
          (hvI.add hconst)
        intro θ _
        have ht : circleMap z r θ ∈ closedBall z r := by
          apply sphere_subset_closedBall
          simp [circleMap_mem_sphere', abs_of_pos hr]
        have hθ := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using (hn _ (hU ht)) : |v (circleMap z r θ) - F n (circleMap z r θ)| < ε)
        change F n (circleMap z r θ) ≤ v (circleMap z r θ) + ε
        linarith [hθ.2]
      _ = _ := by
        rw [show (∫ θ in (0 : ℝ)..B, v (circleMap z r θ) + ε) = _ from
          intervalIntegral.integral_add hvI hconst]
        simp [A, smul_eq_mul]
  have hl := (hs n z r hr hU).trans hI
  have hh := mul_le_mul_of_nonneg_left hz.1.le hB.le
  have heq : ε * (4 * B) = B * v z - A :=
    (div_mul_cancel₀ _ (by positivity))
  change B * F n z ≤ A + B * ε at hl
  nlinarith [mul_pos hB he]

end Ahlfors.Chapter06
