module
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Munkres, Analysis on Manifolds, Chapter 7

Oriented coordinate integrals, the signed box formula for exterior derivatives,
and rectangular versions of the classical integral theorems.
-/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace Munkres.Chapter07

section Orientation

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- The determinant sign test for two frames to define the same orientation (§34). -/
theorem same_orientation_iff_det_pos (a b : Module.Basis ι ℝ E) :
    a.orientation = b.orientation ↔ 0 < a.det b :=
  a.orientation_eq_iff_det_pos b

/-- A linear equivalence preserves the frame orientation iff its determinant is positive. -/
theorem preserves_orientation (b : Module.Basis ι ℝ E) (L : E ≃ₗ[ℝ] E) :
    (b.map L).orientation = b.orientation ↔ 0 < LinearMap.det (L : E →ₗ[ℝ] E) :=
  b.orientation_comp_linearEquiv_eq_iff_det_pos L

/-- A linear equivalence reverses the frame orientation iff its determinant is negative. -/
theorem reverses_orientation (b : Module.Basis ι ℝ E) (L : E ≃ₗ[ℝ] E) :
    (b.map L).orientation = -b.orientation ↔ LinearMap.det (L : E →ₗ[ℝ] E) < 0 :=
  b.orientation_comp_linearEquiv_eq_neg_iff_det_neg L

/-- The top-degree evaluation identity used in Theorem 36.1. -/
theorem top_form_eval (b : Module.Basis ι ℝ E) (w : E [⋀^ι]→ₗ[ℝ] ℝ) (v : ι → E) :
    w v = w b * b.det v := by
  conv_lhs => rw [w.eq_smul_basis_det b]
  rfl

end Orientation

section Parametrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- The sign rule in Theorem 33.1 at the level of the top-degree chart
coefficient. The coefficient transforms by the determinant, while the
change-of-variables measure transforms by its absolute value. -/
theorem signed_chart_change {s : Set E} {g : E → E} {D : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hg : InjOn g s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt g (D x) s x)
    (f : E → ℝ) (ε : ℝ) (hε : ∀ x ∈ s, (D x).det = ε * |(D x).det|) :
    (∫ x in s, (D x).det * f (g x) ∂μ) = ε * (∫ y in g '' s, f y ∂μ) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs hd hg, ← integral_const_mul]
  apply setIntegral_congr_fun hs
  intro x hx
  change (D x).det * f (g x) = ε * (|(D x).det| • f (g x))
  exact (congrArg (fun d => d * f (g x)) (hε x hx)).trans (mul_assoc ..)

/-- The integrability equivalence of Theorem 33.1 at the chart-coefficient level. -/
theorem signed_chart_integrable_iff {s : Set E} {g : E → E} {D : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hg : InjOn g s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt g (D x) s x)
    (f : E → ℝ) {ε : ℝ} (hne : ε ≠ 0) (hε : ∀ x ∈ s, (D x).det = ε * |(D x).det|) :
    IntegrableOn (fun x => (D x).det * f (g x)) s μ ↔ IntegrableOn f (g '' s) μ := by
  let q : E → ℝ := fun x => |(D x).det| • f (g x)
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hd hg f]
  change IntegrableOn (fun x => (D x).det * f (g x)) s μ ↔ IntegrableOn q s μ
  have he : EqOn (fun x => (D x).det * f (g x)) (fun x => ε * q x) s := by
    intro x hx
    exact (congrArg (fun d => d * f (g x)) (hε x hx)).trans (mul_assoc ..)
  constructor
  · intro h
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne) q).mp
      (h.congr_fun he hs)
  · intro h
    have hq : IntegrableOn (fun x => ε * q x) s μ :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne) q).mpr h
    exact hq.congr_fun he.symm hs

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
/-- Linearity of an oriented chart coefficient integral, the local step of Theorem 35.1. -/
theorem chart_integral_linear {s : Set E} {f g : E → ℝ}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) (a b : ℝ) :
    (∫ x in s, a * f x + b * g x ∂μ) =
      a * (∫ x in s, f x ∂μ) + b * (∫ x in s, g x ∂μ) := by
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

end Parametrization

section Boxes

abbrev Coord (n : ℕ) := Fin n → ℝ

/-- The coordinate frame in the order used for signs on the faces. -/
noncomputable def frame (n : ℕ) (i : Fin n) : Coord n := Pi.single i 1

abbrev BoxForm (n : ℕ) := Coord (n + 1) → Coord (n + 1) [⋀^Fin n]→L[ℝ] ℝ

/-- The signed coefficient on the face with coordinate `i` omitted.
The matching upper and lower faces have opposite signs. -/
noncomputable def faceCoefficient {n : ℕ} (w : BoxForm n) (i : Fin (n + 1))
    (x : Coord (n + 1)) : ℝ :=
  (-1 : ℤ) ^ i.val • w x (i.removeNth (frame (n + 1)))

/-- The signed boundary integral on a box in increasing coordinate order. -/
noncomputable def boxBoundaryIntegral {n : ℕ} (a b : Coord (n + 1)) (w : BoxForm n) : ℝ :=
  ∑ i : Fin (n + 1),
    ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      faceCoefficient w i (i.insertNth (b i) y)) -
    ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      faceCoefficient w i (i.insertNth (a i) y))

/-- The top-degree coefficient of the exterior derivative is the divergence
of the signed face coefficients. -/
theorem exterior_coefficient_eq_divergence {n : ℕ} {w : BoxForm n} {x : Coord (n + 1)}
    (hw : DifferentiableAt ℝ w x) :
    extDeriv w x (frame (n + 1)) =
      ∑ i, fderiv ℝ (faceCoefficient w i) x (frame (n + 1) i) := by
  rw [extDeriv_apply hw]
  apply Finset.sum_congr rfl
  intro i _
  unfold faceCoefficient
  let c : ℤ := (-1) ^ i.val
  let f : Coord (n + 1) → ℝ := fun y => w y (i.removeNth (frame (n + 1)))
  change c • (fderiv ℝ f x) (frame (n + 1) i) =
    (fderiv ℝ (c • f) x) (frame (n + 1) i)
  have hf : DifferentiableAt ℝ f x := hw.continuousAlternatingMap_apply_const _
  rw [fderiv_const_smul hf c]
  rfl

/-- Stokes' formula on coordinate boxes, expressed by evaluating the exterior
derivative on the coordinate frame and integrating all signed faces.
This is a box result with corners, formulated independently of manifold
boundary integration. -/
theorem stokes_box {n : ℕ} (a b : Coord (n + 1)) (hab : a ≤ b) (w : BoxForm n)
    (hc : ∀ i, ContinuousOn (faceCoefficient w i) (Icc a b))
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ w x)
    (hi : IntegrableOn (fun x => extDeriv w x (frame (n + 1))) (Icc a b)) :
    (∫ x in Icc a b, extDeriv w x (frame (n + 1))) = boxBoundaryIntegral a b w := by
  have he : EqOn (fun x => extDeriv w x (frame (n + 1)))
      (fun x => ∑ i, fderiv ℝ (faceCoefficient w i) x (frame (n + 1) i)) (Icc a b) :=
    fun x hx => exterior_coefficient_eq_divergence (hd x hx)
  rw [setIntegral_congr_fun measurableSet_Icc he]
  have hig := hi.congr_fun he measurableSet_Icc
  have hder (x : Coord (n + 1))
      (hx : x ∈ (Set.pi univ (fun i => Ioo (a i) (b i))) \ (∅ : Set (Coord (n + 1)))) (i : Fin (n + 1)) :
      HasFDerivAt (faceCoefficient w i) (fderiv ℝ (faceCoefficient w i) x) x := by
    have hbox : x ∈ Icc a b := by
      have hcoord := hx.1
      exact ⟨fun j => ((mem_pi.mp hcoord) j (mem_univ j)).1.le,
        fun j => ((mem_pi.mp hcoord) j (mem_univ j)).2.le⟩
    have hf := (hd x hbox).continuousAlternatingMap_apply_const (i.removeNth (frame (n + 1)))
    exact (hf.const_smul ((-1 : ℤ) ^ i.val)).hasFDerivAt
  exact integral_divergence_of_hasFDerivAt_off_countable' a b hab (faceCoefficient w)
    (fun i x => fderiv ℝ (faceCoefficient w i) x) ∅ countable_empty hc hder hig

/-- The single-lower-face specialization used in Lemma 37.1.
Every upper-face coefficient vanishes, and all but the selected lower face vanish. -/
theorem stokes_box_one_lower_face {n : ℕ} (a b : Coord (n + 1)) (hab : a ≤ b)
    (w : BoxForm n) (j : Fin (n + 1))
    (hc : ∀ i, ContinuousOn (faceCoefficient w i) (Icc a b))
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ w x)
    (hi : IntegrableOn (fun x => extDeriv w x (frame (n + 1))) (Icc a b))
    (hu : ∀ i y, y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
      faceCoefficient w i (i.insertNth (b i) y) = 0)
    (hl : ∀ i ≠ j, ∀ y, y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
      faceCoefficient w i (i.insertNth (a i) y) = 0) :
    (∫ x in Icc a b, extDeriv w x (frame (n + 1))) =
      -(∫ y in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
        faceCoefficient w j (j.insertNth (a j) y)) := by
  rw [stokes_box a b hab w hc hd hi, boxBoundaryIntegral, Finset.sum_eq_single j]
  · rw [setIntegral_congr_fun measurableSet_Icc (hu j), integral_zero, zero_sub]
  · intro i _ hij
    rw [setIntegral_congr_fun measurableSet_Icc (hu i),
      setIntegral_congr_fun measurableSet_Icc (hl i hij), integral_zero, sub_self]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- The divergence theorem of §38 on a rectangular box. -/
theorem divergence_box {n : ℕ} (a b : Coord (n + 1)) (hab : a ≤ b)
    (F : Coord (n + 1) → Coord (n + 1)) (D : Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord (n + 1))
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Set.pi univ (fun i => Ioo (a i) (b i)), HasFDerivAt F (D x) x)
    (hi : IntegrableOn (fun x => ∑ i, D x (frame (n + 1) i) i) (Icc a b)) :
    (∫ x in Icc a b, ∑ i, D x (frame (n + 1) i) i) =
      ∑ i : Fin (n + 1),
        ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) y) i) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) y) i) :=
  integral_divergence_of_hasFDerivAt_off_countable a b hab F D ∅ countable_empty hc
    (fun x hx => hd x hx.1) hi

end Boxes

/-- Green's theorem on a rectangle, with counterclockwise boundary orientation. -/
theorem green_rectangle {a b : ℝ × ℝ} (hab : a ≤ b) {P Q : ℝ × ℝ → ℝ}
    {DP DQ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hp : ContinuousOn P (Icc a b)) (hq : ContinuousOn Q (Icc a b))
    (hdp : ∀ z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, HasFDerivAt P (DP z) z)
    (hdq : ∀ z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, HasFDerivAt Q (DQ z) z)
    (hi : IntegrableOn (fun z => DQ z (1, 0) - DP z (0, 1)) (Icc a b)) :
    (∫ z in Icc a b, DQ z (1, 0) - DP z (0, 1)) =
      (∫ x in a.1..b.1, P (x, a.2)) + (∫ y in a.2..b.2, Q (b.1, y)) -
      (∫ x in a.1..b.1, P (x, b.2)) - (∫ y in a.2..b.2, Q (a.1, y)) := by
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le Q (-P) DQ (-DP) a b hab
    hq hp.neg hdq (fun z hz => (hdp z hz).neg) (by simpa [sub_eq_add_neg] using hi)
  simp only [Pi.neg_apply, neg_apply, ← sub_eq_add_neg,
    intervalIntegral.integral_neg] at h
  rw [h]
  ring

/-- The interval version of Stokes' theorem in dimension one, Theorem 37.4. -/
theorem stokes_interval {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ}
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hi : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi

/-- The gradient theorem on a parametrized path, in the interval-integral form. -/
theorem gradient_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → E} {v : ℝ → E} {F : E → ℝ}
    (hc : ContinuousOn (F ∘ γ) (Icc a b))
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (hF : ∀ t ∈ Ioo a b, DifferentiableAt ℝ F (γ t))
    (hi : IntervalIntegrable (fun t => fderiv ℝ F (γ t) (v t)) volume a b) :
    (∫ t in a..b, fderiv ℝ F (γ t) (v t)) = F (γ b) - F (γ a) :=
  stokes_interval hab hc
    (fun t ht => (hF t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht)) hi

end Munkres.Chapter07
