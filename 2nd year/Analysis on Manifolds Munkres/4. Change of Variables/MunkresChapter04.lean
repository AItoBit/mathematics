module
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Munkres, Analysis on Manifolds, Chapter 4

Selected results from §§16–20, using Mathlib's Bochner and Haar integration.
-/

public section

open Set MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology ContDiff Manifold ENNReal

namespace Munkres.Chapter04

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lemma 16.1, generalized from rectangle interiors to open sets. -/
theorem smooth_positive_on_open {U : Set E} (hU : IsOpen U) :
    ∃ f : E → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      (∀ x ∈ U, 0 < f x) ∧ (∀ x ∉ U, f x = 0) := by
  obtain ⟨f, hf, hr, hs, _⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ENat)) hU isClosed_empty (empty_subset U)
  refine ⟨f, hf, ?_, ?_⟩
  · intro x hx
    have hn : f x ≠ 0 := by
      have hm : x ∈ Function.support f := hs.symm ▸ hx
      exact hm
    exact lt_of_le_of_ne (hr (mem_range_self x)).1 hn.symm
  · intro x hx
    exact Function.notMem_support.mp (fun h => hx (hs ▸ h))

/-- A smooth partition subordinate to an open cover of a closed set,
in the Mathlib formulation related to Theorem 16.3. -/
theorem smooth_partition {ι : Type*} {s : Set E} (hs : IsClosed s)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hcover : s ⊆ ⋃ i, U i) :
    ∃ p : SmoothPartitionOfUnity ι (𝓘(ℝ, E)) E s, p.IsSubordinate U :=
  SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E)) hs U ho hcover

/-- Theorem 17.1, substitution in the oriented interval integral. -/
theorem interval_substitution {a b : ℝ} {g g' f : ℝ → ℝ}
    (hg : ContinuousOn g (uIcc a b))
    (hd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt g (g' x) x)
    (hc : ContinuousOn g' (uIcc a b)) (hf : ContinuousOn f (g '' uIcc a b)) :
    (∫ x in a..b, f (g x) * g' x) = ∫ y in g a..g b, f y := by
  simpa only [smul_eq_mul, Function.comp_apply, mul_comm] using
    intervalIntegral.integral_deriv_smul_comp'' hg
      (fun x hx => (hd x hx).hasDerivWithinAt) hc hf

section Jacobian

variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

/-- Theorem 17.2 and Lemmas 19.1–19.2 in the Bochner model. This version
requires injectivity and a derivative on a measurable set. -/
theorem change_of_variables {s : Set E} {g : E → E} {D : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hg : InjOn g s)
    (hD : ∀ x ∈ s, HasFDerivWithinAt g (D x) s x) (f : E → ℝ) :
    (IntegrableOn f (g '' s) μ ↔ IntegrableOn (fun x => f (g x) * |(D x).det|) s μ) ∧
    ((∫ y in g '' s, f y ∂μ) = ∫ x in s, f (g x) * |(D x).det| ∂μ) := by
  constructor
  · simpa only [smul_eq_mul, mul_comm] using
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hD hg f
  · simpa only [smul_eq_mul, mul_comm] using
      integral_image_eq_integral_abs_det_fderiv_smul μ hs hD hg f

/-- The change-of-variables formula on the source and target of an open
partial homeomorphism, with the derivative written as `fderiv`. -/
theorem change_of_variables_open {g : OpenPartialHomeomorph E E}
    (hg : ContDiffOn ℝ 1 g g.source) (f : E → ℝ) :
    (IntegrableOn f g.target μ ↔
      IntegrableOn (fun x => f (g x) * |(fderiv ℝ g x).det|) g.source μ) ∧
    ((∫ y in g.target, f y ∂μ) = ∫ x in g.source, f (g x) * |(fderiv ℝ g x).det| ∂μ) := by
  rw [← g.image_source_eq_target]
  exact change_of_variables μ g.open_source.measurableSet g.injOn
    (fun x hx => (hg.contDiffAt (g.open_source.mem_nhds hx)).differentiableAt_one.hasFDerivAt.hasFDerivWithinAt) f

/-- Lemma 18.1, without needing continuity of the derivative. -/
theorem differentiable_image_null {s : Set E} {g : E → E}
    (hg : DifferentiableOn ℝ g s) (hs : μ s = 0) : μ (g '' s) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hg hs

/-- The set-measure form of the Jacobian formula. -/
theorem measure_image {s : Set E} {g : E → E} {D : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hg : InjOn g s)
    (hD : ∀ x ∈ s, HasFDerivWithinAt g (D x) s x) :
    μ (g '' s) = ∫⁻ x in s, ENNReal.ofReal |(D x).det| ∂μ :=
  (lintegral_abs_det_fderiv_eq_addHaar_image μ hs hD hg).symm

/-- Theorem 20.1, the measure scaling identity also covers singular linear maps. -/
theorem linear_image_volume (L : E →L[ℝ] E) (s : Set E) :
    μ (L '' s) = ENNReal.ofReal |L.det| * μ s :=
  addHaar_image_continuousLinearMap μ L s

end Jacobian

section LocalTopology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The interior identity of Theorem 18.2 on an open source. -/
theorem partial_homeomorph_image_interior (e : OpenPartialHomeomorph X Y)
    {s : Set X} (hs : s ⊆ e.source) :
    e '' interior s = interior (e '' s) := by
  have htarget : e '' s ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hs hx)
  apply Subset.antisymm
  · exact interior_maximal (image_mono interior_subset)
      (e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hs))
  · intro y hy
    have hyt : y ∈ e.target := htarget (interior_subset hy)
    have hsub : e.symm '' interior (e '' s) ⊆ s := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset hz
      rw [e.left_inv (hs hx)]
      exact hx
    have hopen := e.isOpen_image_symm_of_subset_target isOpen_interior
      (interior_subset.trans htarget)
    have hx : e.symm y ∈ interior s := interior_maximal hsub hopen (mem_image_of_mem _ hy)
    exact ⟨e.symm y, hx, e.right_inv hyt⟩

/-- The frontier identity of Theorem 18.2 for a compact set in the open source. -/
theorem partial_homeomorph_image_frontier [T2Space X] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) {s : Set X} (hs : s ⊆ e.source) (hc : IsCompact s) :
    e '' frontier s = frontier (e '' s) := by
  have hi := hc.image_of_continuousOn (e.continuousOn.mono hs)
  rw [hc.isClosed.frontier_eq, hi.isClosed.frontier_eq,
    ← partial_homeomorph_image_interior e hs]
  rw [(e.injOn.mono hs).image_sdiff, inter_eq_right.mpr interior_subset]

end LocalTopology

/-- The null-frontier part of Theorem 18.2(b) in the Haar measure model. -/
theorem partial_homeomorph_image_null_frontier [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] (e : OpenPartialHomeomorph E E)
    {s : Set E} (hs : s ⊆ e.source) (hc : IsCompact s)
    (he : DifferentiableOn ℝ e e.source) (hn : μ (frontier s) = 0) :
    μ (frontier (e '' s)) = 0 := by
  rw [← partial_homeomorph_image_frontier e hs hc]
  have hfront : frontier s ⊆ e.source := by
    rw [hc.isClosed.frontier_eq]
    exact sdiff_subset.trans hs
  exact differentiable_image_null μ (he.mono hfront) hn

omit [FiniteDimensional ℝ E] in
/-- Theorem 20.2 with volume normalized by a reference basis. -/
theorem parallelepiped_volume [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) (v : ι → E) :
    b.addHaar (parallelepiped v) = ENNReal.ofReal |b.det v| :=
  addHaar_parallelepiped b v

/-- The determinant identity underlying the orientation rule in Theorem 20.3. -/
theorem frame_orientation_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι ℝ) : (C * A).det = C.det * A.det :=
  Matrix.det_mul C A

/-- Theorem 20.4(a), the product of orthogonal matrices is orthogonal. -/
theorem orthogonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A * Aᵀ = 1) (hB : B * Bᵀ = 1) :
    (A * B) * (A * B)ᵀ = 1 := by
  rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc B, hB, one_mul, hA]

/-- The absolute determinant of an orthogonal matrix is one. -/
theorem orthogonal_abs_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A * Aᵀ = 1) : |A.det| = 1 := by
  have h : A.det * A.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hA
  have hs : |A.det| * |A.det| = 1 := by rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg A.det]

/-- The volume-preservation part of Theorem 20.7 for a linear isometry equivalence. -/
theorem linear_isometry_preserves_volume {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (e : H ≃ₗᵢ[ℝ] H) :
    MeasurePreserving e :=
  e.measurePreserving

end Munkres.Chapter04
