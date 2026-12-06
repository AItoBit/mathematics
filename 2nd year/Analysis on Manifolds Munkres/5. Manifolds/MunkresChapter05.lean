module
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Munkres, Analysis on Manifolds, Chapter 5

Selected results on Gram volume, parametrizations, and manifold boundaries.
-/

@[expose] public section

open Set Function Matrix MeasureTheory
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace

namespace Munkres.Chapter05

section Volume

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Gram determinant expression for the parallelepiped volume in §21. -/
noncomputable def gramVolume (v : ι → E) : ℝ :=
  Real.sqrt (Matrix.gram ℝ v).det

/-- A tuple of independent vectors spans a parallelepiped of positive volume. -/
theorem gram_volume_pos {v : ι → E} (hv : LinearIndependent ℝ v) :
    0 < gramVolume v :=
  Real.sqrt_pos.2 (Matrix.posDef_gram_of_linearIndependent hv).det_pos

/-- Linearly dependent tuples have Gram volume zero. -/
theorem gram_volume_zero_of_dependent {v : ι → E} (hv : ¬ LinearIndependent ℝ v) :
    gramVolume v = 0 := by
  have hdet : (Matrix.gram ℝ v).det = 0 :=
    not_ne_iff.mp (fun h => hv (Matrix.det_gram_ne_zero_iff_linearIndependent.mp h))
  rw [gramVolume, hdet, Real.sqrt_zero]

/-- The Gram volume is invariant under linear isometries, as in Theorem 21.3. -/
theorem gram_volume_isometry (L : E →ₗᵢ[ℝ] F) (v : ι → E) :
    gramVolume (L ∘ v) = gramVolume v := by
  have h : Matrix.gram ℝ (L ∘ v) = Matrix.gram ℝ v := by
    ext i j
    exact L.inner_map_map (v i) (v j)
  rw [gramVolume, gramVolume, h]

/-- An orthonormal tuple has Gram volume one. -/
theorem gram_volume_orthonormal {v : ι → E} (h : Orthonormal ℝ v) :
    gramVolume v = 1 := by
  rw [gramVolume, Matrix.gram_eq_one_iff_orthonormal.mpr h, Matrix.det_one, Real.sqrt_one]

omit [DecidableEq ι] in
/-- Changing the coefficient matrix of a tuple transforms the Gram matrix by congruence. -/
theorem gram_linear_combinations (v : ι → E) (A : Matrix ι ι ℝ) :
    Matrix.gram ℝ (fun j => ∑ i, A i j • v i) = Aᵀ * Matrix.gram ℝ v * A := by
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The Gram-volume scaling used in the reparametrization argument in §22. -/
theorem gram_volume_change_coordinates (v : ι → E) (A : Matrix ι ι ℝ) :
    gramVolume (fun j => ∑ i, A i j • v i) = |A.det| * gramVolume v := by
  unfold gramVolume
  rw [gram_linear_combinations, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h : A.det * (Matrix.gram ℝ v).det * A.det =
      A.det ^ 2 * (Matrix.gram ℝ v).det := by ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Volume

section Coordinates

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Lemma 23.1 in the local `ContDiffOn` sense of Mathlib. -/
theorem smooth_within_of_local_extensions {n : ℕ∞ω} {s : Set E} {f : E → F}
    (h : ∀ x ∈ s, ∃ g : E → F, ContDiffAt ℝ n g x ∧ f =ᶠ[𝓝[s] x] g) :
    ContDiffOn ℝ n f s := by
  intro x hx
  obtain ⟨g, hg, he⟩ := h x hx
  exact hg.contDiffWithinAt.congr_of_eventuallyEq_of_mem he hx

/-- Lemma 23.2, the derivative of an extension is independent of the
extension when the domain has unique derivatives at the point. -/
theorem extension_derivative_unique {s : Set E} {x : E} (hx : x ∈ s)
    (hu : UniqueDiffWithinAt ℝ s x) {f g : E → F} {D D' : E →L[ℝ] F}
    (hf : HasFDerivAt f D x) (hg : HasFDerivAt g D' x) (he : EqOn f g s) :
    D = D' :=
  hu.eq hf.hasFDerivWithinAt (hg.hasFDerivWithinAt.congr' he hx)

/-- The topological restriction step in Lemma 23.3. -/
theorem chart_restriction_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {u : Set X}
    (ho : IsOpen u) (hu : u ⊆ e.source) :
    IsOpen (e '' u) ∧ Set.BijOn e u (e '' u) :=
  ⟨e.isOpen_image_of_subset_source ho hu,
    ⟨fun _ hx => mem_image_of_mem _ hx, e.injOn.mono hu, fun _ hy => hy⟩⟩

end Coordinates

section Boundaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

/-- Lemma 24.2 in the chart formulation of a manifold with corners. -/
theorem boundary_in_chart {n : ℕ∞ω} [IsManifold I n M] {e : OpenPartialHomeomorph M H}
    {p : M} (hn : n ≠ 0) (he : e ∈ atlas H M) (hp : p ∈ e.source) :
    I.IsBoundaryPoint p ↔ e.extend I p ∈ frontier (e.extend I).target :=
  I.isBoundaryPoint_iff_of_mem_atlas hn he hp

/-- The manifold boundary is closed for a C¹ manifold. -/
theorem manifold_boundary_closed [IsManifold I 1 M] : IsClosed (I.boundary M) :=
  I.isClosed_boundary one_ne_zero

/-- The manifold interior and boundary partition the manifold. -/
theorem manifold_boundary_partition :
    I.interior M ∪ I.boundary M = univ ∧ Disjoint (I.interior M) (I.boundary M) :=
  ⟨I.interior_union_boundary_eq_univ, I.disjoint_interior_boundary⟩

end Boundaries

/-- A basic manifold-with-boundary example: the endpoints of a real interval. -/
theorem interval_boundary {a b : ℝ} [Fact (a < b)] :
    (𝓡∂ 1).boundary (Icc a b) =
      ({⟨a, le_rfl, (Fact.out : a < b).le⟩, ⟨b, (Fact.out : a < b).le, le_rfl⟩} : Set (Icc a b)) :=
  boundary_Icc

/-- The unit sphere is an analytic manifold of the expected dimension. -/
theorem sphere_manifold (n : ℕ) :
    IsManifold (𝓡 n) ω (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  inferInstance

/-- The inclusion of the unit sphere in the ambient inner-product space is smooth. -/
theorem sphere_inclusion_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    ContMDiff (𝓡 n) 𝓘(ℝ, E) (1 : ℕ∞ω) (Subtype.val : Metric.sphere (0 : E) 1 → E) :=
  contMDiff_coe_sphere

open scoped InnerProductSpace in
/-- The tangent space of the unit sphere maps onto the orthogonal complement of the radius. -/
theorem sphere_tangent_image {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (x : Metric.sphere (0 : E) 1) :
    (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : E) 1 → E) x).range =
      (ℝ ∙ (x : E))ᗮ :=
  range_mvfderiv_subtypeVal x

section Integration

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The weighted integral used for a single parametrization in §25. -/
noncomputable def weightedIntegral (s : Set X) (ρ f : X → ℝ) : ℝ :=
  ∫ x in s, ρ x * f x ∂μ

/-- The linearity identity in Theorem 25.3 for a single weighted coordinate integral. -/
theorem weighted_integral_linear {s : Set X} {ρ f g : X → ℝ}
    (hf : IntegrableOn (fun x => ρ x * f x) s μ)
    (hg : IntegrableOn (fun x => ρ x * g x) s μ) (a b : ℝ) :
    weightedIntegral μ s ρ (fun x => a * f x + b * g x) =
      a * weightedIntegral μ s ρ f + b * weightedIntegral μ s ρ g := by
  unfold weightedIntegral
  have he : (fun x => ρ x * (a * f x + b * g x)) =
      fun x => a * (ρ x * f x) + b * (ρ x * g x) := by
    funext x
    ring
  rw [he, integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

/-- Reparametrization of a weighted chart integral, given the density
transformation. The Gram-volume transformation above supplies its algebraic part. -/
theorem weighted_integral_reparametrize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [Measure.IsAddHaarMeasure ν] {s : Set E}
    {g : E → E} {D : E → E →L[ℝ] E} {ρ σ f : E → ℝ}
    (hs : MeasurableSet s) (hi : InjOn g s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt g (D x) s x)
    (hρ : ∀ x ∈ s, σ x = |(D x).det| * ρ (g x)) :
    weightedIntegral ν (g '' s) ρ f = weightedIntegral ν s σ (f ∘ g) := by
  unfold weightedIntegral
  rw [integral_image_eq_integral_abs_det_fderiv_smul ν hs hd hi]
  apply setIntegral_congr_fun hs
  intro x hx
  change |(D x).det| • (ρ (g x) * f (g x)) = σ x * f (g x)
  rw [hρ x hx, smul_eq_mul, mul_assoc]

end Integration

end Munkres.Chapter05
