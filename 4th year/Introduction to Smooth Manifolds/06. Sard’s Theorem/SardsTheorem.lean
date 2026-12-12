import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Lee, Introduction to Smooth Manifolds, Chapter 6

The lower-dimensional image theorem in finite-dimensional real normed spaces,
and the existence of a Euclidean embedding for a compact smooth manifold.
-/

open Function Module Set MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace Lee.Chapter06

section LowerDimensionalImages

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The finite-dimensional vector-space case of the density consequence of Corollary 6.11. -/
theorem dense_complement_of_smooth_range {f : E → F} (hf : ContDiff ℝ 1 f)
    (hd : finrank ℝ E < finrank ℝ F) : Dense (range f)ᶜ :=
  hf.dense_compl_range_of_finrank_lt_finrank hd

omit [FiniteDimensional ℝ F] in
/-- The image has zero Hausdorff measure in the dimension of the target. -/
theorem hausdorffMeasure_range_eq_zero [MeasurableSpace F] [BorelSpace F] {f : E → F}
    (hf : ContDiff ℝ 1 f) (hd : finrank ℝ E < finrank ℝ F) :
    μH[(finrank ℝ F : ℝ≥0)] (range f) = 0 :=
  hausdorffMeasure_of_dimH_lt
    (hf.dimH_range_le.trans_lt (by exact_mod_cast hd))

/-- Problem 6-1 in Cartesian coordinates, proved through Hausdorff dimension. -/
theorem volume_range_eq_zero {m n : ℕ} (hd : m < n)
    {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : ContDiff ℝ 1 f) :
    volume (range f) = 0 := by
  have hdim : finrank ℝ (Fin m → ℝ) < finrank ℝ (Fin n → ℝ) := by
    simpa using hd
  have hz := hausdorffMeasure_range_eq_zero hf hdim
  rw [← hausdorffMeasure_pi_real (ι := Fin n)]
  simpa using hz

end LowerDimensionalImages

section CompactEmbedding

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [CompactSpace M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

/-- Compact Whitney embedding into some finite-dimensional Euclidean space. -/
theorem compact_manifold_embedding :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff I (𝓡 n) ∞ e ∧ IsClosedEmbedding e ∧
        ∀ x : M, Injective (mfderiv I (𝓡 n) e x) :=
  exists_embedding_euclidean_of_compact (I := I)

end CompactEmbedding

end Lee.Chapter06
