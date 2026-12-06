import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Trefethen and Bau, Part II: QR Factorization and Least Squares -/

open Matrix Finset Module InnerProductSpace Submodule
open scoped BigOperators Matrix

namespace TrefethenBau.QRLeastSquares

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Theorem 6.1. A self-adjoint idempotent is the orthogonal projector onto its range. -/
theorem starProjection_characterization [CompleteSpace E] (p : E →L[𝕜] E) :
    IsStarProjection p ↔ ∃ (_ : p.range.HasOrthogonalProjection), p = p.range.starProjection :=
  isStarProjection_iff_eq_starProjection_range

section Projectors

variable (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]

/-- Lecture 6. Orthogonal projection is idempotent. -/
theorem projection_idempotent (x : E) :
    K.starProjection (K.starProjection x) = K.starProjection x :=
  starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)

theorem projection_residual_orthogonal (x : E) :
    x - K.starProjection x ∈ Kᗮ :=
  sub_starProjection_mem_orthogonal x

theorem projection_orthogonal_decomposition (x : E) :
    x = K.starProjection x + Kᗮ.starProjection x := by
  rw [starProjection_orthogonal]
  simp

theorem projection_norm_bound (x : E) : ‖K.starProjection x‖ ≤ ‖x‖ :=
  K.norm_starProjection_apply_le x

/-- Pythagoras for a projected point and any competing point in the subspace. -/
theorem projection_distance_sq (x z : E) (hz : z ∈ K) :
    ‖x - z‖ ^ 2 = ‖x - K.starProjection x‖ ^ 2 + ‖K.starProjection x - z‖ ^ 2 := by
  have h : inner 𝕜 (x - K.starProjection x) (K.starProjection x - z) = 0 :=
    starProjection_inner_eq_zero _ _ (K.sub_mem (K.starProjection_apply_mem x) hz)
  calc
    ‖x - z‖ ^ 2 = ‖(x - K.starProjection x) + (K.starProjection x - z)‖ ^ 2 := by
      rw [sub_add_sub_cancel]
    _ = _ := by simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h

theorem projection_minimizes (x z : E) (hz : z ∈ K) :
    ‖x - K.starProjection x‖ ≤ ‖x - z‖ := by
  rw [starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨z, hz⟩ : K)

end Projectors

section QR

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]

omit [Fintype ι] in
/-- Lecture 8. Classical Gram–Schmidt subtracts all previous line projections. -/
theorem gramSchmidt_recurrence (a : ι → E) (j : ι) :
    gramSchmidt 𝕜 a j =
      a j - ∑ i ∈ Iio j, (𝕜 ∙ gramSchmidt 𝕜 a i).starProjection (a j) :=
  gramSchmidt_def 𝕜 a j

omit [Fintype ι] in
theorem gramSchmidt_preserves_prefix_span (a : ι → E) (j : ι) :
    span 𝕜 (gramSchmidt 𝕜 a '' Set.Iic j) = span 𝕜 (a '' Set.Iic j) :=
  span_gramSchmidt_Iic 𝕜 a j

/-- The entries of the reduced triangular factor for a full-column-rank family. -/
noncomputable def reducedR (a : ι → E) : Matrix ι ι 𝕜 :=
  fun i j => inner 𝕜 (gramSchmidtNormed 𝕜 a i) (a j)

omit [Fintype ι] in
theorem reducedR_upperTriangular (a : ι → E) : (reducedR (𝕜 := 𝕜) a).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp only [reducedR, gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular 𝕜 a hij,
    mul_zero]

omit [Fintype ι] in
theorem gramSchmidt_columns_orthonormal (a : ι → E) (ha : LinearIndependent 𝕜 a) :
    Orthonormal 𝕜 (gramSchmidtNormed 𝕜 a) :=
  gramSchmidtNormed_orthonormal ha

/-- Lecture 7. Reduced QR in column form, valid also for rectangular full-rank matrices. -/
theorem reducedQR_column (a : ι → E) (ha : LinearIndependent 𝕜 a) (j : ι) :
    (∑ i, reducedR (𝕜 := 𝕜) a i j • gramSchmidtNormed 𝕜 a i) = a j := by
  let q := gramSchmidtNormed 𝕜 a
  have hq : Orthonormal 𝕜 q := gramSchmidtNormed_orthonormal ha
  have hm : a j ∈ span 𝕜 (Set.range q) := by
    rw [show span 𝕜 (Set.range q) = span 𝕜 (Set.range a) from
      (span_gramSchmidtNormed_range a).trans (span_gramSchmidt 𝕜 a)]
    exact subset_span (Set.mem_range_self j)
  change (∑ i, inner 𝕜 (q i) (a j) • q i) = a j
  refine span_induction (p := fun x _ => (∑ i, inner 𝕜 (q i) x • q i) = x)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨k, rfl⟩
    simp [orthonormal_iff_ite.mp hq, ite_smul]
  · simp
  · intro x y _ _ hx hy
    simp only [inner_add_right, add_smul, sum_add_distrib, hx, hy]
  · intro c x _ hx
    simp only [inner_smul_right, mul_smul, ← smul_sum, hx]

/-- A square QR decomposition by orthonormal completion, allowing dependent columns. -/
theorem squareQR [FiniteDimensional 𝕜 E] (a : ι → E) (h : finrank 𝕜 E = Fintype.card ι) :
    ∃ (q : OrthonormalBasis ι 𝕜 E) (R : Matrix ι ι 𝕜),
      R.IsUpperTriangular ∧ ∀ j, (∑ i, R i j • q i) = a j :=
  ⟨gramSchmidtOrthonormalBasis h a, (gramSchmidtOrthonormalBasis h a).toBasis.toMatrix a,
    gramSchmidtOrthonormalBasis_inv_isUpperTriangular h a,
    fun j => (gramSchmidtOrthonormalBasis h a).sum_repr (a j)⟩

end QR

/-- Full rectangular QR, by padding the input family before orthonormal completion. -/
theorem rectangularQR [FiniteDimensional 𝕜 E] {m n : ℕ}
    (hm : finrank 𝕜 E = m) (hn : n ≤ m) (a : Fin n → E) :
    ∃ (q : OrthonormalBasis (Fin m) 𝕜 E) (R : Matrix (Fin m) (Fin n) 𝕜),
      (∀ i j, j.val < i.val → R i j = 0) ∧ ∀ j, (∑ i, R i j • q i) = a j := by
  let padded (j : Fin m) : E := if hj : j.val < n then a ⟨j.val, hj⟩ else 0
  have hp (j : Fin n) : padded (Fin.castLE hn j) = a j := by simp [padded, j.isLt]
  obtain ⟨q, R, hR, hq⟩ := squareQR padded (by simpa using hm)
  refine ⟨q, fun i j => R i (Fin.castLE hn j), ?_, ?_⟩
  · intro i j hij
    exact hR (i := i) (j := Fin.castLE hn j) hij
  · intro j
    exact (hq (Fin.castLE hn j)).trans (hp j)

section Householder

/-- Lecture 10. Reflection across the hyperplane perpendicular to the normal. -/
noncomputable def householder (v : E) : E ≃ₗᵢ[𝕜] E :=
  (𝕜 ∙ v)ᗮ.reflection

theorem householder_apply (v x : E) :
    householder (𝕜 := 𝕜) v x = x - 2 • (inner 𝕜 v x / (‖v‖ : 𝕜) ^ 2) • v := by
  rw [householder, reflection_orthogonal_apply, reflection_singleton_apply, neg_sub]

theorem householder_involutive (v : E) :
    Function.Involutive (householder (𝕜 := 𝕜) v) :=
  reflection_involutive _

theorem householder_norm (v x : E) : ‖householder (𝕜 := 𝕜) v x‖ = ‖x‖ :=
  (householder (𝕜 := 𝕜) v).norm_map x

/-- A real Householder step maps one vector to an equal-length target.
Taking the target on a coordinate axis gives the column elimination step. -/
theorem householder_maps_to_target {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {x y : G} (h : ‖x‖ = ‖y‖) :
    householder (𝕜 := ℝ) (x - y) x = y :=
  reflection_sub h

end Householder

section LeastSquares

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- Lecture 11. The least-squares residual is orthogonal to the range exactly
when the candidate solves the normal equations. -/
theorem normalEquation_iff_residual (A : E →ₗ[𝕜] F) (b : F) (x : E) :
    A.adjoint (A x) = A.adjoint b ↔ b - A x ∈ A.rangeᗮ := by
  rw [A.orthogonal_range, LinearMap.mem_ker, map_sub, sub_eq_zero, eq_comm]

theorem normalEquation_iff_fitted_projection (A : E →ₗ[𝕜] F) (b : F) (x : E) :
    A.adjoint (A x) = A.adjoint b ↔ A x = A.range.starProjection b := by
  rw [normalEquation_iff_residual]
  constructor
  · intro h
    exact (eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self A x) h).symm
  · intro h
    rw [h]
    exact sub_starProjection_mem_orthogonal b

theorem normalEquation_exists (A : E →ₗ[𝕜] F) (b : F) :
    ∃ x, A.adjoint (A x) = A.adjoint b := by
  obtain ⟨x, hx⟩ := A.range.starProjection_apply_mem b
  exact ⟨x, (normalEquation_iff_fitted_projection A b x).2 hx⟩

theorem normalEquation_unique_of_injective (A : E →ₗ[𝕜] F) (b : F)
    (hA : Function.Injective A) :
    ∃! x, A.adjoint (A x) = A.adjoint b := by
  obtain ⟨x, hx⟩ := normalEquation_exists A b
  refine ⟨x, hx, fun y hy => hA ?_⟩
  exact ((normalEquation_iff_fitted_projection A b y).1 hy).trans
    ((normalEquation_iff_fitted_projection A b x).1 hx).symm

theorem leastSquares_iff_normalEquation (A : E →ₗ[𝕜] F) (b : F) (x : E) :
    (∀ y, ‖b - A x‖ ≤ ‖b - A y‖) ↔ A.adjoint (A x) = A.adjoint b := by
  rw [normalEquation_iff_fitted_projection]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := A.range.starProjection_apply_mem b
    have hle := h y
    rw [hy] at hle
    have hs := projection_distance_sq A.range b (A x) (LinearMap.mem_range_self A x)
    have hz : ‖A.range.starProjection b - A x‖ = 0 := by
      nlinarith [norm_nonneg (b - A x), norm_nonneg (b - A.range.starProjection b)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  · intro hx y
    rw [hx]
    exact projection_minimizes A.range b (A y) (LinearMap.mem_range_self A y)

theorem normalOperator_injective_iff (A : E →ₗ[𝕜] F) :
    Function.Injective (A.adjoint ∘ₗ A) ↔ Function.Injective A :=
  A.adjoint_comp_self_injective_iff

theorem leastSquares_unique_iff_injective (A : E →ₗ[𝕜] F) (b : F) :
    (∃! x, ∀ y, ‖b - A x‖ ≤ ‖b - A y‖) ↔ Function.Injective A := by
  simp_rw [leastSquares_iff_normalEquation]
  refine ⟨?_, normalEquation_unique_of_injective A b⟩
  rintro ⟨x, hx, huniq⟩ u v huv
  have himage : A (x + (u - v)) = A x := by simp [huv]
  have heq : x + (u - v) = x := huniq _ (by simpa only [himage] using hx)
  exact sub_eq_zero.mp (add_left_cancel (heq.trans (add_zero x).symm))

end LeastSquares
end TrefethenBau.QRLeastSquares
