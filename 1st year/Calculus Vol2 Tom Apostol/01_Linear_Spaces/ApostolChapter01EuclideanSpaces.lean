import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Apostol, Calculus II, Chapter 1 — Euclidean spaces
Selected results from §§1.11–1.16. The inner product is linear in its
second argument, following Mathlib's convention.
-/

namespace Apostol.Chapter01.Euclidean

open Module Submodule InnerProductSpace
open scoped InnerProductSpace BigOperators
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem cauchy_schwarz (x y : E) : ‖⟪x, y⟫_𝕜‖ ≤ ‖x‖ * ‖y‖ :=
  norm_inner_le_norm x y

theorem orthogonal_nonzero_family_independent {ι : Type*} (v : ι → E)
    (hn : ∀ i, v i ≠ 0) (ho : Pairwise fun i j => ⟪v i, v j⟫_𝕜 = 0) :
    LinearIndependent 𝕜 v := linearIndependent_of_ne_zero_of_inner_eq_zero hn ho

theorem coordinate_expansion {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E) (x : E) :
    ∑ i, ⟪b i, x⟫_𝕜 • b i = x := b.sum_repr' x

theorem inner_product_in_coordinates {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (x y : E) :
    ∑ i, ⟪x, b i⟫_𝕜 * ⟪b i, y⟫_𝕜 = ⟪x, y⟫_𝕜 := b.sum_inner_mul_inner x y

theorem parseval {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E) (x : E) :
    ∑ i, ‖⟪b i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := b.sum_sq_norm_inner_right x

theorem gram_schmidt_prefixes {n : ℕ} (v : Fin n → E) (hv : LinearIndependent 𝕜 v) :
    Orthonormal 𝕜 (gramSchmidtNormed 𝕜 v) ∧
      ∀ i, span 𝕜 (gramSchmidtNormed 𝕜 v '' Set.Iic i) = span 𝕜 (v '' Set.Iic i) := by
  refine ⟨gramSchmidtNormed_orthonormal hv, fun i => ?_⟩
  rw [span_gramSchmidtNormed, span_gramSchmidt_Iic]

theorem orthonormal_basis_exists [FiniteDimensional 𝕜 E] :
    Nonempty (OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) :=
  ⟨stdOrthonormalBasis 𝕜 E⟩

theorem orthogonal_decomposition (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] :
    IsCompl U Uᗮ := U.isCompl_orthogonal_of_hasOrthogonalProjection

theorem projection_pythagoras (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] (x : E) :
    ‖x‖ ^ 2 = ‖U.starProjection x‖ ^ 2 + ‖x - U.starProjection x‖ ^ 2 :=
  by simpa only [starProjection_orthogonal, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] using
    U.norm_sq_eq_add_norm_sq_starProjection x

theorem best_approximation (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] (x : E) :
    ∃! u : U, ∀ v : U, ‖x - (u : E)‖ ≤ ‖x - (v : E)‖ := by
  have hmin (u : U) : ‖x - U.starProjection x‖ ≤ ‖x - (u : E)‖ := by
    rw [starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ u
  refine ⟨U.orthogonalProjection x, hmin, fun u hu => ?_⟩
  apply Subtype.ext
  change (u : E) = U.starProjection x
  symm
  apply U.eq_starProjection_of_mem_of_inner_eq_zero u.property
  apply (U.norm_eq_iInf_iff_inner_eq_zero u.property).mp
  apply le_antisymm
  · rw [← starProjection_minimal (U := U)]
    exact hu (U.orthogonalProjection x)
  · exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ u

end Apostol.Chapter01.Euclidean
