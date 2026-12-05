import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Axler §6C — Orthogonal complements and minimization -/

namespace Axler.Section6C

open scoped InnerProductSpace
open Module Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem orthogonal_direct_sum (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] :
    IsCompl U Uᗮ := U.isCompl_orthogonal_of_hasOrthogonalProjection

theorem orthogonal_dimension [FiniteDimensional 𝕜 E] (U : Submodule 𝕜 E) :
    finrank 𝕜 U + finrank 𝕜 Uᗮ = finrank 𝕜 E :=
  U.finrank_add_finrank_orthogonal

theorem projection_residual (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] (x : E) :
    x - U.starProjection x ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x

theorem projection_contracts (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] (x : E) :
    ‖U.starProjection x‖ ≤ ‖x‖ := U.norm_starProjection_apply_le x

theorem projection_unique_minimizer (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U]
    (x : E) : ∃! u : U, ∀ v : U, ‖x - (u : E)‖ ≤ ‖x - (v : E)‖ := by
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

end Axler.Section6C
