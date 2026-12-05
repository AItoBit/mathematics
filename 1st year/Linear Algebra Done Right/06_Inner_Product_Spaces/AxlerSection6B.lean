import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Axler §6B — Orthonormal bases
Mathlib uses an inner product linear in its second argument.
-/

namespace Axler.Section6B

open scoped InnerProductSpace BigOperators
open Module InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem orthonormal_independent {ι : Type*} (v : ι → E)
    (h : Orthonormal 𝕜 v) : LinearIndependent 𝕜 v := h.linearIndependent

theorem bessel {ι : Type*} (v : ι → E) (h : Orthonormal 𝕜 v) (s : Finset ι) (x : E) :
    ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := h.sum_inner_products_le x

theorem orthonormal_basis_expansion {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (x : E) : ∑ i, ⟪b i, x⟫_𝕜 • b i = x := b.sum_repr' x

theorem gram_schmidt {n : ℕ} (v : Fin n → E) (hv : LinearIndependent 𝕜 v) :
    Orthonormal 𝕜 (gramSchmidtNormed 𝕜 v) ∧
      ∀ i, Submodule.span 𝕜 (gramSchmidtNormed 𝕜 v '' Set.Iic i) =
        Submodule.span 𝕜 (v '' Set.Iic i) := by
  refine ⟨gramSchmidtNormed_orthonormal hv, fun i => ?_⟩
  rw [span_gramSchmidtNormed, span_gramSchmidt_Iic]

theorem riesz_representation [FiniteDimensional 𝕜 E] (φ : E →ₗ[𝕜] 𝕜) :
    ∃! y : E, ∀ x : E, φ x = ⟪y, x⟫_𝕜 := by
  letI := FiniteDimensional.complete 𝕜 E
  let ψ := φ.toContinuousLinearMap
  let e := InnerProductSpace.toDual 𝕜 E
  refine ⟨e.symm ψ, fun x => (InnerProductSpace.toDual_symm_apply (x := x) (y := ψ)).symm, ?_⟩
  intro y hy
  apply e.injective
  rw [e.apply_symm_apply]
  ext x
  change ⟪y, x⟫_𝕜 = φ x
  exact (hy x).symm

end Axler.Section6B
