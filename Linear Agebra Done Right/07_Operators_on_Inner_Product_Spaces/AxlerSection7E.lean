import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Axler §7E — Singular value decomposition

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section7E

open scoped InnerProductSpace
open Module
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The kernel of the Gram operator is the kernel of the original map. -/
theorem gram_kernel [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) : LinearMap.ker (T.adjoint.comp T) = LinearMap.ker T := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro hx
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    rw [← T.adjoint_inner_right, hx, inner_zero_right]
  · intro hx
    rw [hx, map_zero]

/-- Distinct orthogonal right singular directions have orthogonal images. -/
theorem orthogonal_images_of_gram_eigenvectors [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) (x y : E) (a : 𝕜)
    (hy : T.adjoint (T y) = a • y) (hxy : ⟪x, y⟫_𝕜 = 0) :
    ⟪T x, T y⟫_𝕜 = 0 := by
  rw [← T.adjoint_inner_right, hy, inner_smul_right, hxy, mul_zero]

/-- The right singular directions come from an orthonormal eigenbasis of the
Gram operator. The listed eigenvalues are the squares of the singular values. -/
theorem gram_orthonormal_eigenbasis [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) :
    ∃ (b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (s : Fin (finrank 𝕜 E) → ℝ),
      (∀ i, 0 ≤ s i) ∧ ∀ i, T.adjoint (T (b i)) = ((s i ^ 2 : ℝ) : 𝕜) • b i := by
  have hp := T.isPositive_adjoint_comp_self
  let h := hp.isSymmetric
  let b := h.eigenvectorBasis (n := finrank 𝕜 E) rfl
  let a := h.eigenvalues (n := finrank 𝕜 E) rfl
  refine ⟨b, fun i => Real.sqrt (a i), fun i => Real.sqrt_nonneg _, fun i => ?_⟩
  have ha : 0 ≤ a i := hp.nonneg_eigenvalues rfl i
  rw [Real.sq_sqrt ha]
  exact h.apply_eigenvectorBasis rfl i

end Axler.Section7E
