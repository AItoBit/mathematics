import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Axler §7B — The spectral theorem

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section7B

open scoped InnerProductSpace
open Module
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem self_adjoint_orthonormal_eigenbasis [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (h : T.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (a : Fin (finrank 𝕜 E) → ℝ),
      ∀ i, T (b i) = (a i : 𝕜) • b i :=
  ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl, h.apply_eigenvectorBasis rfl⟩

theorem symmetric_eigenvalue_is_fixed_by_conjugation (T : E →ₗ[𝕜] E)
    (h : T.IsSymmetric) (a : 𝕜) (ha : Module.End.HasEigenvalue T a) :
    star a = a := h.conj_eigenvalue_eq_self ha

end Axler.Section7B
