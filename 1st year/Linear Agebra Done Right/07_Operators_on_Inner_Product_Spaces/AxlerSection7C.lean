import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Axler §7C — Positive operators

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section7C

open scoped InnerProductSpace
open Module
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

open scoped ComplexOrder

theorem positive_iff_symmetric_and_nonnegative (T : E →ₗ[𝕜] E) :
    T.IsPositive ↔ T.IsSymmetric ∧ ∀ x, 0 ≤ ⟪T x, x⟫_𝕜 :=
  LinearMap.isPositive_iff T

theorem positive_eigenvalues_nonnegative [FiniteDimensional 𝕜 E]
    (T : E →ₗ[𝕜] E) (h : T.IsPositive) (i : Fin (finrank 𝕜 E)) :
    0 ≤ h.isSymmetric.eigenvalues rfl i := h.nonneg_eigenvalues rfl i

theorem adjoint_times_self_positive [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) : (T.adjoint.comp T).IsPositive :=
  T.isPositive_adjoint_comp_self

end Axler.Section7C
