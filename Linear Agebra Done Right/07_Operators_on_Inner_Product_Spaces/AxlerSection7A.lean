import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Axler §7A — Self-adjoint and normal operators

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section7A

open scoped InnerProductSpace
open Module
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem adjoint_identity [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) (x : E) (y : F) :
    ⟪x, T.adjoint y⟫_𝕜 = ⟪T x, y⟫_𝕜 := T.adjoint_inner_right x y

theorem adjoint_involution [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) : T.adjoint.adjoint = T := T.adjoint_adjoint

theorem normal_iff_equal_action_norms [CompleteSpace E] (T : E →L[𝕜] E) :
    IsStarNormal T ↔ ∀ x : E, ‖T x‖ = ‖T.adjoint x‖ :=
  ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint

end Axler.Section7A
