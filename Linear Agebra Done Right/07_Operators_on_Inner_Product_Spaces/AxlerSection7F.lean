import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Axler §7F — Consequences of singular value decomposition

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section7F

open scoped InnerProductSpace
open Module
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem operator_norm_bound (T : E →L[𝕜] F) (x : E) :
    ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x

theorem operator_norm_of_adjoint [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) : ‖T.adjoint‖ = ‖T‖ :=
  ContinuousLinearMap.adjoint.norm_map T

theorem operator_norm_squared_via_gram [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) : ‖T.adjoint.comp T‖ = ‖T‖ ^ 2 := by
  simpa only [pow_two] using T.norm_adjoint_comp_self

end Axler.Section7F
