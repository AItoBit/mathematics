import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Axler §7D — Isometries and unitary operators

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section7D

open scoped InnerProductSpace
open Module
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem isometry_iff_adjoint_left_inverse [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) : (∀ x, ‖T x‖ = ‖x‖) ↔ T.adjoint.comp T = 1 :=
  T.norm_map_iff_adjoint_comp_self

theorem unitary_adjoint_is_inverse [FiniteDimensional 𝕜 E] (U : E ≃ₗᵢ[𝕜] E) :
    U.toLinearEquiv.toLinearMap.adjoint = U.symm.toLinearEquiv.toLinearMap :=
  U.adjoint_toLinearMap_eq_symm

theorem norm_of_isometry_eigenvalue (U : E →ₗ[𝕜] E)
    (h : ∀ x, ‖U x‖ = ‖x‖) (a : 𝕜) (x : E) (hx : x ≠ 0)
    (he : U x = a • x) : ‖a‖ = 1 := by
  have hn := h x
  rw [he, norm_smul] at hn
  have hh : ‖a‖ * ‖x‖ = 1 * ‖x‖ := by simpa only [one_mul] using hn
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) hh

end Axler.Section7D
