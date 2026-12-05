import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Axler §6A — Inner products and norms

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
Mathlib uses an inner product linear in its second argument.
-/

namespace Axler.Section6A

open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem pythagoras (x y : E) (h : ⟪x, y⟫_𝕜 = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
  by simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

theorem cauchy_schwarz (x y : E) : ‖⟪x, y⟫_𝕜‖ ≤ ‖x‖ * ‖y‖ :=
  norm_inner_le_norm x y

theorem triangle (x y : E) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y

include 𝕜 in
theorem parallelogram (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simpa only [pow_two] using parallelogram_law_with_norm 𝕜 x y

theorem orthogonal_to_self_iff_zero (x : E) : ⟪x, x⟫_𝕜 = 0 ↔ x = 0 :=
  inner_self_eq_zero

end Axler.Section6A
