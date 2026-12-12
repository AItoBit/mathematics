import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.NormNum

/-! # Axler, Measure, Integration & Real Analysis, Chapter 8

Inner products here are linear in the second argument. Over the reals
the order of the arguments in the representing functional is immaterial.
-/

open scoped RealInnerProductSpace BigOperators

namespace Axler.Chapter08

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cauchy_schwarz (x y : E) : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ :=
  abs_real_inner_le_norm x y

/-- Exercise 8A.3(a). -/
theorem real_pythagoras_converse (x y : E)
    (h : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2) : ⟪x, y⟫ = 0 :=
  (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero x y).mp (by simpa [pow_two] using h)

/-- Exercise 8A.3(b). -/
theorem complex_pythagoras_counterexample :
    ∃ x y : ℂ, ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ @inner ℂ ℂ _ x y ≠ 0 := by
  refine ⟨1, Complex.I, ?_, ?_⟩
  · simp [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  · simp [RCLike.inner_apply]

/-- Projection onto a subspace with orthogonal projection gives an
orthogonal residual. -/
theorem projection_residual (S : Submodule ℝ E) [S.HasOrthogonalProjection] (x : E) :
    x - (S.orthogonalProjection x : E) ∈ Sᗮ :=
  S.sub_orthogonalProjection_mem_orthogonal x

/-- Theorem 8.47, real Riesz representation. -/
theorem riesz_representation [CompleteSpace E] (φ : E →L[ℝ] ℝ) :
    ∃! y : E, ∀ x, φ x = ⟪y, x⟫ := by
  let e := InnerProductSpace.toDual ℝ E
  refine ⟨e.symm φ, fun x ↦ (InnerProductSpace.toDual_symm_apply).symm, ?_⟩
  intro y hy
  apply e.injective
  rw [e.apply_symm_apply]
  ext x
  exact (hy x).symm

/-- The finite-sum form of Bessel's inequality. -/
theorem bessel {ι : Type*} {v : ι → E} (hv : Orthonormal ℝ v)
    (x : E) (s : Finset ι) : ∑ i ∈ s, ‖⟪v i, x⟫‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  hv.sum_inner_products_le x

end Axler.Chapter08
