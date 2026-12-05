import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # Apostol, Calculus II, Chapter 5 — Eigenvalues of Euclidean operators

Selected results from §§5.1–5.10 of the second edition.
Mathlib's inner product is linear in its second argument.
-/

namespace Apostol.Chapter05

open Module Module.End Matrix
open scoped InnerProductSpace ComplexConjugate
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem eigenvalue_from_inner_product (T : End 𝕜 E) (a : 𝕜) (x : E)
    (hx : x ≠ 0) (h : T x = a • x) :
    a = ⟪x, T x⟫_𝕜 / (‖x‖ : 𝕜) ^ 2 := by
  rw [inner_product_apply_eigenvector h]
  have hn : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  exact (mul_div_cancel_right₀ a (pow_ne_zero _ hn)).symm

theorem symmetric_eigenvalues_real (T : End 𝕜 E) (h : T.IsSymmetric)
    (a : 𝕜) (ha : T.HasEigenvalue a) : conj a = a :=
  h.conj_eigenvalue_eq_self ha

theorem symmetric_distinct_eigenvectors_orthogonal (T : End 𝕜 E) (h : T.IsSymmetric)
    (a b : 𝕜) (hab : a ≠ b) (x y : E)
    (hx : T.HasEigenvector a x) (hy : T.HasEigenvector b y) :
    ⟪x, y⟫_𝕜 = 0 :=
  h.orthogonalFamily_eigenspaces hab ⟨x, hx.1⟩ ⟨y, hy.1⟩

theorem symmetric_orthonormal_eigenbasis [FiniteDimensional 𝕜 E] (T : End 𝕜 E)
    (h : T.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (a : Fin (finrank 𝕜 E) → ℝ),
      ∀ i, T (b i) = (a i : 𝕜) • b i :=
  ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl, h.apply_eigenvectorBasis rfl⟩

theorem adjoint_matrix_is_conjugate_transpose [FiniteDimensional 𝕜 E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 E) (T : End 𝕜 E) :
    LinearMap.toMatrix b.toBasis b.toBasis T.adjoint =
      (LinearMap.toMatrix b.toBasis b.toBasis T)ᴴ :=
  LinearMap.toMatrix_adjoint b b T

theorem unitary_eigenvalue_norm_one (U : E ≃ₗᵢ[𝕜] E) (a : 𝕜)
    (x : E) (hx : x ≠ 0) (h : U x = a • x) : ‖a‖ = 1 := by
  have hn := U.norm_map x
  rw [h, norm_smul] at hn
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (hn.trans (one_mul ‖x‖).symm)

section SkewHermitian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem skew_hermitian_eigenvalue_real_part_zero (T : End ℂ H)
    (h : ∀ x y : H, ⟪T x, y⟫_ℂ = -⟪x, T y⟫_ℂ)
    (a : ℂ) (x : H) (hx : x ≠ 0) (he : T x = a • x) : a.re = 0 := by
  have hh := h x x
  rw [he, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at hh
  change conj a * (‖x‖ : ℂ) ^ 2 = -(a * (‖x‖ : ℂ) ^ 2) at hh
  rw [← Complex.ofReal_pow] at hh
  have hr := congrArg Complex.re hh
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im] at hr
  have hz : a.re * ‖x‖ ^ 2 = 0 := by linarith only [hr]
  exact (mul_eq_zero.mp hz).resolve_right hpos.ne'

end SkewHermitian

end Apostol.Chapter05
