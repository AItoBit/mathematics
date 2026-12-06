import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed

/-! # Trefethen and Bau, Numerical Linear Algebra, Part I: Fundamentals -/

open Matrix Finset Module InnerProductSpace
open scoped Matrix BigOperators

namespace TrefethenBau.Fundamentals

section MatrixMultiplication

variable {R m n k : Type*} [CommSemiring R] [Fintype n] [Fintype k]

/-- Lecture 1. A matrix-vector product is a linear combination of columns. -/
theorem mulVec_eq_columnCombination (A : Matrix m n R) (x : n → R) :
    A *ᵥ x = ∑ j, x j • Aᵀ j := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem mulVec_composition (A : Matrix m n R) (B : Matrix n k R) (x : k → R) :
    (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) :=
  (Matrix.mulVec_mulVec x A B).symm

theorem mulVec_coordinateVector [DecidableEq n] (A : Matrix m n R) (j : n) :
    A *ᵥ Pi.single j 1 = Aᵀ j :=
  Matrix.mulVec_single_one A j

end MatrixMultiplication

section MatrixNorms

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k] [RCLike 𝕜]

section Infinity
open scoped Matrix.Norms.Operator

/-- Lecture 3. The induced infinity norm is submultiplicative. -/
theorem infinityNorm_product (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.linfty_opNorm_mul A B

theorem infinityNorm_action (A : Matrix m n 𝕜) (x : n → 𝕜) :
    ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ :=
  Matrix.linfty_opNorm_mulVec A x

end Infinity

section Frobenius
open scoped Matrix.Norms.Frobenius

theorem frobeniusNorm_adjoint (A : Matrix m n 𝕜) :
    ‖Aᴴ‖ = ‖A‖ :=
  Matrix.frobenius_norm_conjTranspose A

theorem frobeniusNorm_product (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.frobenius_norm_mul A B

end Frobenius

section Spectral
open scoped Matrix.Norms.L2Operator

theorem spectralNorm_product [DecidableEq m] [DecidableEq n] [DecidableEq k]
    (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.l2_opNorm_mul A B

theorem spectralNorm_gram [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖Aᴴ * A‖ = ‖A‖ * ‖A‖ :=
  Matrix.l2_opNorm_conjTranspose_mul_self A

end Spectral
end MatrixNorms

section InnerProducts

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Lecture 2. An orthonormal basis gives the inner-product expansion of a vector. -/
theorem orthonormal_expansion {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E) (x : E) :
    (∑ i, inner 𝕜 (b i) x • b i) = x :=
  b.sum_repr' x

theorem isometry_preserves_inner (U : E →ₗᵢ[𝕜] F) (x y : E) :
    inner 𝕜 (U x) (U y) = inner 𝕜 x y :=
  U.inner_map_map x y

theorem isometry_preserves_norm (U : E →ₗᵢ[𝕜] F) (x : E) :
    ‖U x‖ = ‖x‖ :=
  U.norm_map x

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- The right singular vectors form an orthonormal eigenbasis of the Gram operator. -/
noncomputable def rightSingularBasis (T : E →ₗ[𝕜] F) :
    OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

theorem gram_rightSingularBasis (T : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E)) :
    T.adjoint (T (rightSingularBasis T i)) =
      ((T.singularValues i ^ 2 : ℝ) : 𝕜) • rightSingularBasis T i := by
  rw [T.sq_singularValues_fin rfl i]
  exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i

theorem singular_image_inner (T : E →ₗ[𝕜] F) (i j : Fin (finrank 𝕜 E)) :
    inner 𝕜 (T (rightSingularBasis T i)) (T (rightSingularBasis T j)) =
      if i = j then ((T.singularValues i ^ 2 : ℝ) : 𝕜) else 0 := by
  rw [← LinearMap.adjoint_inner_right, gram_rightSingularBasis, inner_smul_right,
    orthonormal_iff_ite.mp (rightSingularBasis T).orthonormal]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

theorem singular_image_norm (T : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E)) :
    ‖T (rightSingularBasis T i)‖ = T.singularValues i := by
  have h := congrArg RCLike.re (singular_image_inner T i i)
  simp only [ite_true, RCLike.ofReal_re, inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (T (rightSingularBasis T i)), T.singularValues_nonneg i]

/-- The left singular vectors needed for the rank-sized expansion. -/
noncomputable def leftSingularVector (T : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E)) : F :=
  ((T.singularValues i : ℝ) : 𝕜)⁻¹ • T (rightSingularBasis T i)

theorem singular_vector_pair (T : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E)) :
    T (rightSingularBasis T i) = ((T.singularValues i : ℝ) : 𝕜) • leftSingularVector T i := by
  by_cases h : T.singularValues i = 0
  · have hz := (norm_eq_zero.mp ((singular_image_norm T i).trans h))
    simp [h, hz]
  · simp [leftSingularVector, smul_smul, h]

theorem adjoint_leftSingularVector (T : E →ₗ[𝕜] F) (i : Fin (finrank 𝕜 E)) :
    T.adjoint (leftSingularVector T i) =
      ((T.singularValues i : ℝ) : 𝕜) • rightSingularBasis T i := by
  rw [leftSingularVector, map_smul, gram_rightSingularBasis, smul_smul, RCLike.ofReal_pow]
  by_cases h : ((T.singularValues i : ℝ) : 𝕜) = 0
  · simp [h]
  · congr 1
    field_simp

theorem leftSingularVector_orthonormal (T : E →ₗ[𝕜] F) :
    Orthonormal 𝕜 (fun i : {i : Fin (finrank 𝕜 E) // 0 < T.singularValues i} =>
      leftSingularVector T i.val) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [leftSingularVector, inner_smul_left, inner_smul_right, singular_image_inner]
  by_cases h : i = j
  · subst j
    have hn : ((T.singularValues i.val : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast i.property.ne'
    simp [pow_two, hn]
  · have hv : i.val ≠ j.val := fun he => h (Subtype.ext he)
    simp [h, hv]

/-- Lecture 4. Singular-vector expansion of a real or complex linear map.
Zero singular values contribute zero, and the nonzero left vectors are orthonormal. -/
theorem singular_expansion (T : E →ₗ[𝕜] F) (x : E) :
    T x = ∑ i, inner 𝕜 (rightSingularBasis T i) x •
      (((T.singularValues i : ℝ) : 𝕜) • leftSingularVector T i) := by
  simp_rw [← singular_vector_pair, ← map_smul, ← map_sum]
  rw [orthonormal_expansion]

/-- Lecture 5. Positive singular values count the rank. -/
theorem singularValues_count_rank (T : E →ₗ[𝕜] F) :
    T.singularValues.support.card = finrank 𝕜 T.range :=
  T.card_support_singularValues

theorem singularValue_positive_iff (T : E →ₗ[𝕜] F) (i : ℕ) :
    0 < T.singularValues i ↔ i < finrank 𝕜 T.range :=
  T.singularValues_pos_iff_lt_finrank_range

theorem singularValue_antitone (T : E →ₗ[𝕜] F) : Antitone T.singularValues :=
  T.singularValues_antitone

end InnerProducts
end TrefethenBau.Fundamentals
