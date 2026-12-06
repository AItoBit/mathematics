import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Trefethen and Bau, Part V: Eigenvalues -/

open Matrix Finset Module InnerProductSpace
open scoped Matrix BigOperators

namespace TrefethenBau.Eigenvalues

section MatrixAlgorithms

variable {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Lecture 24. Similar matrices have the same characteristic polynomial. -/
theorem similarity_charpoly (Q : (Matrix n n K)ˣ) (A : Matrix n n K) :
    ((↑Q⁻¹ : Matrix n n K) * A * (Q : Matrix n n K)).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Q.mul_inv, one_mul]

theorem eigenvalue_iff_charpoly_root (A : Matrix n n K) (lam : K) :
    End.HasEigenvalue (Matrix.toLin' A) lam ↔ A.charpoly.IsRoot lam := by
  rw [End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']

/-- Shifting the matrix translates the characteristic polynomial. -/
theorem shifted_charpoly (A : Matrix n n K) (s : K) :
    (A - scalar n s).charpoly = A.charpoly.comp (Polynomial.X + Polynomial.C s) :=
  Matrix.charpoly_sub_scalar A s

/-- Lecture 25. A block upper triangular reduction splits the characteristic polynomial. -/
theorem block_deflation [Fintype m] [DecidableEq m]
    (A : Matrix n n K) (B : Matrix m m K) (C : Matrix n m K) :
    (fromBlocks A C 0 B).charpoly = A.charpoly * B.charpoly :=
  Matrix.charpoly_fromBlocks_zero₂₁ A C B

/-- The shifted solve acts by the reciprocal shifted eigenvalue on an eigenvector. -/
theorem inverseIteration_on_eigenvector (A B : Matrix n n K) (s lam : K) (x : n → K)
    (hBA : B * (A - scalar n s) = 1) (hx : A *ᵥ x = lam • x) :
    (lam - s) • (B *ᵥ x) = x := by
  have hs : scalar n s *ᵥ x = s • x := by
    ext i
    change (diagonal (fun _ : n => s) *ᵥ x) i = s * x i
    exact Matrix.mulVec_diagonal (fun _ : n => s) x i
  have he : (A - scalar n s) *ᵥ x = (lam - s) • x := by
    rw [sub_mulVec, hx, hs, sub_smul]
  calc
    _ = B *ᵥ ((A - scalar n s) *ᵥ x) := by rw [he, mulVec_smul]
    _ = x := by rw [mulVec_mulVec, hBA, one_mulVec]

theorem inverseIteration_reciprocal (A B : Matrix n n K) (s lam : K) (x : n → K)
    (hBA : B * (A - scalar n s) = 1) (hx : A *ᵥ x = lam • x) (hlam : lam ≠ s) :
    B *ᵥ x = (lam - s)⁻¹ • x := by
  calc
    B *ᵥ x = (lam - s)⁻¹ • ((lam - s) • (B *ᵥ x)) := by
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hlam), one_smul]
    _ = _ := by rw [inverseIteration_on_eigenvector A B s lam x hBA hx]

/-- Lecture 28. The unshifted QR update preserves the characteristic polynomial. -/
theorem qrStep_charpoly (Q R : Matrix n n K) : (R * Q).charpoly = (Q * R).charpoly :=
  Matrix.charpoly_mul_comm R Q

/-- Lecture 29. Undoing the shift after reversing the QR factors gives a similarity. -/
theorem shiftedQR_similarity (A R : Matrix n n K) (Q : (Matrix n n K)ˣ) (s : K)
    (h : A - scalar n s = (Q : Matrix n n K) * R) :
    R * (Q : Matrix n n K) + scalar n s =
      (↑Q⁻¹ : Matrix n n K) * A * (Q : Matrix n n K) := by
  have ha : A = (Q : Matrix n n K) * R + scalar n s := sub_eq_iff_eq_add.mp h
  have hc := (Matrix.scalar_commute s (Commute.all s) (Q : Matrix n n K)).eq
  rw [ha, mul_add, add_mul, ← mul_assoc (↑Q⁻¹ : Matrix n n K) (Q : Matrix n n K) R,
    Q.inv_mul, one_mul, mul_assoc (↑Q⁻¹ : Matrix n n K) (scalar n s), hc, ← mul_assoc,
    Q.inv_mul, one_mul]

theorem shiftedQR_charpoly (A R : Matrix n n K) (Q : (Matrix n n K)ˣ) (s : K)
    (h : A - scalar n s = (Q : Matrix n n K) * R) :
    (R * (Q : Matrix n n K) + scalar n s).charpoly = A.charpoly := by
  rw [shiftedQR_similarity A R Q s h, similarity_charpoly]

theorem shiftedQR_iterates_charpoly (A : ℕ → Matrix n n K)
    (Q : ℕ → (Matrix n n K)ˣ) (R : ℕ → Matrix n n K) (s : ℕ → K)
    (hfactor : ∀ k, A k - scalar n (s k) = (Q k : Matrix n n K) * R k)
    (hnext : ∀ k, A (k + 1) = R k * (Q k : Matrix n n K) + scalar n (s k)) (k : ℕ) :
    (A k).charpoly = (A 0).charpoly := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hnext, shiftedQR_charpoly _ _ _ _ (hfactor k), ih]

/-- The accumulated QR factors intertwine the initial matrix and each unshifted iterate. -/
theorem qr_accumulated_intertwines (A Q R W : ℕ → Matrix n n K)
    (hW₀ : W 0 = 1) (hW : ∀ k, W (k + 1) = W k * Q k)
    (hfactor : ∀ k, A k = Q k * R k) (hnext : ∀ k, A (k + 1) = R k * Q k) (k : ℕ) :
    A 0 * W k = W k * A k := by
  induction k with
  | zero => simp [hW₀]
  | succ k ih =>
    rw [hW, ← mul_assoc, ih, hfactor k, hnext k]
    simp [mul_assoc]

end MatrixAlgorithms

/-- The characteristic polynomial factors over the real eigenvalues of a Hermitian matrix. -/
theorem hermitian_charpoly {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (hA.eigenvalues i : 𝕜)) :=
  hA.charpoly_eq

section Hessenberg

variable {k : ℕ} {K : Type*} [Field K]

/-- Lecture 26. The entries more than one position below the diagonal vanish. -/
def IsUpperHessenberg (H : Matrix (Fin k) (Fin k) K) : Prop :=
  ∀ i j, j.val + 1 < i.val → H i j = 0

theorem upperHessenberg_mul_upperTriangular {H R : Matrix (Fin k) (Fin k) K}
    (hH : IsUpperHessenberg H) (hR : R.IsUpperTriangular) :
    IsUpperHessenberg (H * R) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro l _
  by_cases hl : j.val < l.val
  · rw [hR (i := l) (j := j) hl, mul_zero]
  · rw [hH i l (by omega), zero_mul]

theorem upperTriangular_mul_upperHessenberg {H R : Matrix (Fin k) (Fin k) K}
    (hH : IsUpperHessenberg H) (hR : R.IsUpperTriangular) :
    IsUpperHessenberg (R * H) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro l _
  by_cases hl : l.val < i.val
  · rw [hR (i := i) (j := l) hl, zero_mul]
  · rw [hH l j (by omega), mul_zero]

/-- A symmetric upper Hessenberg matrix is tridiagonal. -/
theorem symmetric_hessenberg_tridiagonal {H : Matrix (Fin k) (Fin k) K}
    (hH : IsUpperHessenberg H) (hs : Hᵀ = H) (i j : Fin k)
    (h : j.val + 1 < i.val ∨ i.val + 1 < j.val) : H i j = 0 := by
  rcases h with h | h
  · exact hH i j h
  · rw [← hs, transpose_apply]
    exact hH j i h

end Hessenberg

section Rayleigh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lecture 27. The Rayleigh quotient is independent of nonzero rescaling. -/
theorem rayleigh_scale (T : E →L[ℝ] E) (x : E) {c : ℝ} (hc : c ≠ 0) :
    T.rayleighQuotient (c • x) = T.rayleighQuotient x :=
  T.rayleigh_smul x hc

theorem rayleigh_of_eigenvector (T : E →L[ℝ] E) {x : E} (hx : x ≠ 0) {lam : ℝ}
    (h : T x = lam • x) : T.rayleighQuotient x = lam := by
  simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf, h,
    real_inner_smul_left, real_inner_self_eq_norm_sq, RCLike.re_to_real]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

/-- Exact quadratic cancellation in the Rayleigh error at a symmetric eigenpair. -/
theorem rayleigh_quadratic_numerator (T : E →L[ℝ] E) (hT : T.IsSymmetric) {v : E}
    {lam : ℝ} (hv : T v = lam • v) (e : E) :
    inner ℝ (T (v + e)) (v + e) - lam * ‖v + e‖ ^ 2 =
      inner ℝ (T e) e - lam * ‖e‖ ^ 2 := by
  have hs : inner ℝ (T e) v = inner ℝ e (T v) := hT e v
  rw [hv, real_inner_smul_right] at hs
  rw [← real_inner_self_eq_norm_sq (v + e), ← real_inner_self_eq_norm_sq e]
  simp only [map_add, inner_add_left, inner_add_right, hv, real_inner_smul_left, hs]
  ring

end Rayleigh

section Gershgorin

variable {K n : Type*} [NormedField K] [Fintype n] [DecidableEq n]

/-- Lecture 30. Every eigenvalue belongs to a row Gershgorin disk. -/
theorem gershgorin (A : Matrix n n K) {lam : K} (hlam : End.HasEigenvalue (Matrix.toLin' A) lam) :
    ∃ i, ‖lam - A i i‖ ≤ ∑ j ∈ univ.erase i, ‖A i j‖ := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hlam
  exact ⟨i, by simpa [Metric.mem_closedBall, dist_eq_norm] using hi⟩

theorem strictDiagonalDominance_det_ne_zero (A : Matrix n n K)
    (h : ∀ i, (∑ j ∈ univ.erase i, ‖A i j‖) < ‖A i i‖) : A.det ≠ 0 :=
  det_ne_zero_of_sum_row_lt_diag h

end Gershgorin

section SVD

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Lecture 31. The augmented Hermitian eigenproblem for singular triplets. -/
def svdEmbedding (A : Matrix m n 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  fromBlocks 0 A Aᴴ 0

omit [Fintype m] [Fintype n] in
theorem svdEmbedding_hermitian (A : Matrix m n 𝕜) :
    (svdEmbedding A).IsHermitian := by
  show (svdEmbedding A)ᴴ = svdEmbedding A
  simp [svdEmbedding, fromBlocks_conjTranspose]

theorem svdEmbedding_eigenpair (A : Matrix m n 𝕜) (u : m → 𝕜) (v : n → 𝕜) (s : 𝕜)
    (hu : A *ᵥ v = s • u) (hv : Aᴴ *ᵥ u = s • v) :
    svdEmbedding A *ᵥ Sum.elim u v = s • Sum.elim u v := by
  rw [svdEmbedding, fromBlocks_mulVec]
  ext (i | j)
  · simp [Function.comp_def, hu]
  · simp [Function.comp_def, hv]

theorem svdEmbedding_negative_eigenpair (A : Matrix m n 𝕜) (u : m → 𝕜) (v : n → 𝕜) (s : 𝕜)
    (hu : A *ᵥ v = s • u) (hv : Aᴴ *ᵥ u = s • v) :
    svdEmbedding A *ᵥ Sum.elim u (-v) = (-s) • Sum.elim u (-v) := by
  apply svdEmbedding_eigenpair
  · simp [mulVec_neg, hu]
  · simp [hv]

theorem singularValue_sq_is_gramEigenvalue {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {i : ℕ} (hi : i < finrank 𝕜 E) :
    End.HasEigenvalue (T.adjoint ∘ₗ T) (T.singularValues i ^ 2) :=
  T.hasEigenvalue_adjoint_comp_self_sq_singularValues hi

end SVD
end TrefethenBau.Eigenvalues
