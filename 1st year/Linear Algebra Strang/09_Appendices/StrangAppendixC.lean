import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Strang Appendix C — Matrix Factorizations
Fourth edition. Selected exact factorizations and consequences of the factor identities.
-/
namespace Strang.AppendixC
open Matrix
open scoped Matrix

/-- LU factorization with a unit lower triangular factor. -/
theorem lu_determinant {K n : Type*} [CommRing K] [Fintype n] [LinearOrder n]
    (L U : Matrix n n K) (hl : L.BlockTriangular OrderDual.toDual)
    (hu : U.BlockTriangular id) (h : ∀ i, L i i = 1) :
    (L*U).det = ∏ i, U i i := by
  rw [Matrix.det_mul, Matrix.det_of_lowerTriangular L hl, Matrix.det_of_upperTriangular hu]
  simp [h]

/-- QR with orthonormal columns relates the Gram matrix to RᵀR. -/
theorem qr_gram {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n R) (T : Matrix n n R) (hQ : Qᵀ*Q = 1) :
    (Q*T)ᵀ*(Q*T) = Tᵀ*T := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc Tᵀ Qᵀ, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]

/-- In the polar factorization QH, the Gram matrix is H² when H is symmetric. -/
theorem polar_gram {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (Q H : Matrix n n R) (hq : Qᵀ*Q = 1) (hh : Hᵀ = H) :
    (Q*H)ᵀ*(Q*H) = H*H := by
  rw [qr_gram Q H hq, hh]

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ

/-- Original exercise. Certify LDU and Cholesky factorizations of the same matrix. -/
theorem exercise_ldu_cholesky :
    let A : Mat2 := !![4,2;2,5]
    let L : Mat2 := !![1,0;1/2,1]
    let D : Mat2 := diagonal ![4,4]
    let C : Mat2 := !![2,0;1,2]
    L*D*Lᵀ = A ∧ C*Cᵀ = A := by
  decide +kernel

/-- Original exercise. A rank-one pseudoinverse satisfies the four Penrose equations. -/
theorem exercise_pseudoinverse :
    let A : Mat2 := !![1,2;0,0]
    let B : Mat2 := !![1/5,0;2/5,0]
    A*B*A = A ∧ B*A*B = B ∧ (A*B)ᵀ = A*B ∧ (B*A)ᵀ = B*A := by
  decide +kernel

end Strang.AppendixC
