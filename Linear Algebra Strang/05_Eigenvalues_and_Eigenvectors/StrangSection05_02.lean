import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul

/-! # Strang §5.2 — Diagonalization of a Matrix
Fourth edition. Eigenvector matrices and selected exact factorizations.
-/
namespace Strang.Section05_02
open Matrix
open scoped Matrix

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

theorem diagonalization_of_eigenvector_matrix (A S T : Matrix n n R) (d : n → R)
    (h : A*S = S*diagonal d) (hST : S*T = 1) : A = S*diagonal d*T := by
  rw [← h, Matrix.mul_assoc, hST, Matrix.mul_one]

/-- The columnwise eigenvector relation and the equation AS=SΛ are equivalent. -/
theorem eigenvector_matrix_iff (A S : Matrix n n R) (d : n → R) :
    A*S = S*diagonal d ↔ ∀ j, A *ᵥ S.col j = d j • S.col j := by
  constructor
  · intro h j
    funext i
    have hh := congrArg (fun M : Matrix n n R => M i j) h
    change (A*S) i j = (S*diagonal d) i j at hh
    rw [Matrix.mul_diagonal] at hh
    simpa [Matrix.col, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hh
  · intro h
    ext i j
    have hh := congrFun (h j) i
    rw [Matrix.mul_diagonal]
    simpa [Matrix.col, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hh

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

/-- Exercise 1, both factorizations, with inverse certificates. -/
theorem exercise01 :
    let S : Mat2 := !![1, 1; 1, -1]
    let Si : Mat2 := !![1/2, 1/2; 1/2, -1/2]
    let T : Mat2 := !![1, -1; 0, 2]
    let Ti : Mat2 := !![1, 1/2; 0, 1/2]
    S*Si = 1 ∧ Si*S = 1 ∧ T*Ti = 1 ∧ Ti*T = 1 ∧
    S * diagonal ![2, 0] * Si = !![1, 1; 1, 1] ∧
    T * diagonal ![2, 0] * Ti = !![2, 1; 0, 0] := by
  decide +kernel

/-- Exercise 3. Two choices of basis in the repeated zero eigenspace. -/
theorem exercise03 :
    let A : Mat3 := !![1, 1, 1; 1, 1, 1; 1, 1, 1]
    let D : Mat3 := diagonal ![3, 0, 0]
    let S : Mat3 := !![1, 1, 1; 1, -1, 0; 1, 0, -1]
    let T : Mat3 := !![1, 1, 0; 1, -1, 1; 1, 0, -1]
    A*S = S*D ∧ A*T = T*D ∧ S.det ≠ 0 ∧ T.det ≠ 0 := by
  decide +kernel

end Strang.Section05_02
