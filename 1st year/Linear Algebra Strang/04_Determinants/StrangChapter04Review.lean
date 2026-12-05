import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang Chapter 4 — Review Exercises
Fourth edition. Selected exact computations and determinant identities.
-/
namespace Strang.Chapter04Review
open Matrix
open scoped Matrix

/-- Review 4.1. The second matrix has zero row sums. -/
theorem review01 :
    (!![1, 1, 1, 1; 1, 1, 1, 2; 1, 1, 3, 1; 1, 4, 1, 1] :
      Matrix (Fin 4) (Fin 4) ℤ).det = -6 ∧
    (!![2, -1, 0, -1; -1, 2, -1, 0; 0, -1, 2, -1; -1, 0, -1, 2] :
      Matrix (Fin 4) (Fin 4) ℤ).det = 0 := by
  decide +kernel

/-- Review 4.3. Scaling the first row triples the determinant, and the
following row subtraction preserves that value. -/
theorem review03 (A : Matrix (Fin 2) (Fin 2) ℚ) :
    let B := A.updateRow 0 ((3 : ℚ) • A 0)
    let C := B.updateRow 1 (B 1 + (-1 : ℚ) • B 0)
    C.det = 3*A.det := by
  dsimp only
  rw [Matrix.det_updateRow_add_smul_self _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

/-- Review 4.4. The replacement determinants are the solution coordinates. -/
theorem review04 :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![3, 2; 4, 3]
    let b : Fin 2 → ℚ := ![7, 11]
    A.det = 1 ∧ A.cramer b = ![-1, 5] ∧ A *ᵥ ![-1, 5] = b := by
  decide +kernel

/-- Review 4.5. An integer matrix with an integer inverse has unit determinant. -/
theorem review05 {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℤ) (h : A*B = 1) : A.det = 1 ∨ A.det = -1 := by
  have hd : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hd)

/-- Review 4.7. The edge determinant is positive and the volume is 27. -/
theorem review07 :
    |(!![-1, 2, 2; 2, -1, 2; 2, 2, -1] : Matrix (Fin 3) (Fin 3) ℤ).det| = 27 := by
  decide +kernel

end Strang.Chapter04Review
