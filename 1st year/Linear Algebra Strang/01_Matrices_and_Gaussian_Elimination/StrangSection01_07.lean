import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Strang §1.7 — Special Matrices and Applications
Fourth edition. Finite differences, tridiagonal factors, and exact arithmetic.
-/

namespace Strang.Section01_07
open Matrix
open scoped Matrix

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℚ
abbrev Mat5 := Matrix (Fin 5) (Fin 5) ℚ

def dirichlet3 : Mat3 := !![2, -1, 0; -1, 2, -1; 0, -1, 2]
def dirichlet4 : Mat4 := !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 2]

/-- Exercise 1. The LDLᵀ factors and their pivot product. -/
theorem exercise01 :
    let L : Mat4 := !![1, 0, 0, 0; -1/2, 1, 0, 0; 0, -2/3, 1, 0; 0, 0, -3/4, 1]
    let D : Mat4 := diagonal ![2, 3/2, 4/3, 5/4]
    L * D * Lᵀ = dirichlet4 ∧ (2 : ℚ) * (3/2) * (4/3) * (5/4) = 5 := by
  decide +kernel

theorem exercise01_det : dirichlet4.det = 5 := by
  decide +kernel

/-- Exercise 2 on the five-point grid of equation (6).
After replacing the first diagonal entry by 1, all pivots equal 1. -/
theorem exercise02 :
    let L : Mat5 := !![1, 0, 0, 0, 0; -1, 1, 0, 0, 0; 0, -1, 1, 0, 0;
      0, 0, -1, 1, 0; 0, 0, 0, -1, 1]
    L * Lᵀ = !![1, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, 0;
      0, 0, -1, 2, -1; 0, 0, 0, -1, 2] := by
  decide +kernel

/-- Exercise 3. Substituting u₀=u₁ and u₆=u₅ gives endpoint diagonal entries 1. -/
def neumann5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, 0;
    0, 0, -1, 2, -1; 0, 0, 0, -1, 1]

theorem exercise03_constant_kernel (c : ℝ) : neumann5 *ᵥ (fun _ => c) = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> simp [neumann5, Matrix.cons_val] <;> linarith

/-- Exercise 4. Centered differences with h=1/4 give this system. -/
theorem exercise04 :
    let A : Mat3 := !![33, -16, 0; -16, 33, -16; 0, -16, 33]
    A *ᵥ ![2657/76164, 65/1154, 3811/76164] = ![1/4, 1/2, 3/4] := by
  decide +kernel

/-- Exercise 5, discrete solution with forcing amplitude c (c=π²/4 in the text). -/
theorem exercise05 (c : ℚ) :
    dirichlet3 *ᵥ ![c/2, 0, -c/2] = ![c, 0, -c] := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [dirichlet3, Matrix.cons_val] <;> linarith

/-- Exercise 7, exact arithmetic part. -/
theorem exercise07 :
    let H : Mat3 := !![1, 1/2, 1/3; 1/2, 1/3, 1/4; 1/3, 1/4, 1/5]
    let Hi : Mat3 := !![9, -36, 30; -36, 192, -180; 30, -180, 180]
    H * Hi = 1 ∧ Hi * H = 1 := by
  decide +kernel

end Strang.Section01_07
