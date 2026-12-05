import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §7.3 — Computation of Eigenvalues
Fourth edition. Power and inverse-power steps, QR similarity, and Householder reflection.
-/
namespace Strang.Section07_03
open Matrix
open scoped Matrix

/-- A mode stays in its eigendirection in every power-method iteration. -/
theorem power_on_mode {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : n → ℝ) (l : ℝ) (h : A *ᵥ v = l • v) (k : ℕ) :
    A^k *ᵥ v = l^k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h,
                    smul_smul, pow_succ', mul_comm (l^k) l]

/-- One unshifted QR step A=QR, A'=RQ is an orthogonal similarity. -/
theorem qr_step_similarity {n : Type*} [Fintype n] [DecidableEq n]
    (Q R : Matrix n n ℝ) (h : Qᵀ*Q = 1) : Qᵀ*(Q*R)*Q = R*Q := by
  rw [← Matrix.mul_assoc Qᵀ, h, Matrix.one_mul]

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ
def exampleA : Mat2 := !![2,-1; -1,2]
def exampleInv : Mat2 := !![2/3,1/3; 1/3,2/3]

/-- Exercise 1. Three power steps from (1,0), with dominant mode (1,-1). -/
theorem exercise01 :
    exampleA *ᵥ ![1,0] = ![2,-1] ∧
    exampleA^2 *ᵥ ![1,0] = ![5,-4] ∧
    exampleA^3 *ᵥ ![1,0] = ![14,-13] := by
  decide +kernel

/-- Exercise 2. Three inverse steps and one Rayleigh-shifted inverse step. -/
theorem exercise02 :
    let u : Fin 2 → ℚ := ![3,4]
    exampleA*exampleInv = 1 ∧ exampleInv*exampleA = 1 ∧
    exampleInv^3 *ᵥ u = ![94/27,95/27] ∧
    (u ⬝ᵥ (exampleA *ᵥ u))/(u ⬝ᵥ u) = 26/25 ∧
    (exampleA - (26/25 : ℚ) • (1 : Mat2)) *ᵥ ![-4300/49,-4275/49] = u := by
  decide +kernel

/-- Exercise 6. For x=(3,4), v=(8,4) gives the reflection Hx=(-5,0). -/
theorem exercise06 :
    let H : Mat2 := !![-3/5,-4/5; -4/5,3/5]
    H = 1 - (2/80 : ℚ) • (!![64,32; 32,16] : Mat2) ∧
    Hᵀ = H ∧ H*H = 1 ∧ H *ᵥ ![3,4] = ![-5,0] := by
  decide +kernel

/-- Exercise 7. Extend the reflector by leaving the first coordinate fixed. -/
theorem exercise07 :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![1,3,4; 3,1,0; 4,0,0]
    let H : Matrix (Fin 3) (Fin 3) ℚ := !![1,0,0; 0,-3/5,-4/5; 0,-4/5,3/5]
    H*H = 1 ∧ H*A*H = !![1,-5,0; -5,9/25,12/25; 0,12/25,16/25] := by
  decide +kernel

end Strang.Section07_03
