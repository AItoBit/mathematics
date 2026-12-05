import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Strang Appendix B — The Jordan Form
Fourth edition. Jordan chains, nilpotent terms, and selected exercises.
-/
namespace Strang.AppendixB
open Matrix
open scoped Matrix

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

/-- Exercise 1. Exact similarity certificates: AS=SJ and BT=TJ'. -/
theorem exercise01 :
    let A : Mat2 := !![1,1;1,1]
    let S : Mat2 := !![1,1;1,-1]
    let B : Mat3 := !![0,1,2;0,0,0;0,0,0]
    let T : Mat3 := !![1,0,0;0,1,-2;0,0,1]
    S.det ≠ 0 ∧ T.det ≠ 0 ∧ A*S = S*diagonal ![2,0] ∧
      B*T = T*!![0,1,0;0,0,0;0,0,0] := by
  decide +kernel

/-- Exercise 2. A chain x₁,x₂ produces exp(λt)(x₂+t x₁). -/
theorem generalized_eigenmode {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (v w : n → ℝ) (l t : ℝ) (i : n)
    (hv : A *ᵥ v = l • v) (hw : A *ᵥ w = l • w + v) :
    HasDerivAt (fun s => Real.exp (l*s)*(w i+s*v i))
      ((A *ᵥ (Real.exp (l*t) • (w+t • v))) i) t := by
  have he := ((hasDerivAt_id t).const_mul l).exp
  have hi := (((hasDerivAt_id t).mul_const (v i)).const_add (w i))
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hw, hv]
  convert he.mul hi using 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq, mul_one, one_mul]
  ring

/-- Exercise 3. For B²=0 the truncated exponential I+tB satisfies the
matrix differential equation's right-hand side identically. -/
theorem nilpotent_exponential_rhs {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (B : Matrix n n R) (h : B*B = 0) (t : R) :
    B*(1+t • B) = B := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h, smul_zero, add_zero]

/-- Exercise 4. Reversing a three-element Jordan chain transposes its block. -/
theorem exercise04 (l : ℚ) :
    let P : Mat3 := !![0,0,1;0,1,0;1,0,0]
    let J : Mat3 := !![l,1,0;0,l,1;0,0,l]
    P*P = 1 ∧ P*J*P = Jᵀ := by
  constructor
  · decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.cons_val]

/-- Exercise 7. A two-by-two Jordan block with a superdiagonal 1
cannot be idempotent over a field. -/
theorem exercise07 {K : Type*} [Field K] (l : K) :
    let J : Matrix (Fin 2) (Fin 2) K := !![l,1;0,l]
    J*J ≠ J := by
  dsimp only
  intro h
  have h₁ := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) h
  have h₂ := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
  have hz : l*(l-1) = 0 := by linear_combination h₁
  rcases mul_eq_zero.mp hz with hl | hl
  · simp [hl] at h₂
  · have h' : l = 1 := sub_eq_zero.mp hl
    rw [h'] at h₂
    exact one_ne_zero (add_left_cancel (show (1:K)+1 = 1+0 by simp_all))

end Strang.AppendixB
