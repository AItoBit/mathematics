import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith

/-! # Strang Appendix E — Teaching Routines
Fourth edition. Executable exact rational implementations inspired by
the listed Cramer, projection and tridiagonal routines.
-/
namespace Strang.AppendixE
open Matrix
open scoped Matrix

def cramerSolve {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) (b : n → ℚ) : Option (n → ℚ) :=
  if A.det = 0 then none else some (A.det⁻¹ • A.cramer b)

theorem cramerSolve_sound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) (b x : n → ℚ) (h : cramerSolve A b = some x) :
    A *ᵥ x = b := by
  unfold cramerSolve at h
  split at h
  · contradiction
  · rename_i hd
    injection h with he
    rw [← he, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem cramerSolve_none_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) (b : n → ℚ) : cramerSolve A b = none ↔ A.det = 0 := by
  by_cases h : A.det = 0 <;> simp [cramerSolve, h]

def projectLine {n : Type*} [Fintype n] (a b : n → ℚ) : n → ℚ :=
  ((a ⬝ᵥ b)/(a ⬝ᵥ a)) • a

theorem projectLine_residual {n : Type*} [Fintype n] (a b : n → ℚ) (h : a ⬝ᵥ a ≠ 0) :
    a ⬝ᵥ (b-projectLine a b) = 0 := by
  rw [projectLine, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

def tridiagonal (n : ℕ) (lower diag upper : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if i = j then diag else if i.val = j.val+1 then lower
    else if j.val = i.val+1 then upper else 0

theorem tridiagonal_outside_band (n : ℕ) (a b c : ℚ) (i j : Fin n)
    (h : i ≠ j) (h₁ : i.val ≠ j.val+1) (h₂ : j.val ≠ i.val+1) :
    tridiagonal n a b c i j = 0 := by
  simp [tridiagonal,h,h₁,h₂]

/-- Original exercise. Check the three routines on exact rational data. -/
theorem exercise_exact_examples :
    cramerSolve (!![2,-1; -1,2] : Matrix (Fin 2) (Fin 2) ℚ) ![0,3] = some ![1,2] ∧
    projectLine (![1,1] : Fin 2 → ℚ) ![0,4] = ![2,2] ∧
    tridiagonal 3 (-1) 2 (-1) = !![2,-1,0; -1,2,-1; 0,-1,2] := by
  decide +kernel

end Strang.AppendixE
