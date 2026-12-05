import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

/-! # Strang §1.6 — Inverses and Transposes
Fourth edition. Two-sided inverse certificates and selected problems.
-/

namespace Strang.Section01_06
open Matrix
open scoped Matrix

section General

variable {R n : Type*} [Semiring R] [Fintype n] [DecidableEq n]

/-- A left inverse equals a right inverse when both exist. -/
theorem inverse_unique (A L B : Matrix n n R) (hL : L * A = 1) (hB : A * B = 1) :
    L = B := by
  calc
    L = L * (A * B) := by rw [hB, Matrix.mul_one]
    _ = B := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]

/-- Exercise 4(a), cancellation by an inverse on the left. -/
theorem exercise04_cancel {p : Type*} (A L : Matrix n n R) (B C : Matrix n p R)
    (hL : L * A = 1) (h : A * B = A * C) : B = C := by
  have h' := congrArg (fun X => L * X) h
  simpa only [← Matrix.mul_assoc, hL, Matrix.one_mul] using h'

/-- Exercise 5. An inverse for A² gives a two-sided inverse for A. -/
theorem exercise05 (A B : Matrix n n R) (hL : B * (A * A) = 1)
    (hR : (A * A) * B = 1) : A * (A * B) = 1 ∧ (A * B) * A = 1 := by
  have h₁ : (B * A) * A = 1 := by rwa [Matrix.mul_assoc]
  have h₂ : A * (A * B) = 1 := by rwa [← Matrix.mul_assoc]
  have heq := inverse_unique A (B * A) (A * B) h₁ h₂
  exact ⟨h₂, heq ▸ h₁⟩

end General

theorem transpose_reverses_product {R m n p : Type*} [CommSemiring R] [Fintype n]
    (A : Matrix m n R) (B : Matrix n p R) : (A * B)ᵀ = Bᵀ * Aᵀ :=
  Matrix.transpose_mul A B

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

/-- Exercise 1(a,b). Explicit inverses on both sides. -/
theorem exercise01 :
    let A : Mat2 := !![0, 2; 3, 0]
    let Ai : Mat2 := !![0, 1/3; 1/2, 0]
    let B : Mat2 := !![2, 0; 4, 2]
    let Bi : Mat2 := !![1/2, 0; -1, 1/2]
    A * Ai = 1 ∧ Ai * A = 1 ∧ B * Bi = 1 ∧ Bi * B = 1 := by
  decide +kernel

/-- Exercise 2(a). The transpose gives the inverse for each permutation. -/
theorem exercise02 :
    let P : Mat3 := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
    let Q : Mat3 := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    P * Pᵀ = 1 ∧ Pᵀ * P = 1 ∧ Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 := by
  decide +kernel

/-- Exercise 4(b). A left factor can lose information. -/
theorem exercise04_counterexample :
    let A : Mat2 := !![1, 0; 0, 0]
    let B : Mat2 := !![0, 0; 1, 0]
    A * B = A * 0 ∧ B ≠ 0 := by
  decide +kernel

/-- Exercise 6. Candidate inverses certified by multiplication on both sides. -/
theorem exercise06 :
    let A : Mat3 := !![1, 0, 0; 1, 1, 1; 0, 0, 1]
    let Ai : Mat3 := !![1, 0, 0; -1, 1, -1; 0, 0, 1]
    let B : Mat3 := !![2, -1, 0; -1, 2, -1; 0, -1, 2]
    let Bi : Mat3 := !![3/4, 1/2, 1/4; 1/2, 1, 1/2; 1/4, 1/2, 3/4]
    let C : Mat3 := !![0, 0, 1; 0, 1, 1; 1, 1, 1]
    let Ci : Mat3 := !![0, -1, 1; -1, 1, 0; 1, 0, 0]
    A * Ai = 1 ∧ Ai * A = 1 ∧ B * Bi = 1 ∧ Bi * B = 1 ∧ C * Ci = 1 ∧ Ci * C = 1 := by
  decide +kernel

end Strang.Section01_06
