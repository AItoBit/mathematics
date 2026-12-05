import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.NormNum

/-! # Strang §5.3 — Difference Equations and Powers
Fourth edition. Iteration, powers under conjugation, and selected population and Fibonacci examples.
-/
namespace Strang.Section05_03
open Matrix
open scoped Matrix

variable {R n : Type*} [Semiring R] [Fintype n] [DecidableEq n]

theorem recurrence_solution (A : Matrix n n R) (u : ℕ → n → R)
    (h : ∀ k, u (k+1) = A *ᵥ u k) (k : ℕ) :
    u k = A^k *ᵥ u 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [h, ih, Matrix.mulVec_mulVec, pow_succ']

theorem powers_of_diagonalization (S D T : Matrix n n R)
    (hST : S*T = 1) (hTS : T*S = 1) (k : ℕ) :
    (S*D*T)^k = S*D^k*T := by
  induction k with
  | zero => simp [hST]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      S * D^k * T * (S * D * T) = S * D^k * (T*S) * D * T := by
        simp only [Matrix.mul_assoc]
      _ = _ := by simp [hTS, Matrix.mul_assoc]

/-- Exercise 1. The Fibonacci recurrence gives F(k+3)=F(k)+2F(k+1). -/
theorem exercise01 (n : ℕ) : Even (Nat.fib (3*n)) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have h₁ := Nat.fib_add_two (n := 3*n+1)
    have h₂ := Nat.fib_add_two (n := 3*n)
    refine ⟨k+Nat.fib (3*n+1), ?_⟩
    have hi : 3*(n+1) = (3*n+1)+2 := by omega
    rw [hi, h₁, h₂, hk]
    omega

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

/-- Exercise 2. Three successive age shifts return the beetle population. -/
theorem exercise02 :
    let A : Mat3 := !![0, 0, 6; 1/2, 0, 0; 0, 1/3, 0]
    let u : Fin 3 → ℚ := ![3000, 0, 0]
    A^3 = 1 ∧ A *ᵥ u = ![0, 1500, 0] ∧ A^2 *ᵥ u = ![0, 0, 500] ∧
    A^4 *ᵥ u = ![0, 1500, 0] ∧ A^5 *ᵥ u = ![0, 0, 500] ∧ A^6 *ᵥ u = u := by
  decide +kernel

/-- Exercise 3. Three small matrix powers and the twentieth Fibonacci number. -/
theorem exercise03 :
    let A : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
    A^2 = !![2, 1; 1, 1] ∧ A^3 = !![3, 2; 2, 1] ∧ A^4 = !![5, 3; 3, 2] ∧
    (A^20) 0 1 = 6765 ∧ Nat.fib 20 = 6765 := by
  decide +kernel

end Strang.Section05_03
