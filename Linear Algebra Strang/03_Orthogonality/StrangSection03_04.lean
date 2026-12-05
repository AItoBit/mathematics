import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-! # Strang §3.4 — Orthogonal Bases and Gram–Schmidt
Fourth edition. Orthogonalization, orthogonal products, and selected problems.
-/
namespace Strang.Section03_04
open Matrix
open scoped Matrix

variable {n : Type*} [Fintype n]

/-- Removing the component of b along a is the Gram–Schmidt step. -/
theorem gram_schmidt_step (a b : n → ℝ) (ha : a ⬝ᵥ a ≠ 0) :
    (b - ((a ⬝ᵥ b)/(a ⬝ᵥ a)) • a) ⬝ᵥ a = 0 := by
  rw [sub_dotProduct, smul_dotProduct, dotProduct_comm b a, smul_eq_mul, div_mul_cancel₀ _ ha, sub_self]

/-- Remove components along two orthogonal directions without bringing back
a component in the first direction. -/
theorem gram_schmidt_third (a b c : n → ℝ) (ha : a ⬝ᵥ a ≠ 0)
    (hb : b ⬝ᵥ b ≠ 0) (hab : a ⬝ᵥ b = 0) :
    let r := c - ((a ⬝ᵥ c)/(a ⬝ᵥ a)) • a
    let q := r - ((b ⬝ᵥ r)/(b ⬝ᵥ b)) • b
    q ⬝ᵥ a = 0 ∧ q ⬝ᵥ b = 0 := by
  dsimp only
  constructor
  · have hba : b ⬝ᵥ a = 0 := (dotProduct_comm b a).trans hab
    rw [sub_dotProduct, smul_dotProduct, gram_schmidt_step a c ha, hba]
    simp
  · exact gram_schmidt_step b _ hb

/-- Exercise 4. Products preserve the orthogonality certificate. -/
theorem orthogonal_product {R : Type*} [CommSemiring R] [DecidableEq n]
    (Q S : Matrix n n R) (hQ : Qᵀ * Q = 1) (hS : Sᵀ * S = 1) :
    (Q*S)ᵀ * (Q*S) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc Sᵀ Qᵀ, ← Matrix.mul_assoc Qᵀ,
    hQ, Matrix.one_mul, hS]

/-- Exercise 1. Orthogonal columns and an exact fit with C=-2 and D=1. -/
theorem exercise01 :
    let A : Matrix (Fin 4) (Fin 2) ℚ := !![1, -2; 1, -1; 1, 1; 1, 2]
    Aᵀ*A = !![4, 0; 0, 10] ∧ A *ᵥ ![-2, 1] = ![-4, -3, -1, 0] := by
  decide +kernel

/-- Exercises 2–3. Orthonormal columns recover b from its three projections. -/
theorem exercise02_03 :
    let Q : Matrix (Fin 3) (Fin 3) ℚ :=
      !![2/3, -1/3, 2/3; 2/3, 2/3, -1/3; -1/3, 2/3, 2/3]
    let b : Fin 3 → ℚ := ![0, 3, 0]
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Qᵀ *ᵥ b = ![2, 2, -1] ∧
      Q *ᵥ ![2, 2, 0] = ![2/3, 8/3, 2/3] ∧ Q *ᵥ ![2, 2, -1] = b := by
  decide +kernel

/-- An exact unnormalized QR step: A=WR and W has orthogonal columns. -/
theorem example_orthogonal_factorization :
    let A : Matrix (Fin 3) (Fin 2) ℚ := !![1, 1; 1, 0; 0, 1]
    let W : Matrix (Fin 3) (Fin 2) ℚ := !![1, 1/2; 1, -1/2; 0, 1]
    let R : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1/2; 0, 1]
    W * R = A ∧ Wᵀ * W = !![2, 0; 0, 3/2] := by
  decide +kernel

end Strang.Section03_04
