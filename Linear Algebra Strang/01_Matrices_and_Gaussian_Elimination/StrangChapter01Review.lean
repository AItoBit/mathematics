import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang Chapter 1 — Review Exercises
Fourth edition. Selected review problems with exact matrix computations.
-/

namespace Strang.Chapter01Review
open Matrix
open scoped Matrix

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

/-- Review 1.2. Products in both orders and certificates for all requested inverses. -/
theorem review02 :
    let A : Mat2 := !![1, 0; 2, 1]
    let B : Mat2 := !![1, 2; 0, 1]
    let Ai : Mat2 := !![1, 0; -2, 1]
    let Bi : Mat2 := !![1, -2; 0, 1]
    let ABi : Mat2 := !![5, -2; -2, 1]
    A * B = !![1, 2; 2, 5] ∧ B * A = !![5, 2; 2, 1] ∧
    A * Ai = 1 ∧ Ai * A = 1 ∧ B * Bi = 1 ∧ Bi * B = 1 ∧
    (A * B) * ABi = 1 ∧ ABi * (A * B) = 1 := by
  decide +kernel

/-- Review 1.4. The solutions of the two systems are unique. -/
theorem review04 (u v w : ℝ) :
    ((u + w = 4 ∧ u + v = 3 ∧ u + v + w = 6) ↔ u = 1 ∧ v = 2 ∧ w = 3) ∧
    ((v + w = 0 ∧ u + w = 0 ∧ u + v = 6) ↔ u = 3 ∧ v = 3 ∧ w = -3) := by
  constructor <;> constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Review 1.5. One system factors directly and the other after a first-row swap. -/
theorem review05 :
    (!![1, 0, 0; 1, 1, 0; 1, 1, 1] : Mat3) * !![1, 0, 1; 0, 1, -1; 0, 0, 1] =
      !![1, 0, 1; 1, 1, 0; 1, 1, 1] ∧
    (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Mat3) * !![0, 1, 1; 1, 0, 1; 1, 1, 0] =
      (!![1, 0, 0; 0, 1, 0; 1, 1, 1] : Mat3) * !![1, 0, 1; 0, 1, 1; 0, 0, -2] := by
  decide +kernel

/-- Review 1.9. The free parameter gives distinct solutions. -/
theorem review09 (x y : ℝ) :
    (x + y = 1 ∧ 2*x + 2*y = 2) ↔ y = 1 - x := by
  constructor
  · rintro ⟨h₁, h₂⟩
    linarith
  · intro h
    exact ⟨by linarith, by linarith⟩

/-- Review 1.11. Power and scaling act differently on the diagonal. -/
theorem review11 :
    let E : Mat2 := !![1, 0; 1, 1]
    E ^ 2 = !![1, 0; 2, 1] ∧ E ^ 8 = !![1, 0; 8, 1] ∧
      (8 : ℚ) • E = !![8, 0; 8, 8] := by
  decide +kernel

/-- Review 1.12(2). Two symmetric factors can have a nonsymmetric product. -/
theorem review12_counterexample :
    let A : Mat2 := !![1, 0; 0, 0]
    let B : Mat2 := !![0, 1; 1, 0]
    Aᵀ = A ∧ Bᵀ = B ∧ (A * B)ᵀ ≠ A * B := by
  decide +kernel

/-- Review 1.13. Solve Lc=e₃ and Ux=c. The resulting vector is the third inverse column. -/
theorem review13 :
    let L : Mat3 := !![1, 0, 0; 4, 1, 0; 1, 0, 1]
    let U : Mat3 := !![2, 2, 4; 0, 1, 3; 0, 0, 1]
    let x : Fin 3 → ℚ := ![1, -3, 1]
    L *ᵥ ![0, 0, 1] = ![0, 0, 1] ∧
    U *ᵥ x = ![0, 0, 1] ∧ (L * U) *ᵥ x = ![0, 0, 1] := by
  decide +kernel

end Strang.Chapter01Review
