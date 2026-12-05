import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Strang §7.1 — Introduction
Fourth edition. Residuals, direct solves, and the pivoting example at the transition to §7.2.
-/
namespace Strang.Section07_01
open Matrix
open scoped Matrix

/-- The residual is the image of the forward error. -/
theorem residual_is_image_of_error {R m n : Type*} [Ring R] [Fintype n]
    (A : Matrix m n R) (x y : n → R) (b : m → R) (hx : A *ᵥ x = b) :
    b - A *ᵥ y = A *ᵥ (x-y) := by
  rw [Matrix.mulVec_sub, hx]

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ

/-- The two matrices in the introductory comparison. -/
theorem comparison_determinants :
    (!![1,1; 1,10001/10000] : Mat2).det = 1/10000 ∧
    (!![1/10000,1; 1,1] : Mat2).det = -9999/10000 := by
  decide +kernel

/-- Interchange the rows of B so the first pivot is 1, then eliminate.
The factorization records both operations exactly. -/
theorem pivoting_certificate :
    let B : Mat2 := !![1/10000,1; 1,1]
    let P : Mat2 := !![0,1; 1,0]
    let L : Mat2 := !![1,0; 1/10000,1]
    let U : Mat2 := !![1,1; 0,9999/10000]
    P*P = 1 ∧ P*B = L*U := by
  decide +kernel

/-- The near-rank-one comparison matrix sends (1,-1) to a tiny vector. -/
theorem sensitive_direction :
    (!![1,1; 1,10001/10000] : Mat2) *ᵥ ![1,-1] = ![0,-1/10000] := by
  decide +kernel

end Strang.Section07_01
