import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Strang Chapter 5 — Review Exercises
Fourth edition. Selected exact eigenvalue, projection and compounding calculations.
-/
namespace Strang.Chapter05Review
open Matrix
open scoped Matrix

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ

/-- Review 5.1. Each change-of-basis matrix has independent columns. -/
theorem review01 :
    let A : Mat2 := !![1, 0; 2, 3]
    let B : Mat2 := !![7, 2; -15, -4]
    let S : Mat2 := !![1, 0; -1, 1]
    let T : Mat2 := !![1, 2; -3, -5]
    S.det ≠ 0 ∧ T.det ≠ 0 ∧ A*S = S*diagonal ![1, 3] ∧ B*T = T*diagonal ![1, 2] := by
  decide +kernel

/-- Review 5.3–5.4. The reconstructed matrix is an orthogonal projection. -/
theorem review03_04 :
    let P : Mat2 := !![4/5, -2/5; -2/5, 1/5]
    Pᵀ = P ∧ P.trace = 1 ∧ P.det = 0 ∧ P*P = P ∧
    P *ᵥ ![1, 2] = 0 ∧ P *ᵥ ![2, -1] = ![2, -1] := by
  decide +kernel

/-- Review 5.7. Forty percent compounded quarterly yields less than fifty percent annually. -/
theorem review07 : (1 + (40 : ℚ)/100/4)^4 < 1 + (50 : ℚ)/100 := by
  decide +kernel

/-- Review 5.8(b). A triangular nondiagonal matrix can be similar to a diagonal one. -/
theorem review08b :
    let A : Mat2 := !![1, 1; 0, 2]
    let S : Mat2 := !![1, 1; 0, 1]
    let T : Mat2 := !![1, -1; 0, 1]
    S*T = 1 ∧ T*S = 1 ∧ T*A*S = diagonal ![1, 2] ∧ A 0 1 ≠ 0 := by
  decide +kernel

end Strang.Chapter05Review
