import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Strang §4.3 — Formulas for the Determinant
Fourth edition. The permutation formula, Laplace expansion, and selected problems.
-/
namespace Strang.Section04_03
open Matrix
open scoped Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

theorem leibniz_formula (A : Matrix n n R) :
    A.det = ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, A (σ i) i :=
  Matrix.det_apply A

/-- Expansion along any row using signed minors. -/
theorem cofactor_expansion {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) R)
    (i : Fin (k+1)) :
    A.det = ∑ j : Fin (k+1),
      (-1)^(i.val+j.val) * A i j * (A.submatrix i.succAbove j.succAbove).det :=
  Matrix.det_succ_row A i

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℤ

/-- Exercises 1–2. The two sparse determinants and the first-row cofactor values. -/
theorem exercise01_02 :
    let A : Mat4 := !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0]
    let B : Mat4 := !![0, 0, 1, 2; 0, 3, 4, 5; 6, 7, 8, 9; 0, 0, 0, 1]
    A.det = 1 ∧ B.det = -18 ∧
      (fun j : Fin 4 => (-1 : ℤ)^j.val * (A.submatrix Fin.succ j.succAbove).det) =
        ![0, 1, 0, -1] ∧
      (fun j : Fin 4 => (-1 : ℤ)^j.val * (B.submatrix Fin.succ j.succAbove).det) =
        ![-4, 24, -18, 0] := by
  decide +kernel

/-- Exercise 3(c). A binary matrix can have determinant 2. -/
theorem exercise03_binary_counterexample :
    (!![0, 1, 1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).det = 2 := by
  decide +kernel

/-- Exercise 4(a). The entries min(i,j), with indices starting at 1, give unit pivots. -/
theorem exercise04a :
    let L : Mat4 := !![1, 0, 0, 0; 1, 1, 0, 0; 1, 1, 1, 0; 1, 1, 1, 1]
    let A : Mat4 := !![1, 1, 1, 1; 1, 2, 2, 2; 1, 2, 3, 3; 1, 2, 3, 4]
    L*Lᵀ = A ∧ A.det = 1 := by
  decide +kernel

/-- Exercise 4(b). The determinant for the nodes (2,6,8,10) is the product
of the first node and the three successive differences. -/
theorem exercise04b :
    (!![2, 2, 2, 2; 2, 6, 6, 6; 2, 6, 8, 8; 2, 6, 8, 10] : Mat4).det =
      2*(6-2)*(8-6)*(10-8) := by
  decide +kernel

end Strang.Section04_03
