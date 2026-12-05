import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strang §1.5 — Triangular Factors and Row Exchanges
Fourth edition. Triangular solves, elimination factors, and selected problems.
-/

namespace Strang.Section01_05
open Matrix
open scoped Matrix

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

/-- If PA = LU, left multiplication by P sends Ax to L(Ux). -/
theorem plu_action {R n : Type*} [Semiring R] [Fintype n]
    (P A L U : Matrix n n R) (x : n → R) (h : P * A = L * U) :
    P *ᵥ (A *ᵥ x) = L *ᵥ (U *ᵥ x) := by
  simp only [Matrix.mulVec_mulVec, h]

/-- Exercise 1 in dimension two. Nonzero diagonal entries allow a unique solve. -/
theorem upper_triangular_solve {K : Type*} [Field K] (a b d p q : K)
    (ha : a ≠ 0) (hd : d ≠ 0) (x y : K) :
    (a*x + b*y = p ∧ d*y = q) ↔ x = (p - b*(q/d))/a ∧ y = q/d := by
  have eqd : d*y = q ↔ y = q/d := by rw [eq_div_iff hd, mul_comm y d]
  rw [eqd]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨(eq_div_iff ha).2 ?_, hy⟩
    rw [mul_comm x a, ← hy, ← hx, add_sub_cancel_right]
  · rintro ⟨hx, hy⟩
    have hx' := (eq_div_iff ha).1 hx
    rw [mul_comm x a, ← hy] at hx'
    exact ⟨by rw [hx', sub_add_cancel], hy⟩

/-- Exercise 2. The multiplier is 4 after eliminating the first column.
The diagonal of U gives pivots 5, 2, and 6. -/
theorem exercise02 :
    let L : Mat3 := !![1, 0, 0; 2, 1, 0; 1, 4, 1]
    let U : Mat3 := !![5, 7, 8; 0, 2, 3; 0, 0, 6]
    let E : Mat3 := !![1, 0, 0; -2, 1, 0; -1, 0, 1]
    L * U = !![5, 7, 8; 10, 16, 19; 5, 15, 26] ∧
    E * (L * U) = !![5, 7, 8; 0, 2, 3; 0, 8, 18] ∧
    (!![1, 0, 0; 0, 1, 0; 0, -4, 1] : Mat3) * (E * (L * U)) = U := by
  decide +kernel

/-- Exercise 3. The factor L and the combined elimination matrix are inverses. -/
theorem exercise03 :
    let L : Mat3 := !![1, 0, 0; 2, 1, 0; -1, -1, 1]
    let E : Mat3 := !![1, 0, 0; -2, 1, 0; -1, 1, 1]
    L * E = 1 ∧ E * L = 1 := by
  decide +kernel

/-- Exercise 4. The three requested LU factorizations. -/
theorem exercise04 :
    (!![1, 0; 4, 1] : Mat2) * !![2, 1; 0, 3] = !![2, 1; 8, 7] ∧
    (!![1, 0, 0; 1/3, 1, 0; 1/3, 1/4, 1] : Mat3) *
      !![3, 1, 1; 0, 8/3, 2/3; 0, 0, 5/2] = !![3, 1, 1; 1, 3, 1; 1, 1, 3] ∧
    (!![1, 0, 0; 1, 1, 0; 1, 1, 1] : Mat3) *
      !![1, 1, 1; 0, 3, 3; 0, 0, 4] = !![1, 1, 1; 1, 4, 4; 1, 4, 8] := by
  decide +kernel

/-- Exercise 5. The factors and a certificate for both triangular solves. -/
theorem exercise05 :
    let L : Mat3 := !![1, 0, 0; 0, 1, 0; 3, 0, 1]
    let U : Mat3 := !![2, 3, 3; 0, 5, 7; 0, 0, -1]
    L * U = !![2, 3, 3; 0, 5, 7; 6, 9, 8] ∧
    L *ᵥ ![2, 2, -1] = ![2, 2, 5] ∧
    U *ᵥ ![1, -1, 1] = ![2, 2, -1] := by
  decide +kernel

end Strang.Section01_05
