import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Strang §5.5 — Complex Matrices
Fourth edition. Complex arithmetic, conjugate transpose, and unitary matrices.
-/
namespace Strang.Section05_05
open Matrix
open scoped Matrix

theorem unitary_product {n : Type*} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U*V)ᴴ * (U*V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Vᴴ Uᴴ, ← Matrix.mul_assoc Uᴴ,
    hU, Matrix.one_mul, hV]

theorem hermitian_product_iff_commute {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (A*B)ᴴ = A*B ↔ B*A = A*B := by
  rw [Matrix.conjTranspose_mul, hA, hB]

/-- Exercise 1. Exact coordinates and squared magnitudes. -/
theorem exercise01 :
    let z : ℂ := ⟨3, 4⟩
    let w : ℂ := ⟨1, -1⟩
    z+w = ⟨4, 3⟩ ∧ z*w = ⟨7, 1⟩ ∧ star z = ⟨3, -4⟩ ∧ star w = ⟨1, 1⟩ ∧
      Complex.normSq z = 25 ∧ Complex.normSq w = 2 := by
  norm_num [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.normSq_apply]

/-- Exercise 2(c). Squared magnitude one is preserved by multiplication. -/
theorem exercise02_unit_circle (z w : ℂ) (hz : Complex.normSq z = 1)
    (hw : Complex.normSq w = 1) : Complex.normSq (z*w) = 1 := by
  rw [Complex.normSq_mul, hz, hw, mul_one]

/-- A real quarter-turn has the complex eigenvalues i and -i. -/
theorem rotation_complex_eigenvectors :
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
    let i : ℂ := Complex.I
    J *ᵥ ![1, -i] = i • (![1, -i] : Fin 2 → ℂ) ∧
      J *ᵥ ![1, i] = (-i) • (![1, i] : Fin 2 → ℂ) := by
  dsimp only
  constructor <;> funext j <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Complex.I_mul_I]

end Strang.Section05_05
