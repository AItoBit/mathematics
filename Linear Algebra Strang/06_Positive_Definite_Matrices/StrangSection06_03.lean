import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Strang §6.3 — Singular Value Decomposition
Fourth edition. Gram matrices, paired singular vectors, and the rank-one exercise.
-/
namespace Strang.Section06_03
open Matrix
open scoped Matrix

/-- A singular vector pair gives a right Gram eigenvector with eigenvalue σ². -/
theorem gram_eigenvector {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) (s : ℝ)
    (hAv : A *ᵥ v = s • u) (hAu : Aᵀ *ᵥ u = s • v) :
    (Aᵀ*A) *ᵥ v = (s^2) • v := by
  rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, hAu, smul_smul, pow_two]

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ
def rankOneMatrix : Mat2 := !![1,4; 2,8]

/-- Exercises 1–2(a). The unnormalized Gram eigenvectors. -/
theorem exercise01_02_gram :
    let B : Mat2 := !![5,20; 20,80]
    let C : Mat2 := !![17,34; 34,68]
    rankOneMatrixᵀ*rankOneMatrix = B ∧ rankOneMatrix*rankOneMatrixᵀ = C ∧
    B *ᵥ ![1,4] = ![85,340] ∧ B *ᵥ ![-4,1] = 0 ∧
    C *ᵥ ![1,2] = ![85,170] ∧ C *ᵥ ![-2,1] = 0 := by
  decide +kernel

/-- The rational directions used to normalize the two left and right columns. -/
theorem exercise02_directions :
    (![(1 : ℚ),2] ⬝ᵥ ![1,2]) = 5 ∧ (![(1 : ℚ),4] ⬝ᵥ ![1,4]) = 17 ∧
    (![(1 : ℚ),2] ⬝ᵥ ![-2,1]) = 0 ∧ (![(1 : ℚ),4] ⬝ᵥ ![-4,1]) = 0 := by
  decide +kernel

/-- Exercise 2(b). The rank-one SVD with σ₁=√5 √17, σ₂=0.
Multiplying the normalized left and right factors recovers A. -/
theorem exercise02_factorization :
    let s := Real.sqrt 5
    let t := Real.sqrt 17
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![1/s,-2/s; 2/s,1/s]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![1/t,-4/t; 4/t,1/t]
    let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![s*t,0]
    U*D*Vᵀ = !![1,4; 2,8] := by
  dsimp only
  have hs : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have ht : Real.sqrt 17 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.cons_val] <;> norm_num <;>
    field_simp <;> norm_num

/-- Normalizing the vectors (1,r) and (-r,1) gives orthonormal columns
when d²=1+r². This applies to both factors of Exercise 2. -/
theorem normalized_columns (r d : ℝ) (hd : d ≠ 0) (hs : d^2 = 1+r^2) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1/d,-r/d; r/d,1/d]
    Qᵀ * Q = 1 := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.cons_val,
      Matrix.one_apply] <;> norm_num <;> field_simp <;> nlinarith only [hs]

/-- The product √5 √17 is positive and its square is 85. -/
theorem singular_value_squared :
    0 < Real.sqrt 5 * Real.sqrt 17 ∧ (Real.sqrt 5 * Real.sqrt 17)^2 = 85 := by
  constructor
  · exact mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 (by norm_num))
  · rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
    norm_num

/-- The two factors in the concrete decomposition really are orthogonal. -/
theorem exercise02_orthogonal_factors :
    let s := Real.sqrt 5
    let t := Real.sqrt 17
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![1/s,-2/s; 2/s,1/s]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![1/t,-4/t; 4/t,1/t]
    Uᵀ*U = 1 ∧ Vᵀ*V = 1 := by
  dsimp only
  constructor
  · exact normalized_columns 2 (Real.sqrt 5)
      (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))
      (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]; norm_num)
  · exact normalized_columns 4 (Real.sqrt 17)
      (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))
      (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]; norm_num)

end Strang.Section06_03
