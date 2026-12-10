import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

namespace BurdenFaires.Chapter07

/-- Row-sum bound for a matrix acting on a vector with uniformly bounded coordinates. -/
theorem row_sum_bound {I : Type*} [Fintype I] (A : Matrix I I ℝ) (x : I → ℝ)
    (B : ℝ) (hx : ∀ j, |x j| ≤ B) (i : I) :
    |(A *ᵥ x) i| ≤ (∑ j, |A i j|) * B := by
  unfold Matrix.mulVec dotProduct
  calc
    _ ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- Exercise 7.3.13(a), geometric error for the linear error recurrence. -/
theorem stationary_iteration_error {I : Type*} [Fintype I] (T : Matrix I I ℝ)
    (err : ℕ → I → ℝ) (q B : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hrows : ∀ i, ∑ j, |T i j| ≤ q) (hzero : ∀ i, |err 0 i| ≤ B)
    (hstep : ∀ n, err (n + 1) = T *ᵥ err n) (n : ℕ) (i : I) :
    |err n i| ≤ q ^ n * B := by
  induction n generalizing i with
  | zero => simpa using hzero i
  | succ n ih =>
    rw [hstep]
    calc
      _ ≤ (∑ j, |T i j|) * (q ^ n * B) := row_sum_bound T (err n) _ ih i
      _ ≤ q * (q ^ n * B) :=
        mul_le_mul_of_nonneg_right (hrows i) (mul_nonneg (pow_nonneg hq _) hB)
      _ = _ := by rw [pow_succ]; ring

noncomputable def jacobiMatrix {I : Type*} [DecidableEq I] (A : Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j => if i = j then 0 else -(A i j) / A i i

/-- Exercise 7.3.14, strict diagonal dominance bounds every Jacobi row sum by one. -/
theorem jacobi_row_contraction {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ)
    (h : ∀ i, (∑ j ∈ Finset.univ.erase i, |A i j|) < |A i i|) (i : I) :
    (∑ j, |jacobiMatrix A i j|) < 1 := by
  have hd : 0 < |A i i| := (Finset.sum_nonneg fun j _ => abs_nonneg (A i j)).trans_lt (h i)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hdiag : |jacobiMatrix A i i| = 0 := by simp [jacobiMatrix]
  rw [hdiag, add_zero]
  have hrow : (∑ j ∈ Finset.univ.erase i, |jacobiMatrix A i j|) =
      (∑ j ∈ Finset.univ.erase i, |A i j| / |A i i|) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [jacobiMatrix, (Finset.mem_erase.mp hj).1.symm, abs_div]
  -- After splitting off the diagonal, only off-diagonal ratios remain.
  calc
    _ = ∑ j ∈ Finset.univ.erase i, |A i j| / |A i i| := hrow
    _ = (∑ j ∈ Finset.univ.erase i, |A i j|) / |A i i| := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ < 1 := (div_lt_one hd).mpr (h i)

def sorCoordinate {K : Type*} [Field K] (omega old diagonal rhs lower upper : K) : K :=
  (1 - omega) * old + omega * ((rhs - lower - upper) / diagonal)

/-- At relaxation weight one, SOR reduces to the Gauss–Seidel coordinate update. -/
theorem sor_one_is_gauss_seidel {K : Type*} [Field K] (old diagonal rhs lower upper : K) :
    sorCoordinate 1 old diagonal rhs lower upper = (rhs - lower - upper) / diagonal := by
  simp [sorCoordinate]

/-- The symmetric two-by-two eigenpair model of Exercise 7.2.1(a). -/
theorem two_by_two_eigenpairs :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![2, -1; -1, 2]
    A *ᵥ ![1, -1] = ![3, -3] ∧ A *ᵥ ![1, 1] = ![1, 1] := by
  dsimp only
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- A condition bound starts from the exact residual equation for an inverse. -/
theorem residual_error_identity {I K : Type*} [Fintype I] [DecidableEq I] [Ring K]
    (A B : Matrix I I K) (x approx b : I → K) (hBA : B * A = 1)
    (hx : A *ᵥ x = b) :
    x - approx = B *ᵥ (b - A *ᵥ approx) := by
  rw [← hx, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]

/-- Exact line-search orthogonality in a conjugate-gradient step. -/
theorem cg_residual_orthogonal {I : Type*} [Fintype I] (r p Ap : I → ℝ)
    (h : dotProduct p Ap ≠ 0) :
    dotProduct p (fun i => r i - (dotProduct p r / dotProduct p Ap) * Ap i) = 0 := by
  let a := dotProduct p r / dotProduct p Ap
  change dotProduct p (fun i => r i - a * Ap i) = 0
  have hdot : dotProduct p (fun i => r i - a * Ap i) =
      dotProduct p r - a * dotProduct p Ap := by
    unfold dotProduct
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hdot]
  dsimp [a]
  rw [div_mul_cancel₀ _ h, sub_self]

/-- The matrices printed in Exercise 7.3.10. -/
def jacobiExercise : Matrix (Fin 3) (Fin 3) ℚ := !![0, -2, 2; -1, 0, -1; -2, -2, 0]
def gaussSeidelExercise : Matrix (Fin 3) (Fin 3) ℚ := !![0, -2, 2; 0, 2, -3; 0, 0, 2]

theorem jacobi_exercise_nilpotent :
    jacobiExercise * jacobiExercise * jacobiExercise = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jacobiExercise, Matrix.mul_apply, Fin.sum_univ_succ]

theorem gauss_seidel_exercise_eigenvalue_two :
    gaussSeidelExercise *ᵥ ![-1, 1, 0] = ![-2, 2, 0] := by
  funext i
  fin_cases i <;> norm_num [gaussSeidelExercise, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem sor_energy_factor_positive {omega : ℝ} (h₀ : 0 < omega) (h₂ : omega < 2) :
    0 < 2 / omega - 1 := by
  apply sub_pos.mpr
  exact (lt_div_iff₀ h₀).2 (by simpa using h₂)

end BurdenFaires.Chapter07
