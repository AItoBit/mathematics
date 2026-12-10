import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected results from Hillier and Lieberman,
*Introduction to Operations Research*, 9th edition, Chapter 5. -/

open Matrix Finset
open scoped BigOperators Matrix

namespace HillierLieberman.Chapter05

/-- A unique optimum cannot be a strict convex combination of distinct feasible points.
The hypotheses describe the objective values at the two endpoints and at their mixture. -/
theorem unique_optimum_not_strict_mixture {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (feasible : Set V) (f : V →ₗ[ℝ] ℝ) {x y z : V} {t : ℝ}
    (hy : y ∈ feasible) (hz : z ∈ feasible)
    (hmax : ∀ w ∈ feasible, f w ≤ f x)
    (hunique : ∀ w ∈ feasible, f w = f x → w = x)
    (ht₀ : 0 < t) (ht₁ : t < 1) (h : x = (1 - t) • y + t • z) :
    y = x ∧ z = x := by
  have hy' := hmax y hy
  have hz' := hmax z hz
  have he : f x = (1 - t) * f y + t * f z := by
    conv_lhs => rw [h]
    simp [smul_eq_mul]
  have hp : 0 < 1 - t := sub_pos.mpr ht₁
  have h₁ : f y = f x := by
    apply le_antisymm hy'
    by_contra! hlt
    have ha := mul_lt_mul_of_pos_left hlt hp
    have hb := mul_le_mul_of_nonneg_left hz' ht₀.le
    linarith
  have h₂ : f z = f x := by
    apply le_antisymm hz'
    by_contra! hlt
    have ha := mul_le_mul_of_nonneg_left hy' hp.le
    have hb := mul_lt_mul_of_pos_left hlt ht₀
    linarith
  exact ⟨hunique y hy h₁, hunique z hz h₂⟩

section MatrixForm

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- The basic part of a feasible augmented solution satisfies the simplex dictionary. -/
theorem basic_dictionary {B D : Matrix I I ℝ} (h : D * B = 1)
    (N : Matrix I J ℝ) (b x : I → ℝ) (y : J → ℝ)
    (he : B *ᵥ x + N *ᵥ y = b) :
    x = D *ᵥ b - (D * N) *ᵥ y := by
  have hh := congrArg (fun w ↦ D *ᵥ w) he
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at hh
  exact eq_sub_of_add_eq hh

/-- The nonbasic coordinates are zero at the basic solution. -/
theorem basic_solution_unique {B D : Matrix I I ℝ} (h : D * B = 1)
    (b x : I → ℝ) (hx : B *ᵥ x = b) : x = D *ᵥ b := by
  have hh := congrArg (fun w ↦ D *ᵥ w) hx
  rwa [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at hh

/-- With nonbasic entries fixed to zero, the inverse generates the basic solution. -/
theorem basic_solution_exists {B D : Matrix I I ℝ} (h : B * D = 1)
    (b : I → ℝ) : B *ᵥ (D *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- The matrix form of the objective dictionary. Objective coefficients on
nonbasic variables are cN − (cB D) N in the maximization convention. -/
theorem objective_dictionary {B D : Matrix I I ℝ} (h : D * B = 1)
    (N : Matrix I J ℝ) (b x cB : I → ℝ) (y cN : J → ℝ)
    (he : B *ᵥ x + N *ᵥ y = b) :
    cB ⬝ᵥ x + cN ⬝ᵥ y =
      (cB ᵥ* D) ⬝ᵥ b + (cN - (cB ᵥ* D) ᵥ* N) ⬝ᵥ y := by
  rw [basic_dictionary h N b x y he, dotProduct_sub, dotProduct_mulVec,
    dotProduct_mulVec, ← Matrix.vecMul_vecMul, sub_dotProduct]
  ring

/-- Nonpositive reduced costs certify the basic objective as an upper bound
for every nonnegative nonbasic assignment satisfying the equality system. -/
theorem reduced_cost_optimality {B D : Matrix I I ℝ} (h : D * B = 1)
    (N : Matrix I J ℝ) (b x cB : I → ℝ) (y cN : J → ℝ)
    (he : B *ᵥ x + N *ᵥ y = b) (hy : ∀ j, 0 ≤ y j)
    (hc : ∀ j, (cN - (cB ᵥ* D) ᵥ* N) j ≤ 0) :
    cB ⬝ᵥ x + cN ⬝ᵥ y ≤ (cB ᵥ* D) ⬝ᵥ b := by
  rw [objective_dictionary h N b x cB y cN he]
  have hh : ((cN - (cB ᵥ* D) ᵥ* N) ⬝ᵥ y) ≤ 0 :=
    sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hc j) (hy j)
  linarith

/-- The same basis remains optimal after an RHS change whenever its updated
basic coordinates are nonnegative. The reduced costs do not involve the RHS. -/
theorem rhs_change_preserves_basis_optimality {B D : Matrix I I ℝ}
    (hDB : D * B = 1) (hBD : B * D = 1) (N : Matrix I J ℝ)
    (cB b' : I → ℝ) (cN : J → ℝ) (hb : ∀ i, 0 ≤ (D *ᵥ b') i)
    (hc : ∀ j, (cN - (cB ᵥ* D) ᵥ* N) j ≤ 0) :
    B *ᵥ (D *ᵥ b') + N *ᵥ (0 : J → ℝ) = b' ∧
    (∀ i, 0 ≤ (D *ᵥ b') i) ∧
    ∀ (x : I → ℝ) (y : J → ℝ), B *ᵥ x + N *ᵥ y = b' →
      (∀ j, 0 ≤ y j) → cB ⬝ᵥ x + cN ⬝ᵥ y ≤ cB ⬝ᵥ (D *ᵥ b') := by
  refine ⟨by rw [basic_solution_exists hBD, Matrix.mulVec_zero, add_zero], hb, ?_⟩
  intro x y he hy
  rw [dotProduct_mulVec]
  exact reduced_cost_optimality hDB N b' x cB y cN he hy hc

/-- The revised method can update the inverse by multiplying by the inverse of
the transformed basis exchange matrix. -/
theorem revised_inverse_update {B D E F : Matrix I I ℝ}
    (hDB : D * B = 1) (hBD : B * D = 1) (hFE : F * E = 1) (hEF : E * F = 1) :
    (F * D) * (B * E) = 1 ∧ (B * E) * (F * D) = 1 := by
  constructor
  · rw [← mul_assoc, mul_assoc F D B, hDB, mul_one, hFE]
  · rw [← mul_assoc, mul_assoc B E F, hEF, mul_one, hBD]

end MatrixForm

section Wyndor

/-- Wyndor's final basis, ordered as in the final tableau: x₃, x₂, x₁. -/
def wyndorBasis : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 1; 0, 2, 0; 0, 2, 3]

def wyndorInverse : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 1/3, -1/3; 0, 1/2, 0; 0, -1/3, 1/3]

def wyndorNonbasic : Matrix (Fin 3) (Fin 2) ℚ :=
  !![0, 0; 1, 0; 0, 1]

theorem wyndor_basis_inverse :
    wyndorBasis * wyndorInverse = 1 ∧ wyndorInverse * wyndorBasis = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [wyndorBasis, wyndorInverse, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

theorem wyndor_basic_coordinates : wyndorInverse *ᵥ (![4, 12, 18] : Fin 3 → ℚ) = ![2, 6, 2] := by
  funext i
  fin_cases i <;>
    norm_num [wyndorInverse, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem wyndor_nonbasic_columns :
    wyndorInverse * wyndorNonbasic = !![1/3, -1/3; 1/2, 0; -1/3, 1/3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [wyndorInverse, wyndorNonbasic, Matrix.mul_apply, Fin.sum_univ_succ]

theorem wyndor_cost_multipliers :
    (![0, 5, 3] : Fin 3 → ℚ) ᵥ* wyndorInverse = ![0, 3/2, 1] := by
  funext i
  fin_cases i <;>
    norm_num [wyndorInverse, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

/-- The inverse at the previous Wyndor basis (x₃, x₂, x₅). -/
def wyndorPreviousInverse : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; 0, 1/2, 0; 0, -1, 1]

def wyndorUpdate : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, -1/3; 0, 1, 0; 0, 0, 1/3]

theorem wyndor_revised_update : wyndorUpdate * wyndorPreviousInverse = wyndorInverse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [wyndorUpdate, wyndorPreviousInverse, wyndorInverse, Matrix.mul_apply, Fin.sum_univ_succ]

end Wyndor

end HillierLieberman.Chapter05
