import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Lee, Introduction to Smooth Manifolds, Chapter 20 -/

open NormedSpace
open scoped Matrix

namespace Lee.Chapter20

/-- The commuting direction of Problem 20-8 in a real Banach algebra. -/
theorem exp_add_commuting {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {X Y : A} (h : Commute X Y) :
    exp ℝ (X + Y) = exp ℝ X * exp ℝ Y :=
  exp_add_of_commute h

/-- Problem 20-5, the diagonal generator. -/
theorem exp_diagonal_generator (t : ℝ) (a : Fin 3 → ℝ) :
    exp ℝ (Matrix.diagonal fun i ↦ t * a i) =
      Matrix.diagonal (fun i ↦ exp ℝ (t * a i)) :=
  by
    rw [Matrix.exp_diagonal]
    rw [Pi.exp_def]

/-- Exponentials admit exponential square roots. -/
theorem exp_square_root (B : Matrix (Fin 2) (Fin 2) ℝ) :
    exp ℝ ((1 / 2 : ℝ) • B) ^ 2 = exp ℝ B := by
  have h : (2 : ℕ) • ((1 / 2 : ℝ) • B) = B := by
    rw [two_nsmul, ← add_smul]
    norm_num
  exact (Matrix.exp_nsmul ℝ 2 ((1 / 2 : ℝ) • B)).symm.trans (congrArg (exp ℝ) h)

/-- The matrix from Problem 20-6(b) has no real matrix square root. -/
theorem diagonal_no_square_root (C : Matrix (Fin 2) (Fin 2) ℝ) :
    C ^ 2 ≠ !![-2, 0; 0, -(1 / 2)] := by
  intro h
  have hc : C * !![-2, 0; 0, -(1 / 2)] = !![-2, 0; 0, -(1 / 2)] * C := by
    rw [← h, pow_two, Matrix.mul_assoc]
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hz : C 0 1 = 0 := by linarith
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) h
  simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, hz] at h00
  nlinarith [sq_nonneg (C 0 0)]

/-- Problem 20-6(b). The specified determinant-one matrix is outside the range
of the real matrix exponential, even without the trace-zero restriction. -/
theorem diagonal_not_exponential (B : Matrix (Fin 2) (Fin 2) ℝ) :
    exp ℝ B ≠ !![-2, 0; 0, -(1 / 2)] :=
  fun h ↦ diagonal_no_square_root _ ((exp_square_root B).trans h)

end Lee.Chapter20
