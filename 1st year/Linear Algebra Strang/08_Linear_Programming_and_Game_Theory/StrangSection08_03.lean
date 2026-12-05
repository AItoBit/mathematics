import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §8.3 — The Dual Problem
Fourth edition. Weak duality, the duality gap, and optimality certificates.
-/
namespace Strang.Section08_03
open Matrix
open scoped Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The duality gap is the sum of primal and dual slack contributions. -/
theorem duality_gap (A : Matrix m n ℝ) (b y : m → ℝ) (c x : n → ℝ) :
    c ⬝ᵥ x - y ⬝ᵥ b =
      (c - y ᵥ* A) ⬝ᵥ x + y ⬝ᵥ (A *ᵥ x - b) := by
  rw [sub_dotProduct, dotProduct_sub, Matrix.dotProduct_mulVec]
  ring

theorem weak_duality (A : Matrix m n ℝ) (b y : m → ℝ) (c x : n → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i)
    (hp : ∀ i, b i ≤ (A *ᵥ x) i) (hd : ∀ j, (y ᵥ* A) j ≤ c j) :
    y ⬝ᵥ b ≤ c ⬝ᵥ x := by
  apply sub_nonneg.mp
  rw [duality_gap A b y c x]
  exact add_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (sub_nonneg.mpr (hd j)) (hx j)))
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hy i) (sub_nonneg.mpr (hp i))))

/-- Complementary slackness implies equality of primal and dual objectives. -/
theorem complementary_slackness (A : Matrix m n ℝ) (b y : m → ℝ) (c x : n → ℝ)
    (hp : ∀ i, y i * ((A *ᵥ x) i - b i) = 0)
    (hd : ∀ j, (c j - (y ᵥ* A) j) * x j = 0) :
    c ⬝ᵥ x = y ⬝ᵥ b := by
  apply sub_eq_zero.mp
  rw [duality_gap A b y c x]
  simp [dotProduct, Pi.sub_apply, hp, hd]

/-- Exercise 1. Primal variables (2,3) and dual variables (1/3,1/3)
reach the same value 5. The scalar bounds hold on all feasible points. -/
theorem exercise01 (x z u v : ℝ)
    (hx : 4 ≤ 2*x) (hz : 11 ≤ x+3*z)
    (hu : 2*u+v ≤ 1) (hv : 3*v ≤ 1) :
    5 ≤ x+z ∧ 4*u+11*v ≤ 5 := by
  exact ⟨by linarith,by linarith⟩

theorem exercise01_attainment :
    (4 ≤ (2:ℝ)*2 ∧ 11 ≤ (2:ℝ)+3*3 ∧ (2:ℝ)+3 = 5) ∧
    ((2:ℝ)*(1/3)+1/3 ≤ 1 ∧ (3:ℝ)*(1/3) ≤ 1 ∧ 4*(1/3:ℝ)+11*(1/3) = 5) := by
  norm_num

/-- Exercises 7–8. Record both slacks and equal objectives exactly. -/
theorem exercises07_08 :
    let A : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,1,0;0,1,0,0;1,1,1,1;1,0,0,1]
    let b : Fin 4 → ℚ := ![1,1,1,1]
    let c : Fin 4 → ℚ := ![1,1,1,3]
    let x : Fin 4 → ℚ := ![1,1,1,0]
    let y : Fin 4 → ℚ := ![1,1,0,1]
    A *ᵥ x-b = ![0,0,2,0] ∧ c-y ᵥ* A = ![0,0,0,2] ∧
    c ⬝ᵥ x = 3 ∧ y ⬝ᵥ b = 3 := by
  decide +kernel

end Strang.Section08_03
