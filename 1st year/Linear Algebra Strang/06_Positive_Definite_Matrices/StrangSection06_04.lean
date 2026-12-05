import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith

/-! # Strang §6.4 — Minimum Principles
Fourth edition. Energy minimization, the Rayleigh quotient, and selected problems.
-/
namespace Strang.Section06_04
open Matrix
open scoped Matrix

variable {n : Type*} [Fintype n]

noncomputable def energy (A : Matrix n n ℝ) (b x : n → ℝ) : ℝ :=
  (x ⬝ᵥ (A *ᵥ x))/2 - x ⬝ᵥ b

/-- Exercise 2. Completing the square about a solution of Ax=b. -/
theorem energy_difference (A : Matrix n n ℝ) (b x d : n → ℝ)
    (hs : Aᵀ = A) (hx : A *ᵥ x = b) :
    energy A b (x+d) = energy A b x + (d ⬝ᵥ (A *ᵥ d))/2 := by
  have hc : x ⬝ᵥ (A *ᵥ d) = d ⬝ᵥ b := by
    rw [Matrix.dotProduct_mulVec, ← hs, Matrix.vecMul_transpose,
      hx, dotProduct_comm]
  unfold energy
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct, hx, hc]
  ring

/-- Positive definiteness makes the critical point a strict global minimizer. -/
theorem strict_energy_minimum (A : Matrix n n ℝ) (b x y : n → ℝ)
    (h : A.PosDef) (hx : A *ᵥ x = b) (hy : y ≠ x) :
    energy A b x < energy A b y := by
  have hs : Aᵀ = A := by simpa using h.isHermitian
  have hd : y-x ≠ 0 := sub_ne_zero.mpr hy
  have hp := h.dotProduct_mulVec_pos hd
  change 0 < (y-x) ⬝ᵥ (A *ᵥ (y-x)) at hp
  have he := energy_difference A b x (y-x) hs hx
  rw [add_comm x, sub_add_cancel] at he
  linarith

/-- A diagonal Rayleigh quotient is bounded by any common lower bound of its diagonal. -/
theorem diagonal_rayleigh_lower_bound (d x : n → ℝ) (l : ℝ)
    (h : ∀ i, l ≤ d i) (hx : 0 < ∑ i, (x i)^2) :
    l ≤ (∑ i, d i*(x i)^2)/(∑ i, (x i)^2) := by
  apply (le_div_iff₀ hx).2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _))

/-- Exercise 1. The three stationarity equations have the solution (4,4,4). -/
theorem exercise01 (x y z : ℝ) :
    (2*x-y = 4 ∧ -x+2*y-z = 0 ∧ -y+2*z = 4) ↔ x = 4 ∧ y = 4 ∧ z = 4 := by
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

/-- Exercise 3. The first minimum is -9/2 at (-3,3); the second falls along x=0. -/
theorem exercise03 (x y : ℝ) :
    x^2/2+x*y+y^2-3*y = -9/2 + (x+y)^2/2 + (y-3)^2/2 ∧
    (0 : ℝ)^2/2-3*y = -3*y := by
  constructor <;> ring

end Strang.Section06_04
