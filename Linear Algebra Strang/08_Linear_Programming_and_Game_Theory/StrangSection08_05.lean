import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §8.5 — Game Theory
Fourth edition. The column player maximizes the payoff and the row player minimizes it.
-/
namespace Strang.Section08_05
open Matrix
open scoped Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

def probability {i : Type*} [Fintype i] (p : i → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1

/-- A payoff lower bound valid against every pure row and an upper bound
valid against every pure column give a saddle at their shared value. -/
theorem saddle_certificate (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) (v : ℝ)
    (hx : probability x) (hy : probability y)
    (hlo : ∀ i, v ≤ (A *ᵥ x) i) (hhi : ∀ j, (y ᵥ* A) j ≤ v) :
    (∀ q : m → ℝ, probability q → v ≤ q ⬝ᵥ (A *ᵥ x)) ∧
    (∀ p : n → ℝ, probability p → y ⬝ᵥ (A *ᵥ p) ≤ v) ∧
    y ⬝ᵥ (A *ᵥ x) = v := by
  have lo (q : m → ℝ) (hq : probability q) : v ≤ q ⬝ᵥ (A *ᵥ x) := by
    calc
      v = (∑ i, q i)*v := by rw [hq.2, one_mul]
      _ = ∑ i, q i*v := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hlo i) (hq.1 i))
  have hi (p : n → ℝ) (hp : probability p) : y ⬝ᵥ (A *ᵥ p) ≤ v := by
    rw [Matrix.dotProduct_mulVec]
    calc
      _ ≤ ∑ j, v*p j := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hhi j) (hp.1 j))
      _ = v*(∑ j, p j) := (Finset.mul_sum ..).symm
      _ = v := by rw [hp.2, mul_one]
  exact ⟨lo,hi,le_antisymm (hi x hx) (lo y hy)⟩


/-- Exercise 2, both pure-strategy optimality bounds for arbitrary mixtures. -/
theorem exercise02_saddle (p q : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1) :
    p+2*(1-p) ≤ 2 ∧ 2*q+4*(1-q) ≥ 2 := by
  exact ⟨by linarith,by linarith⟩

/-- Exercise 4. The first and third column payoffs alone bound the worst
payoff below by 7/3, with equality attainable at y=1/3. -/
theorem exercise04_minimax (y : ℝ) :
    7/3 ≤ max (3*y+2*(1-y)) (max (4*y) (y+3*(1-y))) := by
  have h₁ := le_max_left (3*y+2*(1-y)) (max (4*y) (y+3*(1-y)))
  have h₃ := (le_max_right (4*y) (y+3*(1-y))).trans
    (le_max_right (3*y+2*(1-y)) (max (4*y) (y+3*(1-y))))
  linarith

/-- Exercises 4–5. Row weights (1/3,2/3) and column weights (2/3,0,1/3). -/
theorem exercise04_05_strategies :
    let A : Matrix (Fin 2) (Fin 3) ℚ := !![3,4,1;2,0,3]
    A *ᵥ ![2/3,0,1/3] = ![7/3,7/3] ∧
    ![1/3,2/3] ᵥ* A = ![7/3,4/3,7/3] := by
  decide +kernel

/-- Exercise 6. Optimal mixed strategies give a zero-value game. -/
theorem exercise06 :
    let A : Matrix (Fin 2) (Fin 3) ℚ := !![1,0,-1;-2,-1,2]
    A *ᵥ ![1/2,0,1/2] = ![0,0] ∧ ![2/3,1/3] ᵥ* A = ![0,-1/3,0] := by
  decide +kernel

/-- Exercise 8. Reciprocal diagonal weights give the value 6/11. -/
theorem exercise08 :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![1,0,0;0,2,0;0,0,3]
    let p : Fin 3 → ℚ := ![6/11,3/11,2/11]
    (∑ i, p i) = 1 ∧ A *ᵥ p = ![6/11,6/11,6/11] ∧ p ᵥ* A = ![6/11,6/11,6/11] := by
  decide +kernel

end Strang.Section08_05
