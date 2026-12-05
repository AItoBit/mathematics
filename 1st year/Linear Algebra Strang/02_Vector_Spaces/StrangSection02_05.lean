import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §2.5 — Graphs and Networks
Fourth edition. Incidence matrices are edge-by-node.
-/
namespace Strang.Section02_05
open Matrix
open scoped Matrix

/-- The triangle from exercises 1–4, orienting edges 1→2, 2→3, 1→3. -/
def triangle : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1, 1, 0; 0, -1, 1; -1, 0, 1]

/-- Exercise 1. The only zero potential differences are constant potentials. -/
theorem exercise01_potentials (x y z : ℝ) :
    (y-x = 0 ∧ z-y = 0 ∧ z-x = 0) ↔ x = y ∧ y = z := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith,by linarith⟩

/-- Exercise 1. The left nullspace consists of multiples of the cycle (1,1,-1). -/
theorem exercise01_currents (u v w : ℝ) :
    (-u-w = 0 ∧ u-v = 0 ∧ v+w = 0) ↔ v = u ∧ w = -u := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith,by linarith⟩

/-- Exercise 2. Potential differences are realizable exactly when the loop sum is zero. -/
theorem exercise02_loop (p q r : ℝ) :
    (∃ x y z : ℝ, y-x = p ∧ z-y = q ∧ z-x = r) ↔ p+q = r := by
  constructor
  · rintro ⟨x,y,z,h₁,h₂,h₃⟩
    linarith
  · intro h
    exact ⟨0,p,p+q,by linarith,by linarith,by linarith⟩

/-- Exercise 3. Incidence transpose produces exactly the balanced node currents. -/
theorem exercise03_balance (p q r : ℝ) :
    (∃ u v w : ℝ, -u-w = p ∧ u-v = q ∧ v+w = r) ↔ p+q+r = 0 := by
  constructor
  · rintro ⟨u,v,w,h₁,h₂,h₃⟩
    linarith
  · intro h
    exact ⟨-p,r,0,by linarith,by linarith,by linarith⟩

/-- Exercise 4. The triangle Laplacian is symmetric with a nonzero null vector. -/
theorem exercise04_Laplacian :
    let L := triangleᵀ * triangle
    L = !![2, -1, -1; -1, 2, -1; -1, -1, 2] ∧
    Lᵀ = L ∧ L *ᵥ ![1, 1, 1] = 0 ∧ (![1, 1, 1] : Fin 3 → ℚ) ≠ 0 := by
  decide +kernel

end Strang.Section02_05
