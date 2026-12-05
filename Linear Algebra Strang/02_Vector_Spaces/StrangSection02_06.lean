import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §2.6 — Linear Transformations
Fourth edition. Matrix composition, projections, stretching, and midpoint preservation.
-/
namespace Strang.Section02_06
open Matrix
open scoped Matrix

theorem composition_matrix {R l m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix l m R) (B : Matrix m n R) :
    (A * B).mulVecLin = A.mulVecLin.comp B.mulVecLin :=
  Matrix.mulVecLin_mul A B

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ

/-- Exercise 1. A counterclockwise quarter-turn precedes projection onto the x-axis. -/
theorem exercise01 :
    let P : Mat2 := !![1, 0; 0, 0]
    let Q : Mat2 := !![0, 0; 0, 1]
    let R : Mat2 := !![0, -1; 1, 0]
    P * R = !![0, -1; 0, 0] ∧ Q * P = 0 := by
  decide +kernel

/-- Exercise 3. Stretching the unit circle gives the indicated ellipse. -/
theorem exercise03 (x y : ℝ) :
    (∃ u v : ℝ, u^2+v^2 = 1 ∧ x = 2*u ∧ y = v) ↔ (x/2)^2+y^2 = 1 := by
  constructor
  · rintro ⟨u,v,h,rfl,rfl⟩
    simpa using h
  · intro h
    exact ⟨x/2,y,h,by linarith,rfl⟩

/-- Exercise 4 in its affine form, valid even when the endpoints coincide after mapping. -/
theorem exercise04_affine {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) (t : ℝ) (x y : V) :
    T ((1-t) • x + t • y) = (1-t) • T x + t • T y := by
  simp

theorem exercise04_midpoint {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) (x y : V) :
    T ((1/2 : ℝ) • (x+y)) = (1/2 : ℝ) • (T x+T y) := by
  simp

end Strang.Section02_06
