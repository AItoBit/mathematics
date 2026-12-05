import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Strang Chapter 3 — Review Exercises
Fourth edition. Selected exact orthogonality and least-squares calculations.
-/
namespace Strang.Chapter03Review
open Matrix
open scoped Matrix

/-- Review 3.1, 3.3 and 3.4. Squared length 9 and a vanishing projection coefficient. -/
theorem review01_03_04 :
    let a : Fin 3 → ℚ := ![2, -2, 1]
    let b : Fin 3 → ℚ := ![1, 2, 2]
    a ⬝ᵥ a = 9 ∧ a ⬝ᵥ b = 0 ∧ ((a ⬝ᵥ b)/(a ⬝ᵥ a)) • a = 0 ∧
    a ⬝ᵥ ![1, 1, 0] = 0 ∧ a ⬝ᵥ ![0, 1, 2] = 0 := by
  decide +kernel

/-- Review 3.2. All common perpendiculars have the form (x,0,-x). -/
theorem review02 (x y z : ℝ) :
    (x+3*y+z = 0 ∧ 2*x+7*y+2*z = 0) ↔ y = 0 ∧ z = -x := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

/-- Review 3.5. Both vector lengths are 5. -/
theorem review05 :
    (![(3 : ℚ), 4] ⬝ᵥ ![4, 3]) / (5*5) = 24/25 := by
  decide +kernel

/-- Review 3.6. p=(1,1,0) lies in the plane, and its residual is perpendicular. -/
theorem review06 :
    let A : Matrix (Fin 3) (Fin 2) ℚ := !![1, 1; 0, 1; 0, 0]
    let b : Fin 3 → ℚ := ![1, 1, 1]
    A *ᵥ ![0, 1] = ![1, 1, 0] ∧ Aᵀ *ᵥ (b - A *ᵥ ![0, 1]) = 0 := by
  decide +kernel

/-- Review 3.8. Complete the square about the best intercept and slope. -/
theorem review08 (c d : ℝ) :
    c^2 + (c+d)^2 + (c+3*d-12)^2 =
      72/7 + 3*(c+12/7 + (4/3)*(d-30/7))^2 + (14/3)*(d-30/7)^2 := by
  ring

/-- Review 3.13. The subtraction coefficient is uniquely fixed by orthogonality. -/
theorem review13 (aa ab t : ℝ) (ha : aa ≠ 0) :
    ab - t*aa = 0 ↔ t = ab/aa := by
  rw [sub_eq_zero, eq_comm, eq_div_iff ha]

end Strang.Chapter03Review
