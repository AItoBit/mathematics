import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Strang §6.2 — Tests for Positive Definiteness
Fourth edition. The two-by-two leading-minor test and selected problems.
-/
namespace Strang.Section06_02
open Matrix
open scoped Matrix

theorem quadratic_two (a b c : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ ((!![a,b; b,c] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
      a*(v 0)^2+2*b*(v 0)*(v 1)+c*(v 1)^2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The two leading minors are positive exactly when the symmetric matrix is positive definite. -/
theorem sylvester_two (a b c : ℝ) :
    ( !![a,b; b,c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ↔ 0 < a ∧ 0 < a*c-b^2 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, h⟩
    have hv : (![1,0] : Fin 2 → ℝ) ≠ 0 := by
      intro hz
      exact one_ne_zero (congrFun hz 0)
    have ha := h hv
    change 0 < (![1,0] : Fin 2 → ℝ) ⬝ᵥ (!![a,b; b,c] *ᵥ ![1,0]) at ha
    rw [quadratic_two] at ha
    norm_num at ha
    have hw : (![-b,a] : Fin 2 → ℝ) ≠ 0 := by
      intro hz
      exact ha.ne' (congrFun hz 1)
    have hd := h hw
    change 0 < (![-b,a] : Fin 2 → ℝ) ⬝ᵥ (!![a,b; b,c] *ᵥ ![-b,a]) at hd
    rw [quadratic_two] at hd
    have hp : 0 < a*(a*c-b^2) := by
      norm_num at hd
      nlinarith only [hd]
    exact ⟨ha, pos_of_mul_pos_right hp ha.le⟩
  · rintro ⟨ha, hd⟩
    constructor
    · unfold Matrix.IsHermitian
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro v hv
      change 0 < v ⬝ᵥ (!![a,b; b,c] *ᵥ v)
      rw [quadratic_two]
      have he : a*(a*(v 0)^2+2*b*(v 0)*(v 1)+c*(v 1)^2) =
          (a*v 0+b*v 1)^2+(a*c-b^2)*(v 1)^2 := by ring
      have hp : 0 < a*(a*(v 0)^2+2*b*(v 0)*(v 1)+c*(v 1)^2) := by
        rw [he]
        by_cases hy : v 1 = 0
        · have hx : v 0 ≠ 0 := by
            intro hx
            apply hv
            funext i
            fin_cases i
            · exact hx
            · exact hy
          simpa [hy] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
      exact pos_of_mul_pos_right hp ha.le

/-- Exercise 1(b). On the fixed vector (-4,0,1) the form is negative for every b. -/
theorem exercise01b (b : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1,2,4; 2,b,8; 4,8,7]
    (![(-4 : ℝ),0,1] ⬝ᵥ (A *ᵥ ![-4,0,1])) = -9 := by
  dsimp only
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Exercise 4. The inverse preserves positive definiteness. -/
theorem exercise04_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.PosDef) : A⁻¹.PosDef := h.inv

/-- Exercise 4. A real positive definite matrix has a positive definite square. -/
theorem exercise04_square {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.PosDef) : (A*A).PosDef := by
  have hp := (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit h.isUnit)
  have hs : Aᴴ = A := h.isHermitian
  simpa only [hs, Matrix.mul_one] using hp

end Strang.Section06_02
