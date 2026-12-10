import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Matrix

namespace BurdenFaires.Chapter10

/-- The fixed-point map in Exercise 10.1.5. -/
noncomputable def exerciseMap (x y : ℝ) : ℝ × ℝ :=
  ((x ^ 2 + y ^ 2 + 8) / 10, (x * y ^ 2 + x + 8) / 10)

theorem exercise_fixed_point : exerciseMap 1 1 = (1, 1) := by
  norm_num [exerciseMap]

theorem exercise_box_invariant {x y : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 3 / 2) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 3 / 2) :
    let p := exerciseMap x y
    4 / 5 ≤ p.1 ∧ p.1 ≤ 5 / 4 ∧ 4 / 5 ≤ p.2 ∧ p.2 ≤ 103 / 80 := by
  have hxs : x ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hx₀ hx₁ _
  have hys : y ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hy₀ hy₁ _
  have hprod : x * y ^ 2 ≤ (3 / 2 : ℝ) * (3 / 2) ^ 2 :=
    (mul_le_mul_of_nonneg_right hx₁ (sq_nonneg y)).trans
      (mul_le_mul_of_nonneg_left hys (by norm_num))
  dsimp [exerciseMap]
  exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by linarith,
    by nlinarith [mul_nonneg hx₀ (sq_nonneg y)], by linarith⟩

/-- A linear system is solved in one Newton step with an exact inverse Jacobian. -/
theorem newton_affine_one_step {I K : Type*} [Fintype I] [DecidableEq I] [Ring K]
    (A B : Matrix I I K) (b x : I → K) (hBA : B * A = 1) :
    x - B *ᵥ (A *ᵥ x - b) = B *ᵥ b := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, sub_sub_cancel]

/-- Left multiplication by a rank-one update, written as an action on vectors. -/
def rankOneAction {I K : Type*} [Fintype I] [Field K] (u v x : I → K) : I → K :=
  x + dotProduct v x • u

theorem rank_one_fixes_orthogonal {I K : Type*} [Fintype I] [Field K]
    (u v x : I → K) (h : dotProduct v x = 0) : rankOneAction u v x = x := by
  simp [rankOneAction, h]

theorem rank_one_on_update_direction {I K : Type*} [Fintype I] [Field K]
    (u v : I → K) : rankOneAction u v u = (1 + dotProduct v u) • u := by
  rw [rankOneAction, add_smul, one_smul]

/-- Sherman–Morrison's inverse action for an identity plus rank-one update. -/
theorem rank_one_inverse_action {I K : Type*} [Fintype I] [Field K]
    (u v x : I → K) (h : 1 + dotProduct v u ≠ 0) :
    rankOneAction u v (x - (dotProduct v x / (1 + dotProduct v u)) • u) = x := by
  unfold rankOneAction
  rw [dotProduct_sub, dotProduct_smul]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Broyden's Jacobian update applied to a vector. -/
def broydenAction {I K : Type*} [Fintype I] [Field K]
    (B : Matrix I I K) (s y x : I → K) : I → K :=
  B *ᵥ x + (dotProduct s x / dotProduct s s) • (y - B *ᵥ s)

theorem broyden_secant {I K : Type*} [Fintype I] [Field K]
    (B : Matrix I I K) (s y : I → K) (h : dotProduct s s ≠ 0) :
    broydenAction B s y s = y := by
  rw [broydenAction, div_self h, one_smul, add_sub_cancel]

def lineQuadratic (g₁ h₁ h₃ a₂ a : ℝ) : ℝ := g₁ + h₁ * a + h₃ * a * (a - a₂)

/-- Exercise 10.4.6, the quadratic line-search minimizer. -/
theorem line_search_minimizer (g₁ h₁ h₃ a₂ a : ℝ) (h : 0 < h₃) :
    lineQuadratic g₁ h₁ h₃ a₂ ((a₂ - h₁ / h₃) / 2) ≤ lineQuadratic g₁ h₁ h₃ a₂ a := by
  let m := (a₂ - h₁ / h₃) / 2
  have he : lineQuadratic g₁ h₁ h₃ a₂ a - lineQuadratic g₁ h₁ h₃ a₂ m =
      h₃ * (a - m) ^ 2 := by
    unfold lineQuadratic
    dsimp [m]
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg h.le (sq_nonneg (a - m)))

/-- The homotopy endpoint at parameter one is a zero of the original system. -/
theorem continuation_endpoint {I K : Type*} [Field K] (F : (I → K) → (I → K))
    (initial endpoint : I → K) (h : F endpoint - (1 - (1 : K)) • F initial = 0) :
    F endpoint = 0 := by simpa using h

/-- Exercise 10.5.10, a unit Euler continuation step is a Newton step. -/
theorem continuation_euler_eq_newton {I K : Type*} [Fintype I] [Ring K]
    (B : Matrix I I K) (x Fx : I → K) :
    x + (1 : K) • (B *ᵥ (-Fx)) = x - B *ᵥ Fx := by
  rw [one_smul, Matrix.mulVec_neg, sub_eq_add_neg]

/-- The negative intersection in Exercise 10.1.4 is exactly (-2,10). -/
theorem exact_negative_intersection :
    (-2 : ℚ) ^ 2 + (-2) + 18 = 2 * 10 ∧
      ((-2 : ℚ) - 1) ^ 2 + (10 - 6) ^ 2 = 25 := by
  norm_num

/-- With a two-sided inverse Jacobian, the affine Newton step satisfies the system. -/
theorem newton_affine_solves {I K : Type*} [Fintype I] [DecidableEq I] [Ring K]
    (A B : Matrix I I K) (b x : I → K) (hBA : B * A = 1) (hAB : A * B = 1) :
    A *ᵥ (x - B *ᵥ (A *ᵥ x - b)) = b := by
  rw [newton_affine_one_step A B b x hBA, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]

end BurdenFaires.Chapter10
