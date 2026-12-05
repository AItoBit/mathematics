import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Axler §1A — Real and complex coordinate spaces
Selected results and exercises from *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section1A

abbrev Coordinates (F : Type*) (n : ℕ) := Fin n → F

theorem complex_multiplication_coordinates (a b c d : ℝ) :
    (⟨a, b⟩ : ℂ) * ⟨c, d⟩ = ⟨a * c - b * d, a * d + b * c⟩ := rfl

theorem complex_additive_inverse_unique (z : ℂ) : ∃! w, z + w = 0 := by
  refine ⟨-z, add_neg_cancel z, fun w hw => ?_⟩
  calc
    w = -z + (z + w) := by simp
    _ = -z := by rw [hw, add_zero]

theorem complex_multiplicative_inverse_unique (z : ℂ) (hz : z ≠ 0) :
    ∃! w, z * w = 1 := by
  refine ⟨z⁻¹, mul_inv_cancel₀ hz, fun w hw => ?_⟩
  calc
    w = z⁻¹ * (z * w) := by rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    _ = z⁻¹ := by rw [hw, mul_one]

theorem exercise7_cube_root :
    (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 3 = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;>
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]
  · nlinarith only [hs]
  · linear_combination -(Real.sqrt 3 / 8) * hs

theorem exercise8_square_roots :
    ∃ z w : ℂ, z ≠ w ∧ z ^ 2 = Complex.I ∧ w ^ 2 = Complex.I := by
  let z : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩
  have h : z ^ 2 = Complex.I := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · simp only [z, pow_two, Complex.mul_re, Complex.I_re]
      nlinarith only [hs]
    · simp only [z, pow_two, Complex.mul_im, Complex.I_im]
      nlinarith only [hs]
  refine ⟨z, -z, ?_, h, by simpa only [neg_sq] using h⟩
  intro hz
  have hr := congrArg Complex.re hz
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  change Real.sqrt 2 / 2 = -(Real.sqrt 2 / 2) at hr
  linarith

theorem coordinate_add_assoc {F : Type*} [Field F] {n : ℕ}
    (x y z : Coordinates F n) : (x + y) + z = x + (y + z) := by
  funext i
  exact add_assoc (x i) (y i) (z i)

theorem coordinate_smul_distrib {F : Type*} [Field F] {n : ℕ}
    (a b : F) (x : Coordinates F n) : (a + b) • x = a • x + b • x := by
  funext i
  exact add_mul a b (x i)

end Axler.Section1A
