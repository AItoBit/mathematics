import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Ring

/-! # Axler §9A — Bilinear and quadratic forms

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section9A

open Module
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem quadratic_form_of_bilinear_form (B : LinearMap.BilinMap F V F) (x : V) :
    B.toQuadraticMap x = B x x := rfl

theorem quadratic_homogeneity (B : LinearMap.BilinMap F V F) (a : F) (x : V) :
    B.toQuadraticMap (a • x) = a ^ 2 * B.toQuadraticMap x := by
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [pow_two, mul_assoc]

theorem recover_symmetric_bilinear [CharZero F]
    (B : LinearMap.BilinMap F V F) (h : ∀ x y, B x y = B y x) (x y : V) :
    B x y = (B.toQuadraticMap (x + y) - B.toQuadraticMap x - B.toQuadraticMap y) / 2 := by
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply]
  rw [h y x]
  apply (eq_div_iff (by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide))).2
  ring

theorem alternating_implies_skew (B : LinearMap.BilinMap F V F)
    (h : ∀ x, B x x = 0) (x y : V) : B x y = - B y x := by
  have he := h (x + y)
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at he
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using he)

end Axler.Section9A
