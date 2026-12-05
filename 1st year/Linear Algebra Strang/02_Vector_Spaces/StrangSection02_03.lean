import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §2.3 — Linear Independence, Basis and Dimension
Fourth edition. Independent columns are exactly those giving unique coefficients.
-/
namespace Strang.Section02_03
open Matrix
open scoped Matrix

variable {K m n : Type*} [Field K] [Fintype n]

theorem independent_columns_iff_unique_coefficients (A : Matrix m n K) :
    LinearIndependent K A.col ↔ ∀ x y : n → K, A *ᵥ x = A *ᵥ y → x = y :=
  (Matrix.mulVec_injective_iff (M := A)).symm

/-- Independent columns give unique coordinates for each vector in their span. -/
theorem column_span_coordinates (A : Matrix m n K)
    (hA : LinearIndependent K A.col) (b : m → K)
    (hb : b ∈ Submodule.span K (Set.range A.col)) :
    ∃! x : n → K, A *ᵥ x = b := by
  rw [← A.range_mulVecLin] at hb
  rcases hb with ⟨x, hx⟩
  exact ⟨x, hx, fun y hy => Matrix.mulVec_injective_iff.mpr hA (hy.trans hx.symm)⟩

/-- The dimension of the column space is the number of independent generators. -/
theorem independent_column_dimension (A : Matrix m n K)
    (hA : LinearIndependent K A.col) :
    Module.finrank K (LinearMap.range A.mulVecLin) = Fintype.card n := by
  rw [A.range_mulVecLin]
  exact finrank_span_eq_card hA

/-- Exercise 1, first three columns: each right-hand side has unique coordinates. -/
theorem exercise01_three (x y z p q r : ℝ) :
    (x+y+z = p ∧ y+z = q ∧ z = r) ↔ x = p-q ∧ y = q-r ∧ z = r := by
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,h₃⟩

/-- Exercise 1, all four columns: the entire set of dependence coefficients. -/
theorem exercise01_four (x y z t : ℝ) :
    (x+y+z+2*t = 0 ∧ y+z+3*t = 0 ∧ z+4*t = 0) ↔
      x = t ∧ y = t ∧ z = -4*t := by
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem exercise01_dependence_certificate :
    (!![1, 1, 1, 2; 0, 1, 1, 3; 0, 0, 1, 4] : Matrix (Fin 3) (Fin 4) ℚ) *ᵥ
      ![1, 1, -4, 1] = 0 ∧ (![1, 1, -4, 1] : Fin 4 → ℚ) ≠ 0 := by
  decide +kernel

/-- Exercise 4. Back substitution in a homogeneous triangular system. -/
theorem exercise04 {F : Type*} [Field F] (a b c d e f x y z : F)
    (ha : a ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (h₁ : a*x + b*y + c*z = 0) (h₂ : d*y + e*z = 0) (h₃ : f*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hz := (mul_eq_zero.mp h₃).resolve_left hf
  have hy : y = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hd
    simpa [hz] using h₂
  have hx : x = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left ha
    simpa [hy, hz] using h₁
  exact ⟨hx,hy,hz⟩

end Strang.Section02_03
