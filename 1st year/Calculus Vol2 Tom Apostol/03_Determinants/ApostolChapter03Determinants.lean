import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Apostol, Calculus II, Chapter 3 — Determinants
Selected results from the second edition, including determinant axioms,
row operations, cofactor expansion and Cramer's rule.
-/

namespace Apostol.Chapter03

open Matrix Module BigOperators
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

theorem normalized_alternating_form_unique {V : Type*} [AddCommGroup V] [Module F V]
    (b : Basis ι F V) (D : V [⋀^ι]→ₗ[F] F) (h : D b = 1) : D = b.det := by
  simpa only [h, one_smul] using D.eq_smul_basis_det b

theorem row_addition (A : Matrix ι ι F) (i : ι) (u v : ι → F) :
    (A.updateRow i (u + v)).det = (A.updateRow i u).det + (A.updateRow i v).det :=
  Matrix.det_updateRow_add A i u v

theorem row_scaling (A : Matrix ι ι F) (i : ι) (a : F) (u : ι → F) :
    (A.updateRow i (a • u)).det = a * (A.updateRow i u).det :=
  Matrix.det_updateRow_smul A i a u

theorem adding_multiple_of_other_row (A : Matrix ι ι F) {i j : ι} (h : i ≠ j) (a : F) :
    (A.updateRow i (A i + a • A j)).det = A.det :=
  Matrix.det_updateRow_add_smul_self A h a

theorem determinant_product (A B : Matrix ι ι F) :
    (A * B).det = A.det * B.det := Matrix.det_mul A B

theorem independent_rows_of_nonzero_det (A : Matrix ι ι F) (h : A.det ≠ 0) :
    LinearIndependent F (fun i => A i) := Matrix.linearIndependent_rows_of_det_ne_zero h

theorem block_diagonal_determinant {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι F) (B : Matrix κ κ F) :
    (Matrix.fromBlocks A 0 0 B).det = A.det * B.det :=
  Matrix.det_fromBlocks_zero₂₁ A 0 B

theorem determinant_transpose (A : Matrix ι ι F) :
    A.transpose.det = A.det := Matrix.det_transpose A

theorem cofactor_expansion {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (i : Fin (n + 1)) :
    A.det = ∑ j : Fin (n + 1), (-1) ^ ((i : ℕ) + (j : ℕ)) * A i j *
      (A.submatrix i.succAbove j.succAbove).det :=
  Matrix.det_succ_row A i

theorem adjugate_identity (A : Matrix ι ι F) :
    A * A.adjugate = A.det • (1 : Matrix ι ι F) ∧
      A.adjugate * A = A.det • (1 : Matrix ι ι F) :=
  ⟨Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩

theorem nonsingular_iff_det_nonzero (A : Matrix ι ι F) :
    IsUnit A ↔ A.det ≠ 0 := A.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero

theorem determinant_inverse (A : Matrix ι ι F) :
    A⁻¹.det = A.det⁻¹ := by
  simpa only [Ring.inverse_eq_inv] using Matrix.det_nonsing_inv A

theorem unique_solution_of_nonzero_det (A : Matrix ι ι F) (b : ι → F) (hA : A.det ≠ 0) :
    ∃! x : ι → F, A *ᵥ x = b := by
  have hu := (nonsingular_iff_det_nonzero A).mpr hA
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu b
  exact ⟨x, hx, fun y hy => Matrix.mulVec_injective_iff_isUnit.mpr hu (hy.trans hx.symm)⟩

theorem cramer_rule (A : Matrix ι ι F) (x b : ι → F)
    (hb : A *ᵥ x = b) (hA : A.det ≠ 0) (i : ι) :
    x i = (A.updateCol i b).det / A.det := by
  have h : A.cramer b = A.det • x := by
    rw [← hb, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hi := congrFun h i
  rw [cramer_apply] at hi
  change (A.updateCol i b).det = A.det * x i at hi
  exact (eq_div_iff hA).2 (by rw [hi, mul_comm])

end Apostol.Chapter03
