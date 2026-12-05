import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Apostol, Calculus II, Chapter 4 — Characteristic polynomials, trace and similarity
Selected results from §§4.5, 4.7 and 4.9.
-/

namespace Apostol.Chapter04.Matrices

open Polynomial Module Matrix
variable {F ι κ V : Type*} [Field F] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module F V]

theorem characteristic_monic_degree (A : Matrix ι ι F) :
    A.charpoly.Monic ∧ A.charpoly.natDegree = Fintype.card ι :=
  ⟨A.charpoly_monic, A.charpoly_natDegree_eq_dim⟩

theorem characteristic_constant_term (A : Matrix ι ι F) :
    A.charpoly.coeff 0 = (-1) ^ Fintype.card ι * A.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
  simp [Matrix.det_neg]

theorem trace_is_negative_next_coefficient (A : Matrix ι ι F) :
    A.trace = -A.charpoly.nextCoeff := A.trace_eq_neg_charpoly_nextCoeff

omit [DecidableEq ι] in
theorem trace_is_cyclic (A B : Matrix ι ι F) : (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

theorem characteristic_polynomial_independent_of_basis
    (T : End F V) (b : Basis ι F V) (c : Basis κ F V) :
    (LinearMap.toMatrix b b T).charpoly = (LinearMap.toMatrix c c T).charpoly := by
  letI : FiniteDimensional F V := b.finiteDimensional_of_finite
  rw [T.charpoly_toMatrix b, T.charpoly_toMatrix c]

theorem change_of_basis (T : End F V) (b : Basis ι F V) (c : Basis κ F V) :
    LinearMap.toMatrix c c T =
      LinearMap.toMatrix b c LinearMap.id * LinearMap.toMatrix b b T *
        LinearMap.toMatrix c b LinearMap.id := by
  have h₁ : LinearMap.toMatrix b c T =
      LinearMap.toMatrix b c LinearMap.id * LinearMap.toMatrix b b T := by
    simpa only [LinearMap.id_comp] using LinearMap.toMatrix_comp b b c LinearMap.id T
  have h₂ : LinearMap.toMatrix c c T =
      LinearMap.toMatrix b c T * LinearMap.toMatrix c b LinearMap.id := by
    simpa only [LinearMap.comp_id] using LinearMap.toMatrix_comp c b c T LinearMap.id
  rw [h₂, h₁]

end Apostol.Chapter04.Matrices
