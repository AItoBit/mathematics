import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Apostol, Calculus II, Chapter 2 — Matrices
Selected results from §§2.10 and 2.13–2.19.
-/

namespace Apostol.Chapter02.Matrices

open Module Matrix
variable {F V W X : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

theorem representation_entry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (b : Basis ι F V) (c : Basis κ F W) (T : V →ₗ[F] W) (i : κ) (j : ι) :
    LinearMap.toMatrix b c T i j = c.repr (T (b j)) i :=
  LinearMap.toMatrix_apply b c T i j

theorem representation_acts_on_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (b : Basis ι F V) (c : Basis κ F W) (T : V →ₗ[F] W) (v : V) :
    LinearMap.toMatrix b c T *ᵥ b.repr v = c.repr (T v) :=
  LinearMap.toMatrix_mulVec_repr b c T v

theorem matrix_representation_bijective {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (b : Basis ι F V) (c : Basis κ F W) :
    Function.Bijective (LinearMap.toMatrix b c) := (LinearMap.toMatrix b c).bijective

theorem matrix_of_composition {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι F V) (c : Basis κ F W) (d : Basis μ F X)
    (S : W →ₗ[F] X) (T : V →ₗ[F] W) :
    LinearMap.toMatrix b d (S.comp T) =
      LinearMap.toMatrix c d S * LinearMap.toMatrix b c T :=
  LinearMap.toMatrix_comp b c d S T

theorem matrix_solution_translate {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι F) (b x : ι → F) :
    A *ᵥ x = A *ᵥ b ↔ A *ᵥ (x - b) = 0 := by
  rw [Matrix.mulVec_sub, sub_eq_zero]

theorem matrix_left_inverse_is_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι F) (h : B * A = 1) : A⁻¹ = B ∧ A * B = 1 :=
  ⟨Matrix.inv_eq_left_inv h, mul_eq_one_comm.mp h⟩

theorem nonsingular_iff_bijective_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι F) : IsUnit A ↔ Function.Bijective A.mulVec := by
  constructor
  · intro h
    exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr h, Matrix.mulVec_surjective_iff_isUnit.mpr h⟩
  · intro h
    exact Matrix.mulVec_surjective_iff_isUnit.mp h.surjective

end Apostol.Chapter02.Matrices
