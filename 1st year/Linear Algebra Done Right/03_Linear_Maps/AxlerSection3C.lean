import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Axler §3C — Matrices of linear maps -/

namespace Axler.Section3C

open Matrix Module BigOperators
variable {F V W X : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
  {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
theorem matrix_entry (b : Basis ι F V) (c : Basis κ F W)
    (T : V →ₗ[F] W) (i : κ) (j : ι) :
    LinearMap.toMatrix b c T i j = c.repr (T (b j)) i := LinearMap.toMatrix_apply b c T i j

omit [DecidableEq κ] in
theorem matrix_of_sum (b : Basis ι F V) (c : Basis κ F W) (S T : V →ₗ[F] W) :
    LinearMap.toMatrix b c (S + T) = LinearMap.toMatrix b c S + LinearMap.toMatrix b c T :=
  (LinearMap.toMatrix b c).map_add S T

omit [DecidableEq κ] in
theorem matrix_of_scalar_multiple (b : Basis ι F V) (c : Basis κ F W) (a : F) (T : V →ₗ[F] W) :
    LinearMap.toMatrix b c (a • T) = a • LinearMap.toMatrix b c T :=
  (LinearMap.toMatrix b c).map_smul a T

theorem matrix_of_composition (b : Basis ι F V) (c : Basis κ F W) (d : Basis μ F X)
    (S : W →ₗ[F] X) (T : V →ₗ[F] W) :
    LinearMap.toMatrix b d (S.comp T) = LinearMap.toMatrix c d S * LinearMap.toMatrix b c T :=
  LinearMap.toMatrix_comp b c d S T

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem product_entry {ν : Type*} (A : Matrix ι κ F) (B : Matrix κ ν F) (i : ι) (j : ν) :
    (A * B) i j = ∑ k, A i k * B k j := Matrix.mul_apply

end Axler.Section3C
