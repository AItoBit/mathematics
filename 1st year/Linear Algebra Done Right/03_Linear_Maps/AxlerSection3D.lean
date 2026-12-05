import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Axler §3D — Invertibility and isomorphisms -/

namespace Axler.Section3D

open Module Matrix
variable {F V W : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem inverse_unique (T : V →ₗ[F] W) (S U : W →ₗ[F] V)
    (hS : Function.LeftInverse S T) (hU : Function.RightInverse U T) : S = U := by
  ext x
  calc
    S x = S (T (U x)) := by rw [hU x]
    _ = U x := hS (U x)

theorem invertible_iff_bijective (T : V →ₗ[F] W) :
    (∃ e : V ≃ₗ[F] W, (e : V →ₗ[F] W) = T) ↔ Function.Bijective T := by
  constructor
  · rintro ⟨e, rfl⟩
    exact e.bijective
  · intro h
    exact ⟨LinearEquiv.ofBijective T h, rfl⟩

theorem injective_iff_surjective_of_equal_dimension [FiniteDimensional F V]
    [FiniteDimensional F W] (T : V →ₗ[F] W) (h : finrank F V = finrank F W) :
    Function.Injective T ↔ Function.Surjective T :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank h

theorem dimension_of_linear_maps [FiniteDimensional F V] [FiniteDimensional F W] :
    finrank F (V →ₗ[F] W) = finrank F V * finrank F W :=
  Module.finrank_linearMap F F V W

theorem coordinates_of_image {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (b : Basis ι F V) (c : Basis κ F W) (T : V →ₗ[F] W) (v : V) :
    LinearMap.toMatrix b c T *ᵥ b.repr v = c.repr (T v) :=
  LinearMap.toMatrix_mulVec_repr b c T v

/-- Matrices of identity maps convert coordinates between the two bases. -/
theorem change_of_basis {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι F V) (c : Basis κ F V) (T : V →ₗ[F] V) :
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

end Axler.Section3D
