import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Axler §9D — Tensor products

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section9D

open scoped TensorProduct
open Module
variable {F V W X : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup X] [Module F X]

theorem tensor_dimension [FiniteDimensional F V] [FiniteDimensional F W] :
    finrank F (V ⊗[F] W) = finrank F V * finrank F W :=
  Module.finrank_tensorProduct

theorem tensor_basis {ι κ : Type*} (b : Basis ι F V) (c : Basis κ F W) :
    ∃ d : Basis (ι × κ) F (V ⊗[F] W), ∀ i j, d (i, j) = b i ⊗ₜ[F] c j :=
  ⟨b.tensorProduct c, b.tensorProduct_apply c⟩

theorem tensor_add_left (v₁ v₂ : V) (w : W) :
    (v₁ + v₂) ⊗ₜ[F] w = v₁ ⊗ₜ[F] w + v₂ ⊗ₜ[F] w :=
  TensorProduct.add_tmul v₁ v₂ w

theorem tensor_add_right (v : V) (w₁ w₂ : W) :
    v ⊗ₜ[F] (w₁ + w₂) = v ⊗ₜ[F] w₁ + v ⊗ₜ[F] w₂ :=
  TensorProduct.tmul_add v w₁ w₂

theorem tensor_scalar_left (a : F) (v : V) (w : W) :
    (a • v) ⊗ₜ[F] w = a • (v ⊗ₜ[F] w) := (TensorProduct.smul_tmul' a v w).symm

theorem tensor_scalar_right (a : F) (v : V) (w : W) :
    v ⊗ₜ[F] (a • w) = a • (v ⊗ₜ[F] w) := TensorProduct.tmul_smul a v w

theorem tensor_universal_property (B : V →ₗ[F] W →ₗ[F] X) :
    ∃! L : V ⊗[F] W →ₗ[F] X, ∀ v w, L (v ⊗ₜ[F] w) = B v w := by
  refine ⟨TensorProduct.lift B, TensorProduct.lift.tmul (f' := B), fun L h => ?_⟩
  exact TensorProduct.ext' fun v w => (h v w).trans (TensorProduct.lift.tmul (f' := B) v w).symm

end Axler.Section9D
