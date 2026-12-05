import Mathlib.LinearAlgebra.Basis.Defs

/-! # Axler §3A — The vector space of linear maps -/

namespace Axler.Section3A

open BigOperators
variable {F V W X Y : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

theorem linear_map_lemma {ι : Type*} (b : Module.Basis ι F V) (w : ι → W) :
    ∃! T : V →ₗ[F] W, ∀ i, T (b i) = w i := by
  refine ⟨b.constr F w, fun i => b.constr_basis F w i, fun T h => ?_⟩
  apply b.ext
  intro i
  rw [h, b.constr_basis]

theorem addition_pointwise (S T : V →ₗ[F] W) (x : V) : (S + T) x = S x + T x := rfl

theorem scalar_pointwise (a : F) (T : V →ₗ[F] W) (x : V) : (a • T) x = a • T x := rfl

theorem composition_associative (R : X →ₗ[F] Y) (S : W →ₗ[F] X) (T : V →ₗ[F] W) :
    (R.comp S).comp T = R.comp (S.comp T) := rfl

theorem composition_distributes (R : W →ₗ[F] X) (S T : V →ₗ[F] W) :
    R.comp (S + T) = R.comp S + R.comp T := by
  ext x
  exact R.map_add (S x) (T x)

theorem maps_zero (T : V →ₗ[F] W) : T 0 = 0 := T.map_zero

end Axler.Section3A
