import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Axler §3E — Products and quotients of vector spaces -/

namespace Axler.Section3E

open Module
variable {F V W : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem dimension_of_product [FiniteDimensional F V] [FiniteDimensional F W] :
    finrank F (V × W) = finrank F V + finrank F W := Module.finrank_prod

theorem direct_sum_iff_dimensions_add [FiniteDimensional F V] (U W : Submodule F V) :
    Disjoint U W ↔ finrank F ↑(U ⊔ W) = finrank F U + finrank F W := by
  have h := U.finrank_sup_add_finrank_inf_eq W
  constructor
  · intro hd
    rw [hd.eq_bot, finrank_bot, add_zero] at h
    exact h
  · intro hd
    rw [hd, Nat.add_eq_left] at h
    exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h)

open scoped Quotient

theorem same_coset_iff_difference (U : Submodule F V) (x y : V) :
    (Submodule.Quotient.mk x : V ⧸ U) = Submodule.Quotient.mk y ↔ x - y ∈ U :=
  Submodule.Quotient.eq U

theorem dimension_of_quotient [FiniteDimensional F V] (U : Submodule F V) :
    finrank F (V ⧸ U) + finrank F U = finrank F V := U.finrank_quotient_add_finrank

noncomputable def quotientKernelEquivRange (T : V →ₗ[F] W) :
    (V ⧸ LinearMap.ker T) ≃ₗ[F] LinearMap.range T := T.quotKerEquivRange

theorem quotient_by_kernel (T : V →ₗ[F] W) :
    finrank F (V ⧸ LinearMap.ker T) = finrank F (LinearMap.range T) :=
  (quotientKernelEquivRange T).finrank_eq

theorem fiber_is_translate_of_kernel (T : V →ₗ[F] W) (x₀ x : V) :
    T x = T x₀ ↔ x - x₀ ∈ LinearMap.ker T := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

end Axler.Section3E
