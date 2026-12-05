import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Axler §3B — Null spaces and ranges -/

namespace Axler.Section3B

open Module
variable {F V W : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem injective_iff_null_space_zero (T : V →ₗ[F] W) :
    Function.Injective T ↔ LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.symm

theorem surjective_iff_range_full (T : V →ₗ[F] W) :
    Function.Surjective T ↔ LinearMap.range T = ⊤ := LinearMap.range_eq_top.symm

theorem rank_nullity [FiniteDimensional F V] (T : V →ₗ[F] W) :
    finrank F V = finrank F (LinearMap.ker T) + finrank F (LinearMap.range T) := by
  rw [Nat.add_comm]
  exact T.finrank_range_add_finrank_ker.symm

theorem not_injective_of_lower_target_dimension [FiniteDimensional F V] [FiniteDimensional F W]
    (T : V →ₗ[F] W) (h : finrank F W < finrank F V) : ¬ Function.Injective T := by
  intro hT
  exact (not_le_of_gt h) (LinearMap.finrank_le_finrank_of_injective hT)

theorem not_surjective_of_higher_target_dimension [FiniteDimensional F V] [FiniteDimensional F W]
    (T : V →ₗ[F] W) (h : finrank F V < finrank F W) : ¬ Function.Surjective T := by
  intro hT
  have he := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hT, finrank_top] at he
  omega

end Axler.Section3B
