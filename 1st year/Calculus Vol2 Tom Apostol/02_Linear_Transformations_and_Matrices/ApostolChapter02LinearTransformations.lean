import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Apostol, Calculus II, Chapter 2 — Linear transformations
Selected results from §§2.1–2.11 and §2.17 of the second edition.
-/

namespace Apostol.Chapter02

open Module
variable {F V W X Y : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

theorem nullity_plus_rank [FiniteDimensional F V] (T : V →ₗ[F] W) :
    finrank F (LinearMap.ker T) + finrank F (LinearMap.range T) = finrank F V := by
  rw [Nat.add_comm]
  exact T.finrank_range_add_finrank_ker

theorem range_of_composition_le (S : W →ₗ[F] X) (T : V →ₗ[F] W) :
    LinearMap.range (S.comp T) ≤ LinearMap.range S := by
  rintro _ ⟨x, rfl⟩
  exact ⟨T x, rfl⟩

theorem composition_associative (R : X →ₗ[F] Y) (S : W →ₗ[F] X) (T : V →ₗ[F] W) :
    (R.comp S).comp T = R.comp (S.comp T) := rfl

theorem composition_distributes (S : W →ₗ[F] X) (T U : V →ₗ[F] W) :
    S.comp (T + U) = S.comp T + S.comp U := by
  ext x
  exact S.map_add (T x) (U x)

/-- Apostol's inverse is defined on the image of the map. -/
theorem inverse_on_range_unique (T : V →ₗ[F] W) (h : Function.Injective T) :
    ∃! S : LinearMap.range T →ₗ[F] V, Function.LeftInverse S T.rangeRestrict := by
  have he : Function.Bijective T.rangeRestrict :=
    ⟨fun _ _ hxy => h (congrArg Subtype.val hxy), (LinearMap.range_eq_top.mp T.range_rangeRestrict)⟩
  let e := LinearEquiv.ofBijective T.rangeRestrict he
  refine ⟨e.symm.toLinearMap, e.symm_apply_apply, fun S hS => ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := he.surjective y
  exact (hS x).trans (e.symm_apply_apply x).symm

theorem injective_iff_null_space_zero (T : V →ₗ[F] W) :
    Function.Injective T ↔ LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.symm

theorem injective_iff_rank_full [FiniteDimensional F V] (T : V →ₗ[F] W) :
    Function.Injective T ↔ finrank F (LinearMap.range T) = finrank F V := by
  rw [injective_iff_null_space_zero]
  have h := T.finrank_range_add_finrank_ker
  constructor
  · intro hk
    rw [hk, finrank_bot, add_zero] at h
    exact h
  · intro hr
    rw [hr, Nat.add_eq_left] at h
    exact Submodule.finrank_eq_zero.mp h

theorem prescribed_basis_values {ι : Type*} (b : Basis ι F V) (w : ι → W) :
    ∃! T : V →ₗ[F] W, ∀ i, T (b i) = w i := by
  refine ⟨b.constr F w, fun i => b.constr_basis F w i, fun T h => ?_⟩
  apply b.ext
  intro i
  rw [h, b.constr_basis]

/-- The surjection onto the range splits, giving lifts of the range vectors. -/
theorem range_has_linear_section (T : V →ₗ[F] W) :
    ∃ j : LinearMap.range T →ₗ[F] V, Function.RightInverse j T.rangeRestrict := by
  obtain ⟨j, hj⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  exact ⟨j, LinearMap.congr_fun hj⟩

/-- Every solution is a particular solution plus an element of the null space. -/
theorem solution_iff_kernel_translate (T : V →ₗ[F] W) {b : V} {c : W}
    (hb : T b = c) (x : V) :
    T x = c ↔ x - b ∈ LinearMap.ker T := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hb]

end Apostol.Chapter02
