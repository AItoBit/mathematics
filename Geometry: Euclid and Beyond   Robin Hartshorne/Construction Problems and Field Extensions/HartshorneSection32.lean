import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Nat.Prime.Basic

/-! # Hartshorne §32 — Finite field extensions

The tower law, the Galois correspondence, and the power-of-two degree obstruction.
-/

namespace Hartshorne.Section32

open Module

variable {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]

theorem tower_degree : finrank F E = finrank F K * finrank K E :=
  (Module.finrank_mul_finrank F K E).symm

theorem intermediate_degree_dvd : finrank F K ∣ finrank F E :=
  ⟨finrank K E, tower_degree⟩

theorem quadratic_step_degree (n : ℕ)
    (hBase : finrank F K = 2 ^ n) (hStep : finrank K E = 2) :
    finrank F E = 2 ^ (n + 1) := by
  rw [tower_degree (K := K), hBase, hStep, pow_succ]

theorem three_not_dvd_power_two (n : ℕ) : ¬ 3 ∣ 2 ^ n := by
  intro h
  have hprime : Nat.Prime 3 := by decide
  exact (by decide : ¬ 3 ∣ 2) (hprime.dvd_of_dvd_pow h)

theorem exclude_cubic_intermediate (n : ℕ) (h : finrank F E = 2 ^ n) :
    finrank F K ≠ 3 := by
  intro hc
  have hd := intermediate_degree_dvd (F := F) (K := K) (E := E)
  rw [hc, h] at hd
  exact three_not_dvd_power_two n hd

/-- An intermediate field in a finite Galois extension is the fixed field of
the automorphisms that fix it pointwise. -/
theorem recover_intermediate_field [FiniteDimensional F E] [IsGalois F E]
    (L : IntermediateField F E) :
    IntermediateField.fixedField L.fixingSubgroup = L :=
  IsGalois.fixedField_fixingSubgroup L

/-- The subgroup fixing an intermediate field has order equal to the relative degree. -/
theorem fixing_subgroup_order [FiniteDimensional F E] [IsGalois F E]
    (L : IntermediateField F E) :
    Nat.card L.fixingSubgroup = finrank L E :=
  IsGalois.card_fixingSubgroup_eq_finrank L

end Hartshorne.Section32
