import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Axler Chapter 4 — The polynomial division algorithm (§4.9) -/

namespace Axler.Chapter4.Division

open Polynomial
open scoped Classical
variable {F : Type*} [Field F]

theorem division_algorithm (p d : F[X]) (hd : d ≠ 0) :
    p = d * (p / d) + p % d ∧ (p % d).degree < d.degree := by
  exact ⟨(EuclideanDomain.div_add_mod p d).symm, degree_mod_lt p hd⟩

theorem division_unique (p d : F[X]) (hd : d ≠ 0) :
    ∃! qr : F[X] × F[X], p = d * qr.1 + qr.2 ∧ qr.2.degree < d.degree := by
  refine ⟨(p / d, p % d), division_algorithm p d hd, ?_⟩
  intro qr h
  have hz : (d * qr.1) % d = 0 := EuclideanDomain.mod_eq_zero.mpr ⟨qr.1, rfl⟩
  have hr : p % d = qr.2 := by
    conv_lhs => rw [h.1]
    rw [Polynomial.add_mod, hz, zero_add, (mod_eq_self_iff hd).mpr h.2]
  have he := (division_algorithm p d hd).1
  rw [hr] at he
  have hprod := add_right_cancel (h.1.symm.trans he)
  exact Prod.ext ((mul_left_cancel₀ hd) hprod) hr.symm

end Axler.Chapter4.Division
