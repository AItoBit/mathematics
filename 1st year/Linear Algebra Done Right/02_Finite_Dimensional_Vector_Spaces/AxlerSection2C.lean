import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Axler §2C — Dimension -/

namespace Axler.Section2C

open Module
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem basis_lengths_agree {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Basis ι F V) (c : Basis κ F V) : Fintype.card ι = Fintype.card κ :=
  (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c)

variable [FiniteDimensional F V]

theorem subspace_dimension_le (U : Submodule F V) : finrank F U ≤ finrank F V :=
  U.finrank_le

theorem full_dimension_subspace (U : Submodule F V) (h : finrank F U = finrank F V) :
    U = ⊤ := Submodule.eq_top_of_finrank_eq h

theorem independent_of_right_length_spans {ι : Type*} [Fintype ι]
    (v : ι → V) (h : LinearIndependent F v) (hlen : Fintype.card ι = finrank F V) :
    Submodule.span F (Set.range v) = ⊤ := h.span_eq_top_of_card_eq_finrank' hlen

omit [FiniteDimensional F V] in
theorem spanning_of_right_length_independent {ι : Type*} [Fintype ι]
    (v : ι → V) (h : Submodule.span F (Set.range v) = ⊤)
    (hlen : Fintype.card ι = finrank F V) : LinearIndependent F v := by
  exact linearIndependent_of_top_le_span_of_card_eq_finrank h.ge hlen

theorem dimension_of_sum (U W : Submodule F V) :
    finrank F ↑(U ⊔ W) + finrank F ↑(U ⊓ W) = finrank F U + finrank F W :=
  U.finrank_sup_add_finrank_inf_eq W

/-- A dimension bound underlying Exercises 11 and 13. -/
theorem intersection_dimension_lower_bound (U W : Submodule F V) :
    finrank F U + finrank F W ≤ finrank F V + finrank F ↑(U ⊓ W) := by
  rw [← dimension_of_sum U W]
  exact Nat.add_le_add_right (Submodule.finrank_le (U ⊔ W)) _

/-- Exercise 12 for arbitrary dimensions. -/
theorem spanning_with_matching_dimensions_is_complementary (U W : Submodule F V)
    (hs : U ⊔ W = ⊤) (hd : finrank F U + finrank F W = finrank F V) : IsCompl U W := by
  have h := dimension_of_sum U W
  rw [hs, finrank_top, hd, Nat.add_eq_left] at h
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h), codisjoint_iff.mpr hs⟩

theorem exercise15_triple_intersection (U W T : Submodule F V)
    (h : 2 * finrank F V < finrank F U + finrank F W + finrank F T) :
    U ⊓ W ⊓ T ≠ ⊥ := by
  intro hz
  have h₁ := intersection_dimension_lower_bound U W
  have h₂ := intersection_dimension_lower_bound (U ⊓ W) T
  rw [hz, finrank_bot, add_zero] at h₂
  omega

end Axler.Section2C
