import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Axler §1C — Subspaces and direct sums -/

namespace Axler.Section1C

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

def subspaceOfClosedSet (s : Set V)
    (hz : 0 ∈ s)
    (ha : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s)
    (hs : ∀ (a : F) (v : V), v ∈ s → a • v ∈ s) : Submodule F V where
  carrier := s
  zero_mem' := hz
  add_mem' hx hy := ha _ hx _ hy
  smul_mem' a v hv := hs a v hv

theorem sum_membership (U W : Submodule F V) (x : V) :
    x ∈ U ⊔ W ↔ ∃ u ∈ U, ∃ w ∈ W, u + w = x :=
  Submodule.mem_sup

theorem sum_is_least (U W T : Submodule F V) :
    U ⊔ W ≤ T ↔ U ≤ T ∧ W ≤ T := sup_le_iff

theorem intersection_membership (U W : Submodule F V) (x : V) :
    x ∈ U ⊓ W ↔ x ∈ U ∧ x ∈ W := Iff.rfl

/-- Axler's criterion for uniqueness of the two summands, within their sum. -/
theorem direct_sum_criterion (U W : Submodule F V) :
    Disjoint U W ↔
      ∀ u₁ ∈ U, ∀ w₁ ∈ W, ∀ u₂ ∈ U, ∀ w₂ ∈ W,
        u₁ + w₁ = u₂ + w₂ → u₁ = u₂ ∧ w₁ = w₂ := by
  rw [Submodule.disjoint_def]
  constructor
  · intro h u₁ hu₁ w₁ hw₁ u₂ hu₂ w₂ hw₂ he
    have hd : u₁ - u₂ = w₂ - w₁ := by
      apply (sub_eq_sub_iff_add_eq_add).2
      simpa [add_comm] using he
    have hu : u₁ - u₂ = 0 := h _ (U.sub_mem hu₁ hu₂)
      (hd.symm ▸ W.sub_mem hw₂ hw₁)
    have eu := sub_eq_zero.mp hu
    refine ⟨eu, add_left_cancel (a := u₂) ?_⟩
    simpa only [eu] using he
  · intro h x hxU hxW
    exact (h x hxU 0 W.zero_mem 0 U.zero_mem x hxW (by simp)).1

theorem exercise12_union (U W : Submodule F V) :
    (∃ T : Submodule F V, (T : Set V) = (U : Set V) ∪ (W : Set V)) ↔
      U ≤ W ∨ W ≤ U := by
  constructor
  · rintro ⟨T, hT⟩
    by_contra! h
    obtain ⟨u, hu, hnu⟩ := Set.not_subset.mp h.1
    obtain ⟨w, hw, hnw⟩ := Set.not_subset.mp h.2
    have huT : u ∈ T := by change u ∈ (T : Set V); rw [hT]; exact Or.inl hu
    have hwT : w ∈ T := by change w ∈ (T : Set V); rw [hT]; exact Or.inr hw
    have hs : u + w ∈ (T : Set V) := T.add_mem huT hwT
    rw [hT] at hs
    rcases hs with hs | hs
    · exact hnw (by simpa using U.sub_mem hs hu)
    · exact hnu (by simpa using W.sub_mem hs hw)
  · rintro (h | h)
    · exact ⟨W, (Set.union_eq_right.mpr h).symm⟩
    · exact ⟨U, (Set.union_eq_left.mpr h).symm⟩

end Axler.Section1C
