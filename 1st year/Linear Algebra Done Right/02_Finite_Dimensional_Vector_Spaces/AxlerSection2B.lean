import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Submodule.Pointwise

/-! # Axler §2B — Bases -/

namespace Axler.Section2B

open BigOperators
universe u

variable {F : Type*} {V : Type u} [Field F] [AddCommGroup V] [Module F V]

theorem unique_basis_coordinates {ι : Type*} [Fintype ι] (b : Module.Basis ι F V) (v : V) :
    ∃! c : ι → F, ∑ i, c i • b i = v := by
  refine ⟨b.equivFun v, b.sum_equivFun v, fun c hc => ?_⟩
  apply b.equivFun.symm.injective
  rw [b.equivFun_symm_apply, b.equivFun.symm_apply_apply]
  exact hc

theorem basis_criterion {ι : Type*} [Fintype ι] (w : ι → V) :
    (LinearIndependent F w ∧ Submodule.span F (Set.range w) = ⊤) ↔
      ∀ v : V, ∃! c : ι → F, ∑ i, c i • w i = v := by
  constructor
  · rintro ⟨hi, hs⟩
    let b := Module.Basis.mk hi hs.ge
    simpa only [b, Module.Basis.coe_mk] using unique_basis_coordinates b
  · intro h
    constructor
    · rw [Fintype.linearIndependent_iffₛ]
      intro f g he i
      obtain ⟨c, _, hc⟩ := h (∑ j, g j • w j)
      exact congrFun ((hc f he).trans (hc g rfl).symm) i
    · apply top_unique
      intro v _
      obtain ⟨c, hc, _⟩ := h v
      rw [← hc]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem spanning_set_contains_basis {S : Set V} (h : Submodule.span F S = ⊤) :
    ∃ (ι : Type u) (b : Module.Basis ι F V), Set.range b ⊆ S := by
  exact ⟨_, Module.Basis.ofSpan h.ge, Module.Basis.ofSpan_subset h.ge⟩

theorem independent_set_extends_to_basis {S : Set V} (h : LinearIndepOn F id S) :
    ∃ (ι : Type u) (b : Module.Basis ι F V), S ⊆ Set.range b := by
  refine ⟨_, Module.Basis.extend h, ?_⟩
  rw [Module.Basis.range_extend]
  exact Module.Basis.subset_extend h

theorem subspace_has_complement (U : Submodule F V) :
    ∃ W : Submodule F V, IsCompl U W := U.exists_isCompl

theorem exercise5_basis_in_union (U W : Submodule F V) (h : U ⊔ W = ⊤) :
    ∃ (ι : Type u) (b : Module.Basis ι F V), Set.range b ⊆ (U : Set V) ∪ (W : Set V) := by
  have hs : Submodule.span F ((U : Set V) ∪ (W : Set V)) = ⊤ := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq, h]
  exact spanning_set_contains_basis hs

end Axler.Section2B
