import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Axler §2A — Span and linear independence

Selected statements and exercises from Sheldon Axler's *Linear Algebra Done Right*,
fourth edition. Finite lists are represented by families indexed by `Fin n`.
-/

namespace Axler.Section2A

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem span_is_least (S : Set V) (U : Submodule F V) :
    Submodule.span F S ≤ U ↔ S ⊆ (U : Set V) :=
  Submodule.span_le

theorem length_le_of_independent_of_spanning {m n : ℕ}
    (v : Fin m → V) (w : Fin n → V)
    (hv : LinearIndependent F v) (hw : Submodule.span F (Set.range w) = ⊤) :
    m ≤ n := by
  haveI : Module.Finite F V := Module.finite_def.mpr (hw ▸ Submodule.fg_span (Set.finite_range w))
  simpa using hv.fintype_card_le_finrank.trans (finrank_le_of_span_eq_top hw)

theorem finite_dimensional_subspace [FiniteDimensional F V] (U : Submodule F V) :
    FiniteDimensional F U := inferInstance

theorem exercise2_successive_differences (a b c d : V) :
    Submodule.span F ({a - b, b - c, c - d, d} : Set V) =
      Submodule.span F ({a, b, c, d} : Set V) := by
  let P := Submodule.span F ({a, b, c, d} : Set V)
  let Q := Submodule.span F ({a - b, b - c, c - d, d} : Set V)
  have ha : a ∈ P := Submodule.subset_span (by simp)
  have hb : b ∈ P := Submodule.subset_span (by simp)
  have hc : c ∈ P := Submodule.subset_span (by simp)
  have hd : d ∈ P := Submodule.subset_span (by simp)
  have hab : a - b ∈ Q := Submodule.subset_span (by simp)
  have hbc : b - c ∈ Q := Submodule.subset_span (by simp)
  have hcd : c - d ∈ Q := Submodule.subset_span (by simp)
  have hdQ : d ∈ Q := Submodule.subset_span (by simp)
  have hcQ : c ∈ Q := by simpa only [sub_add_cancel] using Q.add_mem hcd hdQ
  have hbQ : b ∈ Q := by simpa only [sub_add_cancel] using Q.add_mem hbc hcQ
  have haQ : a ∈ Q := by simpa only [sub_add_cancel] using Q.add_mem hab hbQ
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact P.sub_mem ha hb
    · exact P.sub_mem hb hc
    · exact P.sub_mem hc hd
    · exact hd
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact haQ
    · exact hbQ
    · exact hcQ
    · exact hdQ

theorem exercise4a_singleton_independent (v : Fin 1 → V) :
    LinearIndependent F v ↔ v 0 ≠ 0 := linearIndependent_unique_iff

end Axler.Section2A
