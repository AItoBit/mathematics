import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Apostol, Calculus II, Chapter 1 — Linear spaces
Selected results from §§1.4–1.9 of the second edition.
-/

namespace Apostol.Chapter01

open Module
variable {F : Type*} {V : Type u} [Field F] [AddCommGroup V] [Module F V]

theorem zero_unique (z : V) (hz : ∀ x, x + z = x) : z = 0 := by
  simpa using hz 0

theorem inverse_unique (x y : V) (h : x + y = 0) : y = -x := by
  exact (eq_neg_of_add_eq_zero_right h)

theorem subspace_iff_closed_under_two_term_combinations (S : Set V) (hS : S.Nonempty) :
    (∃ U : Submodule F V, (U : Set V) = S) ↔
      ∀ (a b : F) (x y : V), x ∈ S → y ∈ S → a • x + b • y ∈ S := by
  constructor
  · rintro ⟨U, rfl⟩ a b x y hx hy
    exact U.add_mem (U.smul_mem a hx) (U.smul_mem b hy)
  · intro h
    obtain ⟨z, hz⟩ := hS
    refine ⟨{ carrier := S
              zero_mem' := by simpa using h 0 0 z z hz hz
              add_mem' := fun hx hy => by simpa using h 1 1 _ _ hx hy
              smul_mem' := fun a x hx => by simpa using h a 0 x z hx hz }, rfl⟩

theorem independent_family_in_span_has_bounded_length {ι κ : Type*}
    [Fintype ι] [Fintype κ] (v : ι → V) (hv : LinearIndependent F v)
    (w : κ → Submodule.span F (Set.range v)) (hw : LinearIndependent F w) :
    Fintype.card κ ≤ Fintype.card ι := by
  haveI : Module.Finite F (Submodule.span F (Set.range v)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range v))
  have h := hw.fintype_card_le_finrank
  rwa [finrank_span_eq_card hv] at h

theorem basis_cardinality_invariant {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Basis ι F V) (c : Basis κ F V) : Fintype.card ι = Fintype.card κ :=
  (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c)

theorem independent_set_extends_to_basis {S : Set V} (h : LinearIndepOn F id S) :
    ∃ (ι : Type u) (b : Basis ι F V), S ⊆ Set.range b := by
  refine ⟨_, Basis.extend h, ?_⟩
  rw [Basis.range_extend]
  exact Basis.subset_extend h

theorem independent_family_of_full_length_spans [FiniteDimensional F V]
    {ι : Type*} [Fintype ι] (v : ι → V) (hv : LinearIndependent F v)
    (hd : Fintype.card ι = finrank F V) : Submodule.span F (Set.range v) = ⊤ :=
  hv.span_eq_top_of_card_eq_finrank' hd

end Apostol.Chapter01
