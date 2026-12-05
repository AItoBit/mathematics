import Mathlib.Logic.ExistsUnique

/-! # Hartshorne §33 — The parallel postulate

The existence and uniqueness clauses of Playfair's formulation, for abstract incidence
and parallelism relations.
-/

namespace Hartshorne.Section33

variable {Point Line : Type*}

def ThroughParallel (on : Point → Line → Prop) (parallel : Line → Line → Prop)
    (p : Point) (l : Line) (m : Line) : Prop :=
  on p m ∧ parallel m l

theorem playfair_iff_existence_and_uniqueness
    (on : Point → Line → Prop) (parallel : Line → Line → Prop) :
    (∀ p l, ¬ on p l → ∃! m, ThroughParallel on parallel p l m) ↔
      (∀ p l, ¬ on p l → ∃ m, ThroughParallel on parallel p l m) ∧
      (∀ p l, ¬ on p l → ∀ m n, ThroughParallel on parallel p l m →
        ThroughParallel on parallel p l n → m = n) := by
  constructor
  · intro h
    exact ⟨fun p l hp => let ⟨m, hm, _⟩ := h p l hp; ⟨m, hm⟩,
      fun p l hp m n hm hn =>
        let ⟨_, _, hu⟩ := h p l hp
        (hu m hm).trans (hu n hn).symm⟩
  · rintro ⟨he, hu⟩ p l hp
    obtain ⟨m, hm⟩ := he p l hp
    exact ⟨m, hm, fun n hn => hu p l hp n m hn hm⟩

end Hartshorne.Section33
