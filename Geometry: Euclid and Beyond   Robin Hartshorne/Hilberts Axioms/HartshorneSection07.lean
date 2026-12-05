import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Hartshorne §7 — Axioms of Betweenness
Betweenness on a parametrized real line, and the crossing of an affine side.
-/
namespace Hartshorne.Hilbert.Section07

def Between (a b c : ℝ) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

theorem between_symm {a b c : ℝ} (h : Between a b c) : Between c b a :=
  h.symm

/-- Exercise 7.1(a), in a real line coordinate. -/
theorem exercise01a {a b c d : ℝ} (h : Between a b c) (h' : Between b c d) :
    Between a b d ∧ Between a c d := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rcases h' with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · exact ⟨Or.inl ⟨h₁,by linarith⟩,Or.inl ⟨by linarith,h₄⟩⟩
  · linarith
  · linarith
  · exact ⟨Or.inr ⟨by linarith,h₂⟩,Or.inr ⟨h₃,by linarith⟩⟩

/-- Exercise 7.1(b), nested betweenness. -/
theorem exercise01b {a b c d : ℝ} (h : Between a b d) (h' : Between b c d) :
    Between a b c ∧ Between a c d := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rcases h' with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · exact ⟨Or.inl ⟨h₁,h₃⟩,Or.inl ⟨by linarith,h₄⟩⟩
  · linarith
  · linarith
  · exact ⟨Or.inr ⟨h₄,h₂⟩,Or.inr ⟨h₃,by linarith⟩⟩

/-- Opposite signs of an affine line equation at the endpoints give exactly
one crossing in the open segment. Here u,v are the endpoint values. -/
theorem opposite_sides_cross (u v : ℝ) (hu : u < 0) (hv : 0 < v) :
    ∃! t : ℝ, 0 < t ∧ t < 1 ∧ (1-t)*u+t*v = 0 := by
  have hd : 0 < v-u := by linarith
  refine ⟨-u/(v-u),⟨div_pos (by linarith) hd, (div_lt_iff₀ hd).2 (by linarith), ?_⟩,?_⟩
  · field_simp
    ring
  · rintro t ⟨_,_,he⟩
    apply (eq_div_iff hd.ne').2
    nlinarith only [he]

end Hartshorne.Hilbert.Section07
