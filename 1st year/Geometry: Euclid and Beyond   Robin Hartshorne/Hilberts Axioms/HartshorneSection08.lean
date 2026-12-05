import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith

/-! # Hartshorne §8 — Congruence of Line Segments
Length in a real line coordinate, ray transport, and halves of equals.
-/
namespace Hartshorne.Hilbert.Section08

def length (a b : ℝ) : ℝ := |b-a|

theorem length_symmetric (a b : ℝ) : length a b = length b a := by
  unfold length
  exact abs_sub_comm b a

theorem segment_addition {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    length a b + length b c = length a c := by
  unfold length
  rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hbc),
    abs_of_nonneg (sub_nonneg.mpr (hab.trans hbc))]
  ring

/-- C1 on the positive ray: a prescribed positive length has one endpoint. -/
theorem transport_positive_ray (a l : ℝ) (hl : 0 < l) :
    ∃! b : ℝ, a < b ∧ length a b = l := by
  refine ⟨a+l,⟨by linarith,?_⟩,?_⟩
  · simp [length,hl.le]
  · rintro b ⟨hb,he⟩
    rw [length, abs_of_nonneg (sub_nonneg.mpr hb.le)] at he
    linarith

/-- Exercise 8.2. Halves of equal segments are equal, and each midpoint
is determined by the endpoints. -/
theorem exercise02 (a b c d e f : ℝ)
    (hae : a ≤ e) (heb : e ≤ b) (hcf : c ≤ f) (hfd : f ≤ d)
    (he : length a e = length e b) (hf : length c f = length f d)
    (h : length a b = length c d) :
    length a e = length c f ∧ e = (a+b)/2 ∧ f = (c+d)/2 := by
  have h₁ := segment_addition hae heb
  have h₂ := segment_addition hcf hfd
  refine ⟨by linarith,?_,?_⟩
  · unfold length at he
    rw [abs_of_nonneg (sub_nonneg.mpr hae), abs_of_nonneg (sub_nonneg.mpr heb)] at he
    linarith
  · unfold length at hf
    rw [abs_of_nonneg (sub_nonneg.mpr hcf), abs_of_nonneg (sub_nonneg.mpr hfd)] at hf
    linarith

end Hartshorne.Hilbert.Section08
