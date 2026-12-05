import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-! # Hartshorne §35 — Archimedean neutral geometry

Archimedes' segment axiom in real coordinates.
-/

namespace Hartshorne.Section35

theorem segment_repetition (a b : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, b < (n : ℝ) * a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
  exact ⟨n, (div_lt_iff₀ ha).mp hn⟩

theorem segment_repetition_from (origin a target : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, target < origin + (n : ℝ) * a := by
  obtain ⟨n, hn⟩ := segment_repetition a (target - origin) ha
  exact ⟨n, sub_lt_iff_lt_add'.mp hn⟩

/-- The final contradiction in the Saccheri–Legendre argument, isolated from
its geometric construction of a triangle with a smaller angle. -/
theorem angle_sum_le_of_small_angle_replacement (S straight : ℝ)
    (replacement : ∀ ε > 0, ∃ a b c : ℝ, a + b + c = S ∧ a < ε ∧ b + c < straight) :
    S ≤ straight := by
  by_contra! h
  obtain ⟨a, b, c, hsum, ha, hbc⟩ := replacement (S - straight) (sub_pos.mpr h)
  linarith

end Hartshorne.Section35
