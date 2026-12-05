import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! # Hartshorne §44 — The five regular solids

Numerical classification from the strict angle bound and the incidence counts.
Here p is the number of sides of a face and q the valence at each vertex.
-/

namespace Hartshorne.Section44

theorem regular_type (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hangle : (p - 2) * (q - 2) < 4) :
    (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 3 ∧ q = 5) ∨
      (p = 4 ∧ q = 3) ∨ (p = 5 ∧ q = 3) := by
  have hp' : p ≤ 5 := by
    have h := Nat.mul_le_mul_left (p - 2) (show 1 ≤ q - 2 by omega)
    rw [Nat.mul_one] at h
    omega
  have hq' : q ≤ 5 := by
    have h := Nat.mul_le_mul_right (q - 2) (show 1 ≤ p - 2 by omega)
    rw [Nat.one_mul] at h
    omega
  interval_cases p <;> interval_cases q
  all_goals first | decide | norm_num at hangle

theorem regular_incidence_counts (p q V E F : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hangle : (p - 2) * (q - 2) < 4)
    (hf : p * F = 2 * E) (hv : q * V = 2 * E) (he : V + F = E + 2) :
    (p = 3 ∧ q = 3 ∧ V = 4 ∧ E = 6 ∧ F = 4) ∨
    (p = 3 ∧ q = 4 ∧ V = 6 ∧ E = 12 ∧ F = 8) ∨
    (p = 3 ∧ q = 5 ∧ V = 12 ∧ E = 30 ∧ F = 20) ∨
    (p = 4 ∧ q = 3 ∧ V = 8 ∧ E = 12 ∧ F = 6) ∨
    (p = 5 ∧ q = 3 ∧ V = 20 ∧ E = 30 ∧ F = 12) := by
  rcases regular_type p q hp hq hangle with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; omega

end Hartshorne.Section44
