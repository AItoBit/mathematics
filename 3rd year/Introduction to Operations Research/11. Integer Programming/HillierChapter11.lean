import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HillierLieberman.Chapter11

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem contingent_iff (a b : Bool) :
    bit a ≤ bit b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem mutually_exclusive_iff (a b : Bool) :
    bit a + bit b ≤ 1 ↔ ¬ (a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

/-- The two relaxed bounds must already hold throughout the relevant domain. -/
theorem either_or_bigM (lhs₁ rhs₁ lhs₂ rhs₂ M : ℚ)
    (h₁ : lhs₁ ≤ rhs₁ + M) (h₂ : lhs₂ ≤ rhs₂ + M) :
    (lhs₁ ≤ rhs₁ ∨ lhs₂ ≤ rhs₂) ↔
      ∃ y : Bool, lhs₁ ≤ rhs₁ + M * (bit y : ℚ) ∧
        lhs₂ ≤ rhs₂ + M * (1 - (bit y : ℚ)) := by
  constructor
  · rintro (h | h)
    · exact ⟨false, by simpa [bit] using h, by simpa [bit] using h₂⟩
    · exact ⟨true, by simpa [bit] using h₁, by simpa [bit] using h⟩
  · rintro ⟨y, hy₁, hy₂⟩
    cases y
    · exact Or.inl (by simpa [bit] using hy₁)
    · exact Or.inr (by simpa [bit] using hy₂)

def californiaValue (x₁ x₂ x₃ x₄ : Bool) : ℕ :=
  9 * bit x₁ + 5 * bit x₂ + 6 * bit x₃ + 4 * bit x₄

def californiaFeasible (x₁ x₂ x₃ x₄ : Bool) :=
  6 * bit x₁ + 3 * bit x₂ + 5 * bit x₃ + 2 * bit x₄ ≤ 10 ∧
  bit x₃ + bit x₄ ≤ 1 ∧ bit x₃ ≤ bit x₁ ∧ bit x₄ ≤ bit x₂

theorem california_optimum :
    californiaFeasible true true false false ∧
    californiaValue true true false false = 14 ∧
    ∀ a b c d, californiaFeasible a b c d →
      californiaValue a b c d ≤ 14 ∧
      (californiaValue a b c d = 14 ↔ a = true ∧ b = true ∧ c = false ∧ d = false) := by
  refine ⟨by unfold californiaFeasible; decide, by decide, ?_⟩
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    unfold californiaFeasible <;> decide

/-- The bounds and linear constraints of the California LP relaxation. -/
def californiaRelaxation (a b c d : ℚ) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧
    6 * a + 3 * b + 5 * c + 2 * d ≤ 10 ∧ c + d ≤ 1 ∧ c ≤ a ∧ d ≤ b

def californiaRelaxedValue (a b c d : ℚ) : ℚ := 9 * a + 5 * b + 6 * c + 4 * d

theorem california_relaxation_optimum :
    californiaRelaxation (5 / 6) 1 0 1 ∧
    californiaRelaxedValue (5 / 6) 1 0 1 = 33 / 2 ∧
    ∀ a b c d, californiaRelaxation a b c d → californiaRelaxedValue a b c d ≤ 33 / 2 := by
  refine ⟨by norm_num [californiaRelaxation], by norm_num [californiaRelaxedValue], ?_⟩
  intro a b c d h
  rcases h with ⟨_, _, _, hb, hc, _, _, hd, hbudget, _⟩
  unfold californiaRelaxedValue
  linarith

theorem california_zero_branch_optimum :
    californiaRelaxation 0 1 0 1 ∧ californiaRelaxedValue 0 1 0 1 = 9 ∧
    ∀ b c d, californiaRelaxation 0 b c d → californiaRelaxedValue 0 b c d ≤ 9 := by
  refine ⟨by norm_num [californiaRelaxation], by norm_num [californiaRelaxedValue], ?_⟩
  intro b c d h
  rcases h with ⟨_, _, _, hb, _, _, _, hd, _, _, hc, _⟩
  unfold californiaRelaxedValue
  linarith

theorem california_one_branch_optimum :
    californiaRelaxation 1 (4 / 5) 0 (4 / 5) ∧
    californiaRelaxedValue 1 (4 / 5) 0 (4 / 5) = 81 / 5 ∧
    ∀ b c d, californiaRelaxation 1 b c d → californiaRelaxedValue 1 b c d ≤ 81 / 5 := by
  refine ⟨by norm_num [californiaRelaxation], by norm_num [californiaRelaxedValue], ?_⟩
  intro b c d h
  rcases h with ⟨_, _, _, _, hc, _, _, _, hbudget, _, _, hd⟩
  unfold californiaRelaxedValue
  linarith

/-- An LP bound below the next integer rules out a strict improvement. -/
theorem fathom_integral_objective (value incumbent : ℤ) (bound : ℚ)
    (hvalue : (value : ℚ) ≤ bound) (hbound : bound < (incumbent : ℚ) + 1) :
    value ≤ incumbent := by
  by_contra! h
  have hnext : incumbent + 1 ≤ value := by omega
  have hrat : (incumbent : ℚ) + 1 ≤ (value : ℚ) := by exact_mod_cast hnext
  linarith

/-- A valid cut for the integer model that removes some fractional feasible points. -/
theorem california_warehouse_cut :
    (∀ a b c d, californiaFeasible a b c d → c = false) ∧
      californiaRelaxation 1 0 (4 / 5) 0 ∧ (0 : ℚ) < 4 / 5 := by
  refine ⟨?_, by norm_num [californiaRelaxation], by norm_num⟩
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    unfold californiaFeasible <;> decide

end HillierLieberman.Chapter11
