import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strang, Linear Algebra and Its Applications
## Preliminaries (fourth edition, preface pp. iv–vii)

We formalize the two explicit matrix examples from the preface.
The final section gives original exercises with solutions.
-/

namespace Strang.Preliminaries

open Matrix
open scoped Matrix

section TwoColumns

variable {m : Type*}

/-- The matrix-vector product takes a linear combination of the two columns. -/
theorem two_column_combination (A : Matrix m (Fin 2) ℝ) (c d : ℝ) (i : m) :
    (A *ᵥ ![c, d]) i = A i 0 * c + A i 1 * d := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The two columns in the first example on page v. -/
def columnExample : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 1; 2, 3; 3, 4]

theorem columnExample_mulVec (c d : ℝ) :
    columnExample *ᵥ ![c, d] = ![c + d, 2 * c + 3 * d, 3 * c + 4 * d] := by
  funext i
  rw [two_column_combination]
  fin_cases i <;> norm_num [columnExample]

/-- The column space of the example is the plane whose last coordinate
is the sum of the first two. -/
theorem columnExample_plane (x y z : ℝ) :
    (∃ c d : ℝ, columnExample *ᵥ ![c, d] = ![x, y, z]) ↔ z = x + y := by
  constructor
  · rintro ⟨c, d, h⟩
    rw [columnExample_mulVec] at h
    have h₀ : c + d = x := congrFun h 0
    have h₁ : 2 * c + 3 * d = y := congrFun h 1
    have h₂ : 3 * c + 4 * d = z := congrFun h 2
    linarith
  · intro h
    refine ⟨3 * x - y, y - 2 * x, ?_⟩
    rw [columnExample_mulVec]
    funext i
    fin_cases i <;> simp <;> linarith

/-- The problem posed on page v, including uniqueness and the effect of
changing the third coordinate. -/
theorem preface_system (c d z : ℝ) :
    columnExample *ᵥ ![c, d] = ![2, 5, z] ↔ c = 1 ∧ d = 1 ∧ z = 7 := by
  rw [columnExample_mulVec]
  constructor
  · intro h
    have h₀ : c + d = 2 := congrFun h 0
    have h₁ : 2 * c + 3 * d = 5 := congrFun h 1
    have h₂ : 3 * c + 4 * d = z := congrFun h 2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    funext i
    fin_cases i <;> norm_num

end TwoColumns

/-- The matrix with dependent columns and rows on pp. vi–vii. -/
def dependentExample : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 2; 1, 2, 3; 1, 3, 4]

theorem third_column_eq_sum (i : Fin 3) :
    dependentExample i 2 = dependentExample i 0 + dependentExample i 1 := by
  fin_cases i
  · change (2 : ℝ) = 1 + 1
    norm_num
  · change (3 : ℝ) = 1 + 2
    norm_num
  · change (4 : ℝ) = 1 + 3
    norm_num

theorem third_row_eq_combination (j : Fin 3) :
    dependentExample 2 j = 2 * dependentExample 1 j - dependentExample 0 j := by
  fin_cases j
  · change (1 : ℝ) = 2 * 1 - 1
    norm_num
  · change (3 : ℝ) = 2 * 2 - 1
    norm_num
  · change (4 : ℝ) = 2 * 3 - 2
    norm_num

section Exercises

/-- Exercise 1. Evaluate the combination with coefficients 3 and 4. -/
theorem exercise_combination :
    columnExample *ᵥ ![(3 : ℝ), 4] = ![7, 18, 25] := by
  rw [columnExample_mulVec]
  funext i
  fin_cases i <;> norm_num

/-- Exercise 2. Changing the third coordinate to 8 makes the system inconsistent. -/
theorem exercise_inconsistent :
    ¬ ∃ c d : ℝ, columnExample *ᵥ ![c, d] = ![2, 5, 8] := by
  rw [columnExample_plane]
  norm_num

/-- Exercise 3. Exhibit a nonzero null vector for the dependent matrix. -/
theorem exercise_null_vector :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ dependentExample *ᵥ x = 0 := by
  refine ⟨![1, 1, -1], ?_, ?_⟩
  · intro h
    have h₀ : (1 : ℝ) = 0 := congrFun h 0
    norm_num at h₀
  · funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith [third_column_eq_sum i]

end Exercises
end Strang.Preliminaries
