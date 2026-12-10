import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected simplex-method results from Hillier and Lieberman,
*Introduction to Operations Research*, 9th edition, Chapter 4. -/

namespace HillierLieberman.Chapter04

variable {I : Type*}

/-- A feasible inequality is equivalent to introducing a nonnegative slack. -/
theorem slack_equivalence (a b : ℝ) :
    a ≤ b ↔ ∃ s : ℝ, 0 ≤ s ∧ a + s = b := by
  constructor
  · intro h
    exact ⟨b - a, sub_nonneg.mpr h, by ring⟩
  · rintro ⟨s, hs, he⟩
    linarith

/-- In a simplex dictionary, the basic variable in row i changes from b i to
b i − a i * t when the entering variable increases by t. A positive pivot
entry with the least ratio gives the largest feasible nonnegative step. -/
theorem minimum_ratio_step (a b : I → ℝ) (r : I) (hr : 0 < a r)
    (hb : ∀ i, 0 ≤ b i) (hmin : ∀ i, 0 < a i → b r / a r ≤ b i / a i) :
    (∀ i, 0 ≤ b i - a i * (b r / a r)) ∧
    b r - a r * (b r / a r) = 0 ∧
    (∀ t : ℝ, (∀ i, 0 ≤ b i - a i * t) → t ≤ b r / a r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : 0 < a i
    · have hh := (le_div_iff₀ hi).mp (hmin i hi)
      linarith only [hh]
    · have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (div_nonneg (hb r) hr.le)
      linarith only [hh, hb i]
  · rw [mul_div_cancel₀ _ hr.ne', sub_self]
  · intro t ht
    exact (le_div_iff₀ hr).mpr (by linarith only [ht r])

/-- If every entering-column coefficient is nonpositive, the entire
nonnegative step ray stays feasible. -/
theorem no_leaving_row (a b : I → ℝ) (ha : ∀ i, a i ≤ 0) (hb : ∀ i, 0 ≤ b i)
    (t : ℝ) (ht : 0 ≤ t) : ∀ i, 0 ≤ b i - a i * t := by
  intro i
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (ha i) ht).trans (hb i))

/-- The dictionary optimality test for a maximization problem: if all reduced
costs are nonpositive, the value at zero nonbasic variables bounds every
feasible nonbasic assignment. -/
theorem reduced_cost_bound [Fintype I] (z : ℝ) (c x : I → ℝ)
    (hc : ∀ i, c i ≤ 0) (hx : ∀ i, 0 ≤ x i) :
    z + (∑ i, c i * x i) ≤ z := by
  have h : (∑ i, c i * x i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hc i) (hx i)
  linarith

/-- Tabular pivot, operating on every column, including the right-hand side.
The pivot row is divided by the pivot entry and eliminated from the other rows. -/
def pivot {R C K : Type*} [DecidableEq R] [Field K]
    (T : R → C → K) (r : R) (c : C) (i : R) (j : C) : K :=
  if i = r then T r j / T r c else T i j - T i c * (T r j / T r c)

theorem pivot_column {R C K : Type*} [DecidableEq R] [Field K]
    (T : R → C → K) (r : R) (c : C) (h : T r c ≠ 0) (i : R) :
    pivot T r c i c = if i = r then 1 else 0 := by
  simp [pivot, div_self h]

/-- The augmented row equations use an assignment with last coordinate −1.
A nonzero pivot preserves their solution set (indeed, it preserves the full kernel). -/
theorem pivot_preserves_equations {R C K : Type*} [DecidableEq R] [Fintype C] [Field K]
    (T : R → C → K) (r : R) (c : C) (h : T r c ≠ 0) (v : C → K) :
    (∀ i, (∑ j, pivot T r c i j * v j) = 0) ↔
      (∀ i, (∑ j, T i j * v j) = 0) := by
  have hp : (∑ j, (T r j / T r c) * v j) = (∑ j, T r j * v j) / T r c := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have hr : (∑ j, pivot T r c r j * v j) = (∑ j, T r j * v j) / T r c := by
    simpa only [pivot, ite_true] using hp
  have hother (i : R) (hi : i ≠ r) :
      (∑ j, pivot T r c i j * v j) =
        (∑ j, T i j * v j) - T i c * ((∑ j, T r j * v j) / T r c) := by
    simp_rw [pivot, ite_eq_right hi, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
  constructor
  · intro hv
    have hz : (∑ j, T r j * v j) = 0 := by
      have he := hv r
      rw [hr] at he
      exact (div_eq_zero_iff.mp he).resolve_right h
    intro i
    by_cases hi : i = r
    · simpa [hi] using hz
    · have he := hv i
      rwa [hother i hi, hz, zero_div, mul_zero, sub_zero] at he
  · intro hv i
    by_cases hi : i = r
    · subst i
      rw [hr, hv, zero_div]
    · rw [hother i hi, hv, hv, zero_div, mul_zero, sub_zero]

/-- The zero objective criterion used at the end of Phase I for artificial variables. -/
theorem phase_one_zero_iff [Fintype I] (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (∑ i, u i) = 0 ↔ ∀ i, u i = 0 := by
  simpa using (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun i _ ↦ hu i))

section Wyndor

/-- Table 4.8, column order Z, x₁, x₂, x₃, x₄, x₅, right-hand side. -/
def wyndorInitial : Fin 4 → Fin 7 → ℚ :=
  ![![1, -3, -5, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 4],
    ![0, 0, 2, 0, 1, 0, 12],
    ![0, 3, 2, 0, 0, 1, 18]]

def wyndorFirst : Fin 4 → Fin 7 → ℚ :=
  ![![1, -3, 0, 0, 5/2, 0, 30],
    ![0, 1, 0, 1, 0, 0, 4],
    ![0, 0, 1, 0, 1/2, 0, 6],
    ![0, 3, 0, 0, -1, 1, 6]]

def wyndorFinal : Fin 4 → Fin 7 → ℚ :=
  ![![1, 0, 0, 0, 3/2, 1, 36],
    ![0, 0, 0, 1, 1/3, -1/3, 2],
    ![0, 0, 1, 0, 1/2, 0, 6],
    ![0, 1, 0, 0, -1/3, 1/3, 2]]

theorem wyndor_first_pivot : pivot wyndorInitial 2 2 = wyndorFirst := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [pivot, wyndorInitial, wyndorFirst, wyndorFinal]

theorem wyndor_second_pivot : pivot wyndorFirst 3 1 = wyndorFinal := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [pivot, wyndorInitial, wyndorFirst, wyndorFinal]

theorem wyndor_pivot_ratios :
    (wyndorInitial 2 6 / wyndorInitial 2 2 < wyndorInitial 3 6 / wyndorInitial 3 2) ∧
      (wyndorFirst 3 6 / wyndorFirst 3 1 < wyndorFirst 1 6 / wyndorFirst 1 1) := by
  norm_num [wyndorInitial, wyndorFirst]

/-- The final objective row proves global optimality for the original LP.
All variables are real, including the two final nonbasic slacks. -/
theorem wyndor_final_optimal (x₁ x₂ : ℝ)
    (h₄ : 2 * x₂ ≤ 12) (h₅ : 3 * x₁ + 2 * x₂ ≤ 18) :
    3 * x₁ + 5 * x₂ ≤ 36 := by
  have hrow : (3 * x₁ + 5 * x₂) +
      (3 / 2) * (12 - 2 * x₂) + (18 - (3 * x₁ + 2 * x₂)) = 36 := by ring
  linarith only [hrow, h₄, h₅]

theorem wyndor_final_solution :
    (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 6 ∧ (2 : ℝ) ≤ 4 ∧ 2 * (6 : ℝ) ≤ 12 ∧
      3 * (2 : ℝ) + 2 * 6 ≤ 18 ∧ 3 * (2 : ℝ) + 5 * 6 = 36 := by norm_num

end Wyndor

end HillierLieberman.Chapter04
