import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected results from Hillier and Lieberman,
*Introduction to Operations Research*, 9th edition, Chapter 7. -/

open Finset
open scoped BigOperators

namespace HillierLieberman.Chapter07

variable {I D : Type*}

/-- The dual simplex ratio rule keeps every objective-row coefficient nonnegative,
makes the entering column zero, and uses the largest permissible row multiplier. -/
theorem dual_simplex_ratio_step (a c : I → ℝ) (r : I)
    (ha : a r < 0) (hc : ∀ i, 0 ≤ c i)
    (hmin : ∀ i, a i < 0 → c r / (-a r) ≤ c i / (-a i)) :
    (∀ i, 0 ≤ c i + (c r / (-a r)) * a i) ∧
    c r + (c r / (-a r)) * a r = 0 ∧
    (∀ t : ℝ, (∀ i, 0 ≤ c i + t * a i) → t ≤ c r / (-a r)) := by
  have hr : 0 < -a r := neg_pos.mpr ha
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : a i < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hi)).mp (hmin i hi)
      linarith only [h]
    · exact add_nonneg (hc i) (mul_nonneg (div_nonneg (hc r) hr.le) (le_of_not_gt hi))
  · have hh := div_mul_cancel₀ (c r) hr.ne'
    linarith only [hh]
  · intro t ht
    exact (le_div_iff₀ hr).mpr (by linarith only [ht r])

/-- A negative constraint-row RHS with no negative coefficient excludes
every nonnegative assignment. -/
theorem nonnegative_row_infeasible [Fintype I] (a : I → ℝ) (b : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : b < 0) :
    ¬ ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, a i * x i) = b := by
  rintro ⟨x, hx, h⟩
  have hs := sum_nonneg (s := univ) fun i _ ↦ mul_nonneg (ha i) (hx i)
  exact (not_lt_of_ge (h ▸ hs)) hb

/-- The convexity inequality for an attained maximum of parameter-affine objectives
over one fixed feasible set. -/
theorem parametric_max_convex (F : Set D) (base rate : D → ℝ)
    (V : ℝ → ℝ)
    (hV : ∀ p, (∀ x ∈ F, base x + p * rate x ≤ V p) ∧
      ∃ x ∈ F, base x + p * rate x = V p)
    (p q t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    V ((1 - t) * p + t * q) ≤ (1 - t) * V p + t * V q := by
  obtain ⟨x, hx, he⟩ := (hV ((1 - t) * p + t * q)).2
  calc
    _ = (1 - t) * (base x + p * rate x) + t * (base x + q * rate x) := by
      rw [← he]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left ((hV p).1 x hx) (sub_nonneg.mpr ht₁))
      (mul_le_mul_of_nonneg_left ((hV q).1 x hx) ht₀)

def wyndorFeasible (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ 4 ∧ 2 * y ≤ 12 ∧ 3 * x + 2 * y ≤ 18

def wyndorObjective (θ x y : ℝ) : ℝ := (3 + 2 * θ) * x + (5 - θ) * y

/-- The first interval in Table 7.2, with exact objective bound attained at (2,6). -/
theorem wyndor_parametric_first (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 9 / 7) :
    wyndorFeasible 2 6 ∧ wyndorObjective θ 2 6 = 36 - 2 * θ ∧
    ∀ x y, wyndorFeasible x y → wyndorObjective θ x y ≤ 36 - 2 * θ := by
  refine ⟨by norm_num [wyndorFeasible], by unfold wyndorObjective; ring, ?_⟩
  intro x y h
  have ha : 0 ≤ (3 + 2 * θ) / 3 := by linarith
  have hb : 0 ≤ (9 - 7 * θ) / 6 := by linarith
  have hA := mul_le_mul_of_nonneg_left h.2.2.2.2 ha
  have hB := mul_le_mul_of_nonneg_left h.2.2.2.1 hb
  unfold wyndorObjective
  linarith only [hA, hB]

theorem wyndor_parametric_second (θ : ℝ) (h₀ : 9 / 7 ≤ θ) (h₁ : θ ≤ 5) :
    wyndorFeasible 4 3 ∧ wyndorObjective θ 4 3 = 27 + 5 * θ ∧
    ∀ x y, wyndorFeasible x y → wyndorObjective θ x y ≤ 27 + 5 * θ := by
  refine ⟨by norm_num [wyndorFeasible], by unfold wyndorObjective; ring, ?_⟩
  intro x y h
  have ha : 0 ≤ (7 * θ - 9) / 2 := by linarith
  have hb : 0 ≤ (5 - θ) / 2 := by linarith
  have hA := mul_le_mul_of_nonneg_left h.2.2.1 ha
  have hB := mul_le_mul_of_nonneg_left h.2.2.2.2 hb
  unfold wyndorObjective
  linarith only [hA, hB]

theorem wyndor_parametric_third (θ : ℝ) (hθ : 5 ≤ θ) :
    wyndorFeasible 4 0 ∧ wyndorObjective θ 4 0 = 12 + 8 * θ ∧
    ∀ x y, wyndorFeasible x y → wyndorObjective θ x y ≤ 12 + 8 * θ := by
  refine ⟨by norm_num [wyndorFeasible], by unfold wyndorObjective; ring, ?_⟩
  intro x y h
  have hA := mul_le_mul_of_nonneg_left h.2.2.1 (show 0 ≤ 3 + 2 * θ by linarith)
  have hB := mul_nonpos_of_nonpos_of_nonneg (show 5 - θ ≤ 0 by linarith) h.2.1
  unfold wyndorObjective
  linarith only [hA, hB]

/-- The upper-bound substitution is a bijective reflection of the allowed interval. -/
theorem upper_bound_complement (x u : ℝ) :
    (0 ≤ x ∧ x ≤ u) ↔ (0 ≤ u - x ∧ u - x ≤ u) := by
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- Section 7.3's initial dictionary has largest feasible entering step 1,
where x₃ reaches its upper bound. The parameter t equals the entering x₁. -/
theorem bounded_example_step (t : ℝ) :
    (0 ≤ t ∧ t ≤ 4 ∧ 0 ≤ 12 - 4 * t ∧ 12 - 4 * t ≤ 15 ∧
      0 ≤ 4 + 2 * t ∧ 4 + 2 * t ≤ 6) ↔ (0 ≤ t ∧ t ≤ 1) := by
  constructor
  · intro h
    exact ⟨h.1, by linarith only [h.2.2.2.2.2]⟩
  · rintro ⟨h₀, h₁⟩
    exact ⟨h₀, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A strict fraction of a step toward a nonnegative point stays positive,
including when a coordinate of the target lies on the boundary. -/
theorem interior_step_positive (x target t : ℝ) (hx : 0 < x) (hy : 0 ≤ target)
    (h₀ : 0 ≤ t) (h₁ : t < 1) :
    0 < (1 - t) * x + t * target :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h₁) hx) (mul_nonneg h₀ hy)

noncomputable def halfStep (x y : ℝ) : ℝ × ℝ := (x / 2, (y + 8) / 2)

/-- The modified equality example's half-step preserves its line constraint,
stays strictly positive, and improves the objective. -/
theorem equality_example_half_step (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (he : x + y = 8) :
    0 < (halfStep x y).1 ∧ 0 < (halfStep x y).2 ∧
    (halfStep x y).1 + (halfStep x y).2 = 8 ∧
    x + 2 * y < (halfStep x y).1 + 2 * (halfStep x y).2 := by
  unfold halfStep
  dsimp
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem equality_example_first_two :
    halfStep 4 4 = (2, 6) ∧ halfStep 2 6 = (1, 7) := by
  norm_num [halfStep]

/-- The bounded example's feasible assignment (1,8,6) attains its objective bound. -/
theorem bounded_example_optimum :
    (4 * (1 : ℝ) + 8 = 12) ∧ (-2 * (1 : ℝ) + 6 = 4) ∧
    (2 * (1 : ℝ) + 8 + 2 * 6 = 22) ∧
    ∀ x y z : ℝ, 4 * x + y = 12 → -2 * x + z = 4 → z ≤ 6 →
      2 * x + y + 2 * z ≤ 22 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro x y z h₁ h₂ hz
  linarith only [h₁, h₂, hz]

/-- The normalized step in §7.4 keeps each coordinate positive when the
negative directional coordinates have magnitude at most v. -/
theorem scaled_interior_step_positive (g v α : ℝ)
    (hv : 0 < v) (hg : -v ≤ g) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    0 < 1 + (α / v) * g := by
  have hmul := mul_le_mul_of_nonneg_left hg (div_nonneg hα₀ hv.le)
  have he : (α / v) * v = α := div_mul_cancel₀ _ hv.ne'
  rw [mul_neg, he] at hmul
  linarith only [hmul, hα₁]

/-- The first transformed-direction step and unscaling in the inequality example. -/
theorem interior_example_first_step :
    (2 * (1 + ((1 / 2 : ℚ) / 2) * 1),
      2 * (1 + ((1 / 2 : ℚ) / 2) * 3),
      4 * (1 + ((1 / 2 : ℚ) / 2) * (-2))) = ((5 / 2 : ℚ), (7 / 2 : ℚ), (2 : ℚ)) := by
  norm_num

section DualTableaux

/-- Table 7.1, with columns Z, y₁, y₂, y₃, y₄, y₅, RHS. -/
def dualInitial : Fin 3 → Fin 7 → ℚ :=
  ![![1, 4, 12, 18, 0, 0, 0], ![0, -1, 0, -3, 1, 0, -3], ![0, 0, -2, -2, 0, 1, -5]]

def dualFirst : Fin 3 → Fin 7 → ℚ :=
  ![![1, 4, 0, 6, 0, 6, -30], ![0, -1, 0, -3, 1, 0, -3],
    ![0, 0, 1, 1, 0, -1/2, 5/2]]

def dualFinal : Fin 3 → Fin 7 → ℚ :=
  ![![1, 2, 0, 0, 2, 6, -36], ![0, 1/3, 0, 1, -1/3, 0, 1],
    ![0, -1/3, 1, 0, 1/3, -1/2, 3/2]]

private def rowPivot (T : Fin 3 → Fin 7 → ℚ) (r : Fin 3) (c : Fin 7)
    (i : Fin 3) (j : Fin 7) : ℚ :=
  if i = r then T r j / T r c else T i j - T i c * (T r j / T r c)

theorem wyndor_dual_tableau_pivots :
    rowPivot dualInitial 2 2 = dualFirst ∧ rowPivot dualFirst 1 3 = dualFinal := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rowPivot, dualInitial, dualFirst, dualFinal]

end DualTableaux

end HillierLieberman.Chapter07
