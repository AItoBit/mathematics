import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §8.1 — Linear Inequalities
Fourth edition. Feasibility, convex combinations, and exact optimization of small examples.
-/
namespace Strang.Section08_01

/-- Taking a convex combination preserves an affine inequality. -/
theorem halfspace_combination (a b c x₁ y₁ x₂ y₂ t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : c ≤ a*x₁+b*y₁) (h₂ : c ≤ a*x₂+b*y₂) :
    c ≤ a*(t*x₁+(1-t)*x₂) + b*(t*y₁+(1-t)*y₂) := by
  have h₃ := mul_nonneg ht (sub_nonneg.mpr h₁)
  have h₄ := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h₂)
  nlinarith only [h₃,h₄]

def feasible (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 6 ≤ x+2*y ∧ 6 ≤ 2*x+y

/-- Exercise 1. The three feasible intersections of active boundary lines. -/
theorem exercise01_corners :
    feasible 0 6 ∧ feasible 2 2 ∧ feasible 6 0 := by
  norm_num [feasible]

/-- Exercise 2. The minimum of x+y is 4, attained only at (2,2). -/
theorem exercise02_sum (x y : ℝ) (h : feasible x y) :
    4 ≤ x+y ∧ (x+y = 4 ↔ x = 2 ∧ y = 2) := by
  rcases h with ⟨hx,hy,h₁,h₂⟩
  refine ⟨by linarith,?_⟩
  constructor
  · intro he
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

/-- The minimum of 3x+y is 6, attained only at (0,6). -/
theorem exercise02_weighted (x y : ℝ) (h : feasible x y) :
    6 ≤ 3*x+y ∧ (3*x+y = 6 ↔ x = 0 ∧ y = 6) := by
  rcases h with ⟨hx,hy,h₁,h₂⟩
  refine ⟨by linarith,?_⟩
  constructor
  · intro he
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

/-- Along the feasible y-axis ray, x-y is unbounded below. -/
theorem exercise02_unbounded (r : ℝ) : ∃ x y, feasible x y ∧ x-y < r := by
  have hy : |r| ≥ -r := neg_le_abs r
  refine ⟨0, 7+|r|, ⟨le_rfl,?_,?_,?_⟩, ?_⟩ <;> linarith [abs_nonneg r]

/-- Exercise 3. A certificate of infeasibility. -/
theorem exercise03 :
    ¬ ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 2*x+5*y ≤ 3 ∧ -3*x+8*y ≤ -5 := by
  rintro ⟨x,y,hx,hy,h₁,h₂⟩
  linarith

/-- Exercise 4. The feasible ray x=y≥1 makes the objective unbounded above. -/
theorem exercise04 (r : ℝ) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ -3*x+2*y ≤ -1 ∧ x-y ≤ 2 ∧ r < x+y := by
  have hr := le_abs_self r
  refine ⟨1+|r|,1+|r|,?_,?_,?_,?_,?_⟩ <;> linarith [abs_nonneg r]

/-- Exercise 6. The maximum on the three-coordinate simplex is 3. -/
theorem exercise06 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x+y+z = 1) : x+2*y+3*z ≤ 3 ∧ (x+2*y+3*z = 3 ↔ z = 1) := by
  refine ⟨by linarith,?_⟩
  constructor <;> intro h <;> linarith

end Strang.Section08_01
