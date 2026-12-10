import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BurdenFaires.Chapter01

/-- Exercise Set 1.1, Problem 1, with a negative left endpoint value. -/
theorem zero_of_opposite_signs {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ x ∈ Set.Icc a b, f x = 0 :=
  intermediate_value_Icc hab hf ⟨ha.le, hb.le⟩

/-- Exercise Set 1.1, Problem 5. -/
theorem cubic_unique_zero (k : ℝ) : ∃! x : ℝ, x ^ 3 + 2 * x + k = 0 := by
  let r : ℝ := |k| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr.le _
  have hl : (-r) ^ 3 + 2 * (-r) + k < 0 := by
    linarith [le_abs_self k, show r = |k| + 1 from rfl]
  have hu : 0 < r ^ 3 + 2 * r + k := by
    linarith [neg_abs_le k, show r = |k| + 1 from rfl]
  obtain ⟨x, _, hx⟩ := zero_of_opposite_signs (f := fun x => x ^ 3 + 2 * x + k)
    (show -r ≤ r by linarith) (by fun_prop) hl hu
  refine ⟨x, hx, ?_⟩
  intro y hy
  have hfactor : (y - x) * (y ^ 2 + y * x + x ^ 2 + 2) = 0 := by
    calc
      _ = (y ^ 3 + 2 * y + k) - (x ^ 3 + 2 * x + k) := by ring
      _ = _ := by rw [hy, hx, sub_self]
  have hpos : 0 < y ^ 2 + y * x + x ^ 2 + 2 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hpos.ne')

noncomputable def relativeError (exactValue approximate : ℝ) : ℝ :=
  |exactValue - approximate| / |exactValue|

/-- The open relative-error interval for a positive target. -/
theorem relative_error_interval {p ε q : ℝ} (hp : 0 < p) :
    relativeError p q < ε ↔ p - ε * p < q ∧ q < p + ε * p := by
  unfold relativeError
  rw [abs_of_pos hp, div_lt_iff₀ hp, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem relative_error_150 (q : ℝ) :
    relativeError 150 q < 1 / 1000 ↔ 14985 / 100 < q ∧ q < 15015 / 100 := by
  rw [relative_error_interval (by norm_num : (0 : ℝ) < 150)]
  norm_num

theorem relative_error_900 (q : ℝ) :
    relativeError 900 q < 1 / 1000 ↔ 8991 / 10 < q ∧ q < 9009 / 10 := by
  rw [relative_error_interval (by norm_num : (0 : ℝ) < 900)]
  norm_num

theorem relative_error_1500 (q : ℝ) :
    relativeError 1500 q < 1 / 1000 ↔ 14985 / 10 < q ∧ q < 15015 / 10 := by
  rw [relative_error_interval (by norm_num : (0 : ℝ) < 1500)]
  norm_num

theorem relative_error_90 (q : ℝ) :
    relativeError 90 q < 1 / 1000 ↔ 8991 / 100 < q ∧ q < 9009 / 100 := by
  rw [relative_error_interval (by norm_num : (0 : ℝ) < 90)]
  norm_num

/-- Exercise Set 1.2, Problem 12(c), the cubic Taylor substitution in exact arithmetic. -/
theorem cubic_taylor_substitution {x : ℝ} (hx : x ≠ 0) :
    ((1 + x + x ^ 2 / 2 + x ^ 3 / 6) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) / x =
      2 + x ^ 2 / 3 := by
  field_simp
  ring

/-- Coefficients are ordered from constant term to highest degree. -/
def horner {R : Type*} [Semiring R] (x : R) : List R → R
  | [] => 0
  | a :: as => a + x * horner x as

def powerSum {R : Type*} [Semiring R] (x : R) (offset : ℕ) : List R → R
  | [] => 0
  | a :: as => x ^ offset * a + powerSum x (offset + 1) as

/-- Exercise Set 1.3, Problem 9, correctness of nested evaluation. -/
theorem horner_correct {R : Type*} [Semiring R] (x : R) (as : List R) (offset : ℕ) :
    powerSum x offset as = x ^ offset * horner x as := by
  induction as generalizing offset with
  | nil => simp [powerSum, horner]
  | cons a as ih =>
    simp only [powerSum, horner, ih, mul_add, pow_succ, mul_assoc]

/-- Exercise Set 1.3, Problem 1, exact summation before introducing rounding. -/
theorem reverse_sum_exact {R : Type*} [AddCommMonoid R] (values : List R) :
    values.reverse.sum = values.sum := by
  exact List.sum_reverse values

end BurdenFaires.Chapter01
