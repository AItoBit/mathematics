import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BurdenFaires.Chapter02

/-- Weak endpoint signs allow an exact midpoint root to remain in the next bracket. -/
noncomputable def bisect (f : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let m := (a + b) / 2
  if f m ≤ 0 then (m, b) else (a, m)

theorem bisect_preserves_bracket (f : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    let next := bisect f a b
    a ≤ next.1 ∧ next.1 ≤ next.2 ∧ next.2 ≤ b ∧
      f next.1 ≤ 0 ∧ 0 ≤ f next.2 ∧ next.2 - next.1 = (b - a) / 2 := by
  dsimp [bisect]
  split
  · exact ⟨by linarith, by linarith, le_rfl, by assumption, hb, by ring⟩
  · exact ⟨le_rfl, by linarith, by linarith, ha, le_of_lt (lt_of_not_ge (by assumption)), by ring⟩

theorem midpoint_error_bound {a b root : ℝ} (ha : a ≤ root) (hb : root ≤ b) :
    |(a + b) / 2 - root| ≤ (b - a) / 2 := by
  rw [abs_le]
  constructor <;> linarith

theorem bisect_contains_zero (f : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 ≤ f b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ x ∈ Set.Icc (bisect f a b).1 (bisect f a b).2, f x = 0 := by
  obtain ⟨hleft, horder, hright, hneg, hpos, _⟩ := bisect_preserves_bracket f hab ha hb
  exact intermediate_value_Icc horder (hf.mono (Set.Icc_subset_Icc hleft hright)) ⟨hneg, hpos⟩

/-- Fixed-point iteration. -/
def iterateFrom {T : Type*} (g : T → T) (initial : T) : ℕ → T
  | 0 => initial
  | n + 1 => g (iterateFrom g initial n)

theorem fixed_point_geometric_error (g : ℝ → ℝ) (initial p k : ℝ)
    (hk : 0 ≤ k) (hp : g p = p) (hcontract : ∀ x, |g x - g p| ≤ k * |x - p|)
    (n : ℕ) :
    |iterateFrom g initial n - p| ≤ k ^ n * |initial - p| := by
  induction n with
  | zero => simp [iterateFrom]
  | succ n ih =>
    calc
      |iterateFrom g initial (n + 1) - p| ≤ k * |iterateFrom g initial n - p| := by
        rw [iterateFrom]
        simpa only [hp] using hcontract (iterateFrom g initial n)
      _ ≤ k * (k ^ n * |initial - p|) := mul_le_mul_of_nonneg_left ih hk
      _ = k ^ (n + 1) * |initial - p| := by rw [pow_succ]; ring

/-- Exercise 2.2.1(d), excluding the pole of the rearranged expression. -/
theorem quartic_fixed_point {x : ℝ} (h : 4 * x ^ 3 + 4 * x - 1 ≠ 0) :
    (3 * x ^ 4 + 2 * x ^ 2 + 3) / (4 * x ^ 3 + 4 * x - 1) = x ↔
      x ^ 4 + 2 * x ^ 2 - x - 3 = 0 := by
  rw [div_eq_iff h]
  constructor <;> intro he <;> nlinarith only [he]

noncomputable def newtonStep (f derivative : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / derivative x

/-- Exact error identity for Newton's method on the square-root equation. -/
theorem newton_square_root_error {x r : ℝ} (hx : x ≠ 0) :
    newtonStep (fun t => t ^ 2 - r ^ 2) (fun t => 2 * t) x - r =
      (x - r) ^ 2 / (2 * x) := by
  unfold newtonStep
  field_simp
  ring

/-- An exact multiple-root model illustrating why the correction uses multiplicity. -/
theorem newton_double_root {x r : ℝ} (hx : x ≠ r) :
    newtonStep (fun t => (t - r) ^ 2) (fun t => 2 * (t - r)) x - r = (x - r) / 2 := by
  have h : x - r ≠ 0 := sub_ne_zero.mpr hx
  unfold newtonStep
  field_simp
  ring

noncomputable def aitken (a b c : ℝ) : ℝ := a - (b - a) ^ 2 / (c - 2 * b + a)

/-- Aitken's Δ² transform removes a nonconstant geometric error exactly. -/
theorem aitken_geometric {p e k : ℝ} (he : e ≠ 0) (hk : k ≠ 1) :
    aitken (p + e) (p + e * k) (p + e * k ^ 2) = p := by
  have hd : p + e * k ^ 2 - 2 * (p + e * k) + (p + e) = e * (k - 1) ^ 2 := by ring
  unfold aitken
  rw [hd]
  have hk' : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  field_simp
  ring

/-- Exercise 2.2.9, before rounding the fourth iterate to the displayed decimal. -/
theorem square_root_three_fourth_iterate :
    iterateFrom (fun x : ℝ => (x + 3 / x) / 2) 1 4 = 18817 / 10864 := by
  norm_num [iterateFrom]

/-- Exercise 2.5.17(b), the first accelerated exponential-series partial sums. -/
theorem aitken_exponential_partial_sums :
    aitken 1 2 (5 / 2) = 3 ∧ aitken 2 (5 / 2) (8 / 3) = 11 / 4 ∧
      aitken (5 / 2) (8 / 3) (65 / 24) = 49 / 18 := by
  norm_num [aitken]

/-- Horner evaluation of a coefficient list in ascending order of powers. -/
def evalCoefficients {R : Type*} [Ring R] (x : R) : List R → R
  | [] => 0
  | a :: tail => a + x * evalCoefficients x tail

/-- Evaluation of the quotient obtained by synthetic division by X - r. -/
def syntheticQuotient {R : Type*} [Ring R] (r x : R) : List R → R
  | [] => 0
  | _ :: tail => evalCoefficients r tail + x * syntheticQuotient r x tail

/-- The exact remainder identity behind polynomial deflation in Section 2.6. -/
theorem synthetic_division_identity {R : Type*} [CommRing R] (r x : R) (coeffs : List R) :
    evalCoefficients x coeffs - evalCoefficients r coeffs =
      (x - r) * syntheticQuotient r x coeffs := by
  induction coeffs with
  | nil => simp [evalCoefficients, syntheticQuotient]
  | cons a tail ih =>
    simp only [evalCoefficients, syntheticQuotient]
    calc
      _ = (x - r) * evalCoefficients r tail +
          x * (evalCoefficients x tail - evalCoefficients r tail) := by ring
      _ = _ := by rw [ih]; ring

end BurdenFaires.Chapter02
