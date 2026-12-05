import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 1
Moore, McCabe, and Craig, sixth edition. Selected definitions and examples
from §§1.1–1.3, with exact rational arithmetic for finite datasets.
-/

namespace Moore.Statistics.Chapter01

section Displays

/-- A category's frequency in a list, including repeated observations. -/
def frequency {α : Type*} [DecidableEq α] (category : α) (xs : List α) : ℕ :=
  (xs.filter (· == category)).length

/-- A histogram class with inclusive lower and exclusive upper endpoint. -/
def binCount (lo hi : ℚ) (xs : List ℚ) : ℕ :=
  (xs.filter fun x => decide (lo ≤ x ∧ x < hi)).length

theorem binCount_split (xs : List ℚ) {lo mid hi : ℚ} (hl : lo ≤ mid) (hu : mid ≤ hi) :
    binCount lo hi xs = binCount lo mid xs + binCount mid hi xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [binCount] at ih
    by_cases h₁ : lo ≤ x <;> by_cases h₂ : mid ≤ x <;> by_cases h₃ : x < hi
    all_goals
      have h₄ : x < mid ↔ ¬ mid ≤ x := lt_iff_not_ge
      first
      | exact False.elim (h₁ (hl.trans h₂))
      | exact False.elim (h₃ ((lt_of_not_ge h₂).trans_le hu))
      | (simp [binCount, h₁, h₂, h₃, h₄]; omega)

def stemLeaf (x : ℕ) : ℕ × ℕ := (x / 10, x % 10)

theorem stemLeaf_reconstruct (x : ℕ) :
    10 * (stemLeaf x).1 + (stemLeaf x).2 = x ∧ (stemLeaf x).2 < 10 := by
  simp only [stemLeaf]
  omega

end Displays

section NumericalSummaries

def mean (xs : List ℚ) : Option ℚ :=
  if xs.isEmpty then none else some (xs.sum / xs.length)

private def orderedMedian (xs : List ℚ) : Option ℚ := do
  let lo ← xs[(xs.length - 1) / 2]?
  let hi ← xs[xs.length / 2]?
  pure ((lo + hi) / 2)

private def insertOrdered (x : ℚ) : List ℚ → List ℚ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertOrdered x ys

private def sortObservations (xs : List ℚ) : List ℚ :=
  xs.foldr insertOrdered []

def median (xs : List ℚ) : Option ℚ :=
  orderedMedian (sortObservations xs)

/-- The five-number summary in ascending order. -/
structure FiveNumber where
  minimum : ℚ
  q1 : ℚ
  median : ℚ
  q3 : ℚ
  maximum : ℚ
  deriving DecidableEq, Repr

/-- For odd sample sizes the center observation is excluded from both halves.
An empty or singleton sample has no five-number summary under this rule. -/
def fiveNumber (xs : List ℚ) : Option FiveNumber := do
  let ys := sortObservations xs
  let half := ys.length / 2
  let lo ← ys.head?
  let q1 ← orderedMedian (ys.take half)
  let m ← orderedMedian ys
  let q3 ← orderedMedian (ys.drop (ys.length - half))
  let hi ← ys.getLast?
  pure ⟨lo, q1, m, q3, hi⟩

def interquartileRange (q1 q3 : ℚ) : ℚ := q3 - q1

def fences (q1 q3 : ℚ) : ℚ × ℚ :=
  let margin := (3 / 2 : ℚ) * interquartileRange q1 q3
  (q1 - margin, q3 + margin)

def IsPotentialOutlier (q1 q3 x : ℚ) : Prop :=
  x < (fences q1 q3).1 ∨ (fences q1 q3).2 < x

theorem quartile_interval_inside_fences {q1 q3 x : ℚ}
    (hl : q1 ≤ x) (hu : x ≤ q3) : ¬ IsPotentialOutlier q1 q3 x := by
  unfold IsPotentialOutlier fences interquartileRange
  push Not
  constructor <;> linarith

/-- Example 1.16, gasoline-powered two-seaters. -/
theorem twoSeater_summary :
    fiveNumber [13, 15, 16, 16, 17, 19, 20, 22, 23, 23, 23, 24, 25, 25, 26, 28, 28, 28, 29, 32] =
      some ⟨13, 18, 23, 27, 32⟩ := by decide +kernel

/-- Example 1.16, minicompacts. Repeated values are retained. -/
theorem minicompact_summary :
    fiveNumber [19, 22, 23, 23, 23, 26, 26, 27, 28, 29, 29, 31, 32] =
      some ⟨19, 23, 26, 29, 32⟩ := by decide +kernel

/-- Example 1.18, service call durations in seconds. -/
theorem service_call_fences :
    fences (109 / 2) 200 = (-655 / 4, 1673 / 4) := by
  norm_num [fences, interquartileRange]

/-- Sample variance uses Bessel's correction and takes at least two observations. -/
def sampleVariance (xs : List ℚ) : Option ℚ := do
  if xs.length < 2 then none else
    let m ← mean xs
    pure ((xs.map fun x => (x - m)^2).sum / (xs.length - 1 : ℚ))

noncomputable def sampleStdDev (xs : List ℚ) : Option ℝ :=
  (sampleVariance xs).map fun v => Real.sqrt v

private def metabolicRates : List ℚ := [1792, 1666, 1362, 1614, 1460, 1867, 1439]

/-- Example 1.19, in calories and calories squared respectively. -/
theorem metabolic_summary :
    mean metabolicRates = some 1600 ∧
    sampleVariance metabolicRates = some (107435 / 3) := by decide +kernel

theorem metabolic_standard_deviation :
    sampleStdDev metabolicRates = some (Real.sqrt ((107435 : ℝ) / 3)) := by
  rw [sampleStdDev, metabolic_summary.2]
  norm_num

end NumericalSummaries

section Standardizing

def zScore (μ σ x : ℚ) : ℚ := (x - μ) / σ

theorem zScore_inverse (μ σ x : ℚ) (hσ : σ ≠ 0) :
    μ + σ * zScore μ σ x = x := by
  rw [zScore, mul_div_cancel₀ _ hσ]
  ring

theorem zScore_mono {μ σ : ℚ} (hσ : 0 < σ) : StrictMono (zScore μ σ) := by
  intro x y hxy
  exact div_lt_div_of_pos_right (sub_lt_sub_right hxy μ) hσ

/-- Standardization maps a symmetric k-standard-deviation interval to [−k,k]. -/
theorem zScore_interval {μ σ x k : ℚ} (hσ : 0 < σ) :
    μ - k * σ ≤ x ∧ x ≤ μ + k * σ ↔ -k ≤ zScore μ σ x ∧ zScore μ σ x ≤ k := by
  rw [zScore, le_div_iff₀ hσ, div_le_iff₀ hσ, neg_mul]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Example 1.25, interval endpoints in inches. -/
theorem height_two_sigma :
    ((129 / 2 : ℚ) - 2 * (5 / 2), (129 / 2 : ℚ) + 2 * (5 / 2)) =
      ((119 / 2 : ℚ), 139 / 2) := by norm_num

/-- Example 1.26, exact z-scores for heights 68 and 60 inches. -/
theorem height_zScores :
    zScore (129 / 2) (5 / 2) 68 = 7 / 5 ∧
      zScore (129 / 2) (5 / 2) 60 = -9 / 5 := by
  norm_num [zScore]

open scoped NNReal

open MeasureTheory ProbabilityTheory in
/-- Standardizing a normal distribution with positive scale produces N(0,1).
Mathlib's second Gaussian parameter is the variance. -/
theorem gaussian_standardization (μ : ℝ) (σ : ℝ≥0) (hσ : σ ≠ 0) :
    (gaussianReal μ (σ ^ 2)).map (fun x => (x - μ) / (σ : ℝ)) = gaussianReal 0 1 := by
  have hs : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  calc
    _ = ((gaussianReal μ (σ ^ 2)).map (fun x => x - μ)).map
        (fun x => x * (σ : ℝ)⁻¹) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
          rfl
    _ = _ := by
      rw [gaussianReal_map_sub_const, gaussianReal_map_mul_const, sub_self, mul_zero]
      congr 1
      apply NNReal.eq
      push_cast
      field_simp

end Standardizing
end Moore.Statistics.Chapter01
