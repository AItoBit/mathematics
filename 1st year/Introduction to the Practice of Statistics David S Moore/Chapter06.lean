import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 6
Moore, McCabe, and Craig, sixth edition. Selected results and examples from
"Introduction to Inference", §§6.1–6.4. Normal probabilities are represented
as measures of sets, and tabulated critical values are inputs.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Moore.Statistics.Chapter06

noncomputable def standardNormal : Measure ℝ := gaussianReal 0 1

noncomputable def zScore (estimate center se : ℝ) : ℝ := (estimate - center) / se

def confidenceInterval (estimate se critical : ℝ) : Set ℝ :=
  Icc (estimate - critical * se) (estimate + critical * se)

theorem mem_confidenceInterval_iff (estimate center se critical : ℝ) (hse : 0 < se) :
    center ∈ confidenceInterval estimate se critical ↔
      |zScore estimate center se| ≤ critical := by
  rw [abs_le, zScore, le_div_iff₀ hse, div_le_iff₀ hse, neg_mul]
  change (_ ≤ center ∧ center ≤ _) ↔ _
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- §6.1. Coverage is a probability over the random estimate, with the center fixed. -/
theorem confidence_coverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (estimate : Ω → ℝ) (center se critical : ℝ)
    (hse : 0 < se) (hm : Measurable (fun ω => zScore (estimate ω) center se))
    (hlaw : P.map (fun ω => zScore (estimate ω) center se) = standardNormal) :
    P {ω | center ∈ confidenceInterval (estimate ω) se critical} =
      standardNormal (Icc (-critical) critical) := by
  have he : {ω | center ∈ confidenceInterval (estimate ω) se critical} =
      (fun ω => zScore (estimate ω) center se) ⁻¹' Icc (-critical) critical := by
    ext ω
    exact (mem_confidenceInterval_iff (estimate ω) center se critical hse).trans abs_le
  rw [he, ← Measure.map_apply hm measurableSet_Icc, hlaw]

noncomputable def marginOfError (σ critical : ℝ) (n : ℕ) : ℝ :=
  critical * σ / Real.sqrt n

/-- §6.1. The smallest positive integer sample size meeting the target,
for positive standard deviation, critical value, and target margin. -/
theorem margin_le_iff_sample_size {σ critical target : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hc : 0 < critical) (ht : 0 < target) (hn : 0 < n) :
    marginOfError σ critical n ≤ target ↔ ⌈(critical * σ / target) ^ 2⌉₊ ≤ n := by
  have hn' : (0 : ℝ) ≤ n := by positivity
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [Nat.ceil_le, marginOfError, div_le_iff₀ hs, ← div_le_iff₀' ht]
  calc
    _ ↔ (critical * σ / target) ^ 2 ≤ Real.sqrt (n : ℝ) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (show 0 ≤ critical * σ / target by positivity),
        abs_of_nonneg hs.le]
    _ ↔ _ := by rw [Real.sq_sqrt hn']

/-- Example 6.4 uses the rounded margin of $2700. -/
theorem debt_interval :
    confidenceInterval 18900 2700 1 = Icc 16200 21600 := by
  norm_num [confidenceInterval]

/-- Example 6.7 uses the tabulated critical value 1.960. -/
theorem debt_sample_size :
    ⌈((196 / 100 : ℝ) * 49000 / 2000) ^ 2⌉₊ = 2306 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    norm_num
  · exact (Nat.add_one_le_ceil_iff (n := 2305)).mpr (by norm_num)

/-- §6.2. Tail probabilities for the standard-normal null law. -/
noncomputable def upperPValue (z : ℝ) : ℝ≥0∞ := standardNormal (Ici z)

noncomputable def twoSidedPValue (z : ℝ) : ℝ≥0∞ :=
  standardNormal {t | |z| ≤ |t|}

theorem upperPValue_antitone : Antitone upperPValue := by
  intro a b h
  exact measure_mono (Ici_subset_Ici.mpr h)

theorem twoSidedPValue_antitone_abs {a b : ℝ} (h : |a| ≤ |b|) :
    twoSidedPValue b ≤ twoSidedPValue a :=
  measure_mono (fun _ ht => h.trans ht)

/-- A strict critical-region cutoff pairs with closed confidence intervals. -/
def rejectsTwoSided (estimate nullMean se critical : ℝ) : Prop :=
  critical < |zScore estimate nullMean se|

theorem reject_iff_outside_interval (estimate nullMean se critical : ℝ) (hse : 0 < se) :
    rejectsTwoSided estimate nullMean se critical ↔
      nullMean ∉ confidenceInterval estimate se critical := by
  rw [mem_confidenceInterval_iff estimate nullMean se critical hse, rejectsTwoSided, not_le]

/-- §6.3. The probability of at least one rejection is bounded by the
sum of the individual rejection probabilities, without independence. -/
theorem multiple_test_union_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (reject : ι → Set Ω) (α : ℝ≥0∞) (h : ∀ i, P (reject i) ≤ α) :
    P (⋃ i, reject i) ≤ (Fintype.card ι : ℝ≥0∞) * α := by
  exact (measure_iUnion_fintype_le P reject).trans
    (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i))

/-- §6.4. Power at an alternative is the probability of the rejection region
under that alternative's sampling law. -/
noncomputable def powerAt {Ω : Type*} [MeasurableSpace Ω] (alternative : Measure Ω)
    (reject : Set Ω) : ℝ := alternative.real reject

theorem power_add_typeII {Ω : Type*} [MeasurableSpace Ω] (alternative : Measure Ω)
    [IsProbabilityMeasure alternative] (reject : Set Ω) (hm : MeasurableSet reject) :
    powerAt alternative reject + alternative.real rejectᶜ = 1 := by
  simpa [powerAt] using measureReal_add_measureReal_compl (μ := alternative) hm

/-- Upper-tailed cutoff expressed on the original scale. -/
noncomputable def upperCutoff (nullMean se critical : ℝ) : ℝ := nullMean + critical * se

theorem upper_reject_iff (estimate nullMean se critical : ℝ) (hse : 0 < se) :
    critical ≤ zScore estimate nullMean se ↔ upperCutoff nullMean se critical ≤ estimate := by
  rw [zScore, le_div_iff₀ hse, upperCutoff]
  constructor <;> intro h <;> linarith

/-- Example 6.29. The rejection threshold and its z-score under the
alternative mean 1, with standard error 2/5. -/
theorem exercise_power_threshold :
    upperCutoff 0 (2 / 5) (1645 / 1000) = 329 / 500 ∧
      zScore (upperCutoff 0 (2 / 5) (1645 / 1000)) 1 (2 / 5) = -171 / 200 := by
  norm_num [upperCutoff, zScore]

/-- A normal estimate with location center and scale se, constructed by
an affine transformation of the standard normal. -/
noncomputable def normalEstimate (center se : ℝ) : Measure ℝ :=
  standardNormal.map (fun z => center + se * z)

theorem normalEstimate_upper_tail (center se cutoff : ℝ) (hse : 0 < se) :
    powerAt (normalEstimate center se) (Ici cutoff) =
      (upperPValue (zScore cutoff center se)).toReal := by
  have hm : Measurable (fun z : ℝ => center + se * z) := by fun_prop
  have he : (fun z : ℝ => center + se * z) ⁻¹' Ici cutoff =
      Ici (zScore cutoff center se) := by
    ext x
    change cutoff ≤ center + se * x ↔ (cutoff - center) / se ≤ x
    rw [div_le_iff₀ hse, mul_comm x se]
    constructor <;> intro h <;> linarith
  rw [powerAt, normalEstimate, Measure.real, Measure.map_apply hm measurableSet_Ici,
    he, upperPValue]

/-- Example 6.29, exact normal tail expression before numerical rounding. -/
theorem exercise_power :
    powerAt (normalEstimate 1 (2 / 5)) (Ici (upperCutoff 0 (2 / 5) (1645 / 1000))) =
      (upperPValue (-171 / 200)).toReal := by
  rw [normalEstimate_upper_tail _ _ _ (by norm_num), exercise_power_threshold.2]

end Moore.Statistics.Chapter06
