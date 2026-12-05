import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Preliminaries

Moore, McCabe, and Craig, sixth edition, "To Students: What Is Statistics?",
p. xxv, "Understanding from Data". The source reports low-birth-weight
percentages of 7.8% for all US births and 13.4% for Black infants. The
figures are historical inputs from the text, represented as exact rationals.
-/

namespace Moore.Statistics.Chapter00

/-- The threshold is strict. The input unit is grams. -/
def LowBirthWeight (grams : ℕ) : Prop := grams < 2500

theorem threshold_examples :
    LowBirthWeight 2499 ∧ ¬ LowBirthWeight 2500 ∧ ¬ LowBirthWeight 3400 := by
  unfold LowBirthWeight
  decide

def reportedOverallRate : ℚ := 78 / 1000

def reportedSubgroupRate : ℚ := 134 / 1000

theorem reported_rates_in_unit_interval :
    0 < reportedOverallRate ∧ reportedOverallRate < reportedSubgroupRate ∧
      reportedSubgroupRate < 1 := by
  norm_num [reportedOverallRate, reportedSubgroupRate]

theorem reported_difference_percentage_points :
    100 * (reportedSubgroupRate - reportedOverallRate) = (56 : ℚ) / 10 := by
  norm_num [reportedSubgroupRate, reportedOverallRate]

theorem reported_rate_ratio :
    reportedSubgroupRate / reportedOverallRate = (67 : ℚ) / 39 := by
  norm_num [reportedSubgroupRate, reportedOverallRate]

/-- A count summary carries its own denominator. -/
structure CountSummary where
  total : ℕ
  cases : ℕ
  cases_le_total : cases ≤ total

namespace CountSummary

/-- The rate is undefined for an empty group. -/
def rate (s : CountSummary) : Option ℚ :=
  if s.total = 0 then none else some ((s.cases : ℚ) / s.total)

/-- Combine counts from disjoint groups. -/
def pool (a b : CountSummary) : CountSummary :=
  ⟨a.total + b.total, a.cases + b.cases, Nat.add_le_add a.cases_le_total b.cases_le_total⟩

theorem rate_bounds (s : CountSummary) {r : ℚ} (h : s.rate = some r) :
    0 ≤ r ∧ r ≤ 1 := by
  by_cases hz : s.total = 0
  · simp [rate, hz] at h
  · have ht : 0 < (s.total : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hc : (s.cases : ℚ) ≤ s.total := by exact_mod_cast s.cases_le_total
    simp only [rate, if_neg hz, Option.some.injEq] at h
    rw [← h]
    exact ⟨div_nonneg (by positivity) ht.le, (div_le_one ht).mpr hc⟩

/-- Pooling nonempty groups weights each rate by its denominator. -/
theorem pooled_rate_weighted (a b : CountSummary) (ha : a.total ≠ 0) (hb : b.total ≠ 0) :
    (a.pool b).rate = some
      (((a.total : ℚ) * ((a.cases : ℚ) / a.total) +
        (b.total : ℚ) * ((b.cases : ℚ) / b.total)) / ((a.total : ℚ) + b.total)) := by
  have ha' : (a.total : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b.total : ℚ) ≠ 0 := by exact_mod_cast hb
  simp [pool, rate, ha, mul_div_cancel₀, ha', hb']

end CountSummary
end Moore.Statistics.Chapter00
