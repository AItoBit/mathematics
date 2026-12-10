import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace HillierLieberman.Chapter15

/-- A statewise upper bound on attainable reward bounds any fixed action's
expected payoff. With the statewise maxima, this gives the perfect-information bound. -/
theorem perfect_information_bound {S A : Type*} [Fintype S]
    (prior : S → ℚ) (reward : A → S → ℚ) (best : S → ℚ)
    (hp : ∀ s, 0 ≤ prior s) (hb : ∀ a s, reward a s ≤ best s) (a : A) :
    (∑ s, prior s * reward a s) ≤ ∑ s, prior s * best s :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hb a s) (hp s)

/-- Bayes' rule for two possible states. The likelihoods are for a fixed finding. -/
def findingProbability (p oilLikelihood dryLikelihood : ℚ) : ℚ :=
  p * oilLikelihood + (1 - p) * dryLikelihood

def posteriorOil (p oilLikelihood dryLikelihood : ℚ) : ℚ :=
  (p * oilLikelihood) / findingProbability p oilLikelihood dryLikelihood

theorem seismic_posteriors :
    findingProbability (1 / 4) (2 / 5) (4 / 5) = 7 / 10 ∧
    findingProbability (1 / 4) (3 / 5) (1 / 5) = 3 / 10 ∧
    posteriorOil (1 / 4) (2 / 5) (4 / 5) = 1 / 7 ∧
    posteriorOil (1 / 4) (3 / 5) (1 / 5) = 1 / 2 := by
  norm_num [findingProbability, posteriorOil]

/-- Payoffs are in thousands of dollars. -/
def drillValue (p : ℚ) : ℚ := p * 700 + (1 - p) * (-100)

theorem drill_threshold (p : ℚ) : 90 ≤ drillValue p ↔ 19 / 80 ≤ p := by
  unfold drillValue
  constructor <;> intro h <;> linarith

theorem prior_decision :
    drillValue (1 / 4) = 100 ∧ (90 : ℚ) < 100 := by
  norm_num [drillValue]

theorem seismic_branch_decisions :
    drillValue (posteriorOil (1 / 4) (2 / 5) (4 / 5)) < 90 ∧
    drillValue (posteriorOil (1 / 4) (3 / 5) (1 / 5)) = 300 ∧ (90 : ℚ) < 300 := by
  norm_num [drillValue, posteriorOil, findingProbability]

/-- The payoff of a deterministic follow-up policy for a given finding.
The likelihood is incorporated into each state's joint contribution. -/
def branchValue (drill : Bool) (p oilLikelihood dryLikelihood : ℚ) : ℚ :=
  p * oilLikelihood * (if drill then 700 else 90) +
    (1 - p) * dryLikelihood * (if drill then -100 else 90)

/-- Payoff of the survey policy, already net of the 30-thousand-dollar survey fee. -/
def surveyValue (drillUnfavorable drillFavorable : Bool) (p : ℚ) : ℚ :=
  branchValue drillUnfavorable p (2 / 5) (4 / 5) +
    branchValue drillFavorable p (3 / 5) (1 / 5) - 30

theorem survey_optimum_at_prior :
    surveyValue false true (1 / 4) = 123 ∧
    ∀ u f : Bool, surveyValue u f (1 / 4) ≤ 123 := by
  refine ⟨by norm_num [surveyValue, branchValue], ?_⟩
  intro u f
  cases u <;> cases f <;> norm_num [surveyValue, branchValue]

def perfectValue (p : ℚ) : ℚ := p * 700 + (1 - p) * 90

theorem goferbroke_information_values :
    perfectValue (1 / 4) = 485 / 2 ∧
    perfectValue (1 / 4) - drillValue (1 / 4) = 285 / 2 ∧
    surveyValue false true (1 / 4) + 30 - drillValue (1 / 4) = 53 ∧
    surveyValue false true (1 / 4) - drillValue (1 / 4) = 23 := by
  norm_num [perfectValue, drillValue, surveyValue, branchValue]

/-- Selling without a survey is optimal in the lower prior-probability region. -/
theorem sell_region (p : ℚ) (h : p ≤ 17 / 101) :
    drillValue p ≤ 90 ∧ ∀ u f, surveyValue u f p ≤ 90 := by
  refine ⟨by unfold drillValue; linarith, ?_⟩
  intro u f
  cases u <;> cases f <;> norm_num [surveyValue, branchValue] <;> linarith

/-- The conditional survey policy is optimal in the middle region. -/
theorem survey_region (p : ℚ) (hl : 17 / 101 ≤ p) (hu : p ≤ 61 / 198) :
    90 ≤ surveyValue false true p ∧ drillValue p ≤ surveyValue false true p ∧
    ∀ u f, surveyValue u f p ≤ surveyValue false true p := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [surveyValue, branchValue]
    linarith
  · norm_num [surveyValue, branchValue, drillValue]
    linarith
  · intro u f
    cases u <;> cases f <;> norm_num [surveyValue, branchValue] <;> linarith

/-- Drilling without a survey is optimal in the upper region. -/
theorem drill_region (p : ℚ) (h : 61 / 198 ≤ p) :
    90 ≤ drillValue p ∧ ∀ u f, surveyValue u f p ≤ drillValue p := by
  refine ⟨by unfold drillValue; linarith, ?_⟩
  intro u f
  cases u <;> cases f <;> norm_num [surveyValue, branchValue, drillValue] <;> linarith

/-- Utility of drilling without a survey, using the displayed Table 15.7 values. -/
def priorDrillUtility : ℚ := (1 / 4) * 1 + (3 / 4) * (5 / 100)

/-- Utility of selling without a survey, using the table's rounded decimal. -/
def priorSellUtility : ℚ := 333 / 1000

/-- The survey fee is already reflected in the monetary outcomes used for utility. -/
def surveyUtility (drillUnfavorable drillFavorable : Bool) : ℚ :=
  (7 / 10) * (if drillUnfavorable then (1 / 7) * (97 / 100) else 3 / 10) +
    (3 / 10) * (if drillFavorable then (1 / 2) * (97 / 100) else 3 / 10)

theorem utility_policy_optimum :
    priorDrillUtility = 2875 / 10000 ∧
    priorDrillUtility < priorSellUtility ∧
    surveyUtility false true = 3555 / 10000 ∧
    priorSellUtility < surveyUtility false true ∧
    ∀ u f : Bool, surveyUtility u f ≤ surveyUtility false true := by
  refine ⟨by norm_num [priorDrillUtility], by norm_num [priorDrillUtility, priorSellUtility],
    by norm_num [surveyUtility], by norm_num [priorSellUtility, surveyUtility], ?_⟩
  intro u f
  cases u <;> cases f <;> norm_num [surveyUtility]

end HillierLieberman.Chapter15
