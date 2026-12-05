import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Apostol, Calculus II, Chapter 13: set functions and elementary probability

The event identities use Mathlib probability measures and measurable events.
Bernoulli outcomes are represented by finite sets of successful trial indices.
-/

namespace Apostol.Chapter13.ElementaryProbability

open MeasureTheory ProbabilityTheory Set

section Events

variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω}

/-- The real-valued two-event inclusion-exclusion formula. -/
theorem prob_union_eq (hB : MeasurableSet B) :
    μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B) :=
  eq_sub_of_add_eq (measureReal_union_add_inter hB)

/-- The complement of a measurable event has probability one minus its probability. -/
theorem prob_compl_eq (hA : MeasurableSet A) : μ.real Aᶜ = 1 - μ.real A := by
  rw [measureReal_compl hA, probReal_univ]

/-- The multiplication rule for conditional probability (§13.12). -/
theorem conditional_product (hB : MeasurableSet B) :
    μ[A | B] * μ B = μ (A ∩ B) := by
  rw [cond_mul_eq_inter hB A μ, inter_comm]

/-- Total probability for an event and its complement. -/
theorem total_probability_two_cases (hB : MeasurableSet B) :
    μ[A | B] * μ B + μ[A | Bᶜ] * μ Bᶜ = μ A :=
  cond_add_cond_compl_eq hB μ

/-- Bayes' rule for measurable events of positive probability. -/
theorem bayes_rule (hA : MeasurableSet A) (hB : MeasurableSet B)
    (_hApos : 0 < μ A) (_hBpos : 0 < μ B) :
    μ[A | B] = μ[B | A] * μ A / μ B := by
  rw [cond_eq_inv_mul_cond_mul hB hA μ, div_eq_mul_inv]
  ac_rfl

/-- Independence means that conditioning on a positive-probability event
leaves the other event's probability unchanged (§13.13). -/
theorem independent_iff_conditional_eq (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hpos : 0 < μ B) : IndepSet A B μ ↔ μ[A | B] = μ A := by
  rw [indepSet_iff_measure_inter_eq_mul hA hB μ, ← conditional_product μ hB]
  constructor
  · intro he
    exact (ENNReal.mul_right_inj hpos.ne' (measure_ne_top μ B)).mp (by simpa only [mul_comm] using he)
  · intro he
    rw [he]

end Events

/-- Bernoulli's formula (Theorem 13.3). Each outcome is the set of indices
where a success occurred. Its product weight is the success weight raised
to the number of successes times the failure weight raised to the number
of failures. Summing over the outcomes with exactly `k` successes gives
the binomial coefficient. The identity also holds when `k > n`. -/
theorem bernoulli_exact_successes (n k : ℕ) (p : ℝ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      p ^ s.card * (1 - p) ^ (n - s.card)) =
      (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by
  calc
    _ = ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        p ^ k * (1 - p) ^ (n - k) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [(Finset.mem_powersetCard.mp hs).2]
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

end Apostol.Chapter13.ElementaryProbability
