import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Moments.Variance

/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Chapter 7: Discrete Probability

Uniform discrete probability, independence, Bernoulli trials, Bayes'
theorem, expectation and variance, with selected examples from Sections
7.1–7.4. The Ramsey lower-bound statement is recorded separately.
-/

section

namespace Rosen.DiscreteMaths.Chapter07

section UniformProbability

variable {α : Type*} [DecidableEq α]

/-- Uniform probability on a finite sample space. Outcomes outside the space
are ignored, so an event can be supplied as any finite set. -/
noncomputable def uniformProbability (space event : Finset α) : ℝ :=
  ((event ∩ space).card : ℝ) / space.card

theorem uniformProbability_of_subset {space event : Finset α} (h : event ⊆ space) :
    uniformProbability space event = (event.card : ℝ) / space.card := by
  rw [uniformProbability, Finset.inter_eq_left.mpr h]

theorem uniformProbability_bounds (space event : Finset α) :
    0 ≤ uniformProbability space event ∧ uniformProbability space event ≤ 1 := by
  unfold uniformProbability
  constructor
  · positivity
  · by_cases hs : space.card = 0
    · simp [hs]
    · have h : 0 < (space.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
      apply (div_le_iff₀ h).2
      rw [one_mul]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right

@[simp] theorem uniformProbability_empty (space : Finset α) :
    uniformProbability space ∅ = 0 := by simp [uniformProbability]

theorem uniformProbability_space (space : Finset α) (hs : space.Nonempty) :
    uniformProbability space space = 1 := by
  have h : (space.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  simp [uniformProbability, h]

/-- Section 7.1, Theorem 1. -/
theorem uniformProbability_complement (space event : Finset α) (hs : space.Nonempty) :
    uniformProbability space (space \ event) = 1 - uniformProbability space event := by
  rw [uniformProbability_of_subset Finset.sdiff_subset, uniformProbability]
  have h : (space.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hc : ((space \ event).card : ℝ) + ((event ∩ space).card : ℝ) = space.card := by
    rw [Finset.inter_comm event space]
    exact_mod_cast (Finset.card_sdiff_add_card_inter space event)
  field_simp
  linarith

/-- Section 7.1, Theorem 2. -/
theorem uniformProbability_union (space a b : Finset α) :
    uniformProbability space (a ∪ b) =
      uniformProbability space a + uniformProbability space b - uniformProbability space (a ∩ b) := by
  unfold uniformProbability
  have hu : (a ∪ b) ∩ space = (a ∩ space) ∪ (b ∩ space) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hi : (a ∩ b) ∩ space = (a ∩ space) ∩ (b ∩ space) := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [hu, hi, ← add_div, ← sub_div]
  congr 1
  have hc :
      (((a ∩ space) ∪ (b ∩ space)).card : ℝ) + (((a ∩ space) ∩ (b ∩ space)).card : ℝ) =
        ((a ∩ space).card : ℝ) + ((b ∩ space).card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter (a ∩ space) (b ∩ space)
  linarith

end UniformProbability

section UniformExamples

/-- Example 1. The balls are labeled, with the first four blue. -/
theorem uniform_blue_ball :
    uniformProbability (Finset.univ : Finset (Fin 9))
      (Finset.univ.filter fun i : Fin 9 => i.val < 4) = 4 / 9 := by
  have hc : ((Finset.univ : Finset (Fin 9)).filter fun i => i.val < 4).card = 4 := by decide
  rw [uniformProbability_of_subset (Finset.subset_univ _), hc, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Example 2. A value in Fin 6 denotes its successor as a printed die face. -/
theorem uniform_two_dice_sum_seven :
    uniformProbability (Finset.univ : Finset (Fin 6 × Fin 6))
      (Finset.univ.filter fun i : Fin 6 × Fin 6 => i.1.val + i.2.val = 5) = 1 / 6 := by
  have hc : ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
      fun i => i.1.val + i.2.val = 5).card = 6 := by decide
  rw [uniformProbability_of_subset (Finset.subset_univ _), hc, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- Example 3, large prize. All four positions must agree with the ticket. -/
theorem uniform_four_digit_jackpot (ticket : Fin 4 → Fin 10) :
    uniformProbability (Finset.univ : Finset (Fin 4 → Fin 10)) {ticket} =
      1 / 10000 := by
  classical
  rw [uniformProbability_of_subset (Finset.subset_univ _), Finset.card_singleton,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- Example 4. The ticket is an unordered six-element subset. -/
theorem uniform_choose_six_lottery (ticket : Finset (Fin 40)) (h : ticket.card = 6) :
    uniformProbability ((Finset.univ : Finset (Fin 40)).powersetCard 6)
      {ticket} = 1 / 3838380 := by
  have ht : {ticket} ⊆ (Finset.univ : Finset (Fin 40)).powersetCard 6 := by
    intro x hx
    have he : x = ticket := Finset.mem_singleton.mp hx
    subst x
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩
  rw [uniformProbability_of_subset ht, Finset.card_singleton, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  have hc : Nat.choose 40 6 = 3838380 := by decide
  rw [hc]
  norm_num

/-- Example 8. A zero occurs precisely when the string is not all ones. -/
theorem uniform_ten_bits_some_zero :
    uniformProbability (Finset.univ : Finset (Fin 10 → Bool))
      (Finset.univ \ ({fun _ => true} : Finset (Fin 10 → Bool))) = 1023 / 1024 := by
  classical
  rw [uniformProbability_complement _ _ Finset.univ_nonempty,
    uniformProbability_of_subset (Finset.subset_univ _),
    Finset.card_singleton, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  norm_num

/-- Example 9. An index represents its successor among the positive integers. -/
theorem uniform_multiple_of_two_or_five :
    uniformProbability (Finset.univ : Finset (Fin 100))
      (Finset.univ.filter fun i : Fin 100 => 2 ∣ i.val + 1 ∨ 5 ∣ i.val + 1) = 3 / 5 := by
  have hc : ((Finset.univ : Finset (Fin 100)).filter fun i =>
    2 ∣ i.val + 1 ∨ 5 ∣ i.val + 1).card = 60 := by decide
  rw [uniformProbability_of_subset (Finset.subset_univ _), hc, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Example 10. The host opens neither the chosen door nor the prize door.
The switch is to the third door, so switching wins exactly when the first
choice was wrong. This does not depend on the host's tie-breaking rule. -/
theorem montyHall_switch_iff (prize chosen opened switched : Fin 3)
    (ho : opened ≠ chosen) (hp : opened ≠ prize)
    (hs₁ : switched ≠ chosen) (hs₂ : switched ≠ opened) :
    switched = prize ↔ prize ≠ chosen := by
  constructor
  · rintro rfl
    exact hs₁
  · intro h
    fin_cases prize <;> fin_cases chosen <;> fin_cases opened <;>
      fin_cases switched <;> simp_all

theorem montyHall_stay_probability (chosen : Fin 3) :
    uniformProbability (Finset.univ : Finset (Fin 3)) {chosen} = 1 / 3 := by
  rw [uniformProbability_of_subset (Finset.subset_univ _),
    Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem montyHall_switch_probability (chosen : Fin 3) :
    uniformProbability (Finset.univ : Finset (Fin 3))
      (Finset.univ \ {chosen}) = 2 / 3 := by
  rw [uniformProbability_complement _ _ Finset.univ_nonempty, montyHall_stay_probability]
  norm_num

end UniformExamples

end Rosen.DiscreteMaths.Chapter07

end

section

open MeasureTheory Function
open scoped BigOperators ENNReal NNReal

namespace Rosen.DiscreteMaths.Chapter07

section ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Section 7.2, Theorem 1: countable additivity on pairwise disjoint events. -/
theorem disjoint_event_probability (μ : Measure Ω) (E : ℕ → Set Ω)
    (hd : Pairwise (Disjoint on E)) (hm : ∀ i, MeasurableSet (E i)) :
    μ (⋃ i, E i) = ∑' i, μ (E i) :=
  measure_iUnion hd hm

/-- The ratio defining conditional probability for a conditioning event of positive mass. -/
noncomputable def conditionalEventRatio (μ : Measure Ω) (E F : Set Ω) : ℝ≥0∞ :=
  μ (E ∩ F) / μ F

theorem conditionalEventRatio_of_independent (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : ProbabilityTheory.IndepSet E F μ) (hpos : μ F ≠ 0) :
    conditionalEventRatio μ E F = μ E := by
  rw [conditionalEventRatio,
    (ProbabilityTheory.indepSet_iff_measure_inter_eq_mul hE hF μ).mp h]
  exact ENNReal.mul_div_cancel_right hpos (measure_ne_top μ F)

/-- For measurable events, independence is the factorization of intersection mass. -/
theorem event_independence_iff (μ : Measure Ω) [IsProbabilityMeasure μ] {E F : Set Ω}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    ProbabilityTheory.IndepSet E F μ ↔ μ (E ∩ F) = μ E * μ F :=
  ProbabilityTheory.indepSet_iff_measure_inter_eq_mul hE hF μ

/-- Mutual independence implies the pairwise intersection identities. -/
theorem mutual_event_independence_implies_pairwise (μ : Measure Ω)
    {ι : Type*} {E : ι → Set Ω} (hm : ∀ i, MeasurableSet (E i))
    (h : ProbabilityTheory.iIndepSet E μ) {i j : ι} (hij : i ≠ j) :
    μ (E i ∩ E j) = μ (E i) * μ (E j) := by
  classical
  simpa [hij] using (ProbabilityTheory.iIndepSet_iff_meas_biInter hm).mp h {i, j}

/-- Section 7.2, Theorem 3: a complement of probability below one leaves a witness. -/
theorem probabilistic_method_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    {good : Set Ω} (h : μ goodᶜ < 1) : good.Nonempty := by
  by_contra! he
  simp [he] at h

/-- A finite family of bad events with total mass below one can all be avoided.
This is the union-bound step of the Ramsey-number argument in Section 7.2. -/
theorem probabilistic_method_avoid_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] (bad : ι → Set Ω)
    (h : ∑ i, μ (bad i) < 1) : ∃ x : Ω, ∀ i, x ∉ bad i := by
  have hb : μ (⋃ i, bad i) < 1 := (measure_iUnion_fintype_le μ bad).trans_lt h
  obtain ⟨x, hx⟩ := probabilistic_method_event μ (good := (⋃ i, bad i)ᶜ) (by simpa using hb)
  exact ⟨x, fun i hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩

end ProbabilityTheory

section BernoulliTrials

/-- A pattern of successful trials is a subset of the trial positions. Its product
weight depends on how many positions were successful. -/
noncomputable def bernoulliPatternWeight (n : ℕ) (p : ℝ) (s : Finset (Fin n)) : ℝ :=
  p ^ s.card * (1 - p) ^ (n - s.card)

/-- Section 7.2, Theorem 2: summing equal product weights over the possible
k-element success sets gives the binomial mass. -/
theorem bernoulli_success_count_weight (n k : ℕ) (p : ℝ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      bernoulliPatternWeight n p s) =
    (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by
  calc
    _ = ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      p ^ k * (1 - p) ^ (n - k) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [bernoulliPatternWeight, (Finset.mem_powersetCard.mp hs).2]
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

/-- The same mass as a normalized Mathlib probability mass function. -/
theorem bernoulli_success_count_pmf (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) (k : Fin (n + 1)) :
    PMF.binomial p hp n k =
      (n.choose k : ℝ≥0∞) * (p : ℝ≥0∞) ^ (k : ℕ) *
        (1 - (p : ℝ≥0∞)) ^ (n - (k : ℕ)) := by
  rw [PMF.binomial_apply]
  simp [mul_comm, mul_left_comm, mul_assoc]

theorem biased_coin_example :
    ((7 : ℕ).choose 4 : ℚ) * (2 / 3) ^ 4 * (1 - 2 / 3) ^ (7 - 4) = 560 / 2187 := by
  norm_num [Nat.choose]

end BernoulliTrials

end Rosen.DiscreteMaths.Chapter07

end

section

namespace Rosen.DiscreteMaths.Chapter07

/-- The finite coloring form of Section 7.2, Theorem 4. This declaration
records the statement; it supplies no proof. The colors are interpreted
only on pairs of distinct vertices. -/
def RamseyLowerBoundStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) →
    ∃ color : Fin n → Fin n → Bool,
      (∀ i j, color i j = color j i) ∧
      ∀ S : Finset (Fin n), S.card = k →
        ¬ ∃ b : Bool, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → color i j = b

end Rosen.DiscreteMaths.Chapter07

end

section

open MeasureTheory Set
open scoped BigOperators

namespace Rosen.DiscreteMaths.Chapter07

section Bayes

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real-valued conditional probability used in Section 7.3.
Its probability interpretation requires a nonzero probability for the condition. -/
noncomputable def conditionalProbability (μ : Measure Ω) (event given : Set Ω) : ℝ :=
  μ.real (event ∩ given) / μ.real given

theorem conditional_mul_probability (μ : Measure Ω) [IsFiniteMeasure μ] (E F : Set Ω) :
    conditionalProbability μ E F * μ.real F = μ.real (E ∩ F) := by
  by_cases hF : μ.real F = 0
  · have hEF : μ.real (E ∩ F) = 0 := measureReal_mono_null inter_subset_right hF
    simp [conditionalProbability, hF, hEF]
  · exact div_mul_cancel₀ _ hF

/-- Total probability for the two cases F and its complement. -/
theorem total_probability_complement (μ : Measure Ω) [IsFiniteMeasure μ] (E F : Set Ω)
    (hF : MeasurableSet F) :
    μ.real E = conditionalProbability μ E F * μ.real F +
      conditionalProbability μ E Fᶜ * μ.real Fᶜ := by
  rw [conditional_mul_probability, conditional_mul_probability]
  simpa only [Set.diff_eq] using
    (measureReal_inter_add_diff₀ (μ := μ) (s := E) hF.nullMeasurableSet).symm

/-- Bayes' theorem with the denominator expanded over the two complementary cases. -/
theorem bayes_theorem (μ : Measure Ω) [IsFiniteMeasure μ] (E F : Set Ω)
    (hF : MeasurableSet F) :
    conditionalProbability μ F E =
      (conditionalProbability μ E F * μ.real F) /
      (conditionalProbability μ E F * μ.real F +
        conditionalProbability μ E Fᶜ * μ.real Fᶜ) := by
  rw [← total_probability_complement μ E F hF, conditional_mul_probability]
  simp only [conditionalProbability, Set.inter_comm]

/-- Total probability for a finite measurable partition of the sample space. -/
theorem total_probability_partition (μ : Measure Ω) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (E : Set Ω) (hE : MeasurableSet E)
    (F : ι → Set Ω) (hF : ∀ i, MeasurableSet (F i))
    (hdisj : Pairwise (fun i j => Disjoint (F i) (F j)))
    (hcover : (⋃ i, F i) = Set.univ) :
    μ.real E = ∑ i, conditionalProbability μ E (F i) * μ.real (F i) := by
  classical
  simp_rw [conditional_mul_probability]
  have heq : (⋃ i, E ∩ F i) = E := by rw [← Set.inter_iUnion, hcover, Set.inter_univ]
  rw [← measureReal_iUnion_fintype (μ := μ)
    (f := fun i => E ∩ F i)
    (fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right)
    (fun i => hE.inter (hF i)), heq]

/-- Generalized Bayes' theorem. For positive prior and evidence probabilities,
this is the ordinary conditional-probability formula from the text. -/
theorem bayes_finite_partition (μ : Measure Ω) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (E : Set Ω) (hE : MeasurableSet E)
    (F : ι → Set Ω) (hF : ∀ i, MeasurableSet (F i))
    (hdisj : Pairwise (fun i j => Disjoint (F i) (F j)))
    (hcover : (⋃ i, F i) = Set.univ) (j : ι) :
    conditionalProbability μ (F j) E =
      (conditionalProbability μ E (F j) * μ.real (F j)) /
      (∑ i, conditionalProbability μ E (F i) * μ.real (F i)) := by
  rw [← total_probability_partition μ E hE F hF hdisj hcover, conditional_mul_probability]
  simp only [conditionalProbability, Set.inter_comm]

/-- The elementary two-case numerical expression for the posterior. -/
def bayesPosterior (prior likelihood otherLikelihood : ℚ) : ℚ :=
  likelihood * prior / (likelihood * prior + otherLikelihood * (1 - prior))

theorem red_ball_first_box_example :
    bayesPosterior (1 / 2) (7 / 9) (3 / 7) = 49 / 76 := by
  norm_num [bayesPosterior]

theorem diagnostic_positive_example :
    bayesPosterior (1 / 100000) (99 / 100) (5 / 1000) = 22 / 11133 := by
  norm_num [bayesPosterior]

theorem diagnostic_negative_example :
    bayesPosterior (99999 / 100000) (995 / 1000) (1 / 100) =
      19899801 / 19899803 := by
  norm_num [bayesPosterior]

theorem spam_single_word_example :
    bayesPosterior (1 / 2) (250 / 2000) (5 / 1000) = 25 / 26 ∧
      9 / 10 < bayesPosterior (1 / 2) (250 / 2000) (5 / 1000) := by
  norm_num [bayesPosterior]

theorem spam_two_word_example :
    bayesPosterior (1 / 2) ((400 / 2000) * (200 / 2000)) ((60 / 1000) * (25 / 1000)) =
      40 / 43 ∧
    9 / 10 <
      bayesPosterior (1 / 2) ((400 / 2000) * (200 / 2000)) ((60 / 1000) * (25 / 1000)) := by
  norm_num [bayesPosterior]

end Bayes

end Rosen.DiscreteMaths.Chapter07

end

section

open scoped BigOperators ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Rosen.DiscreteMaths.Chapter07

section Moments

variable {Ω : Type*} [Fintype Ω]

/-- A probability mass function given by nonnegative real weights on a finite type. -/
structure FiniteMass (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonnegative : ∀ s, 0 ≤ weight s
  normalized : ∑ s, weight s = 1

noncomputable def FiniteMass.expectation (p : FiniteMass Ω) (X : Ω → ℝ) : ℝ :=
  ∑ s, p.weight s * X s

noncomputable def FiniteMass.variance (p : FiniteMass Ω) (X : Ω → ℝ) : ℝ :=
  p.expectation fun s => (X s - p.expectation X) ^ 2

/-- Theorem 1: group the contributions by the values of the random variable. -/
theorem FiniteMass.expectation_by_values (p : FiniteMass Ω) (X : Ω → ℝ) :
    p.expectation X =
      ∑ r ∈ Finset.univ.image X, (∑ s ∈ Finset.univ.filter (fun s => X s = r), p.weight s) * r := by
  classical
  unfold expectation
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (fun s hs => Finset.mem_image_of_mem X hs)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_filter.mp hs).2]

/-- Theorem 3(i): linearity for sums of finitely many random variables. -/
theorem FiniteMass.expectation_sum (p : FiniteMass Ω) {ι : Type*} (t : Finset ι)
    (X : ι → Ω → ℝ) :
    p.expectation (fun s => ∑ i ∈ t, X i s) = ∑ i ∈ t, p.expectation (X i) := by
  simp only [expectation, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Theorem 2: expected number of successes of trials with the same marginal
success probability. Linearity proves this even without independence. -/
theorem FiniteMass.expected_successes (p : FiniteMass Ω) {ι : Type*} (t : Finset ι)
    (success : ι → Ω → Bool) (q : ℝ)
    (hq : ∀ i ∈ t, p.expectation (fun s => if success i s then 1 else 0) = q) :
    p.expectation (fun s => ∑ i ∈ t, if success i s then 1 else 0) = (t.card : ℝ) * q := by
  rw [expectation_sum]
  rw [Finset.sum_congr rfl hq]
  simp

/-- Theorem 3(ii): expectation commutes with affine transformations. -/
theorem FiniteMass.expectation_affine (p : FiniteMass Ω) (X : Ω → ℝ) (a b : ℝ) :
    p.expectation (fun s => a * X s + b) = a * p.expectation X + b := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]
  simp_rw [show ∀ c x : ℝ, c * (a * x) = a * (c * x) from fun c x => by ring]
  rw [← Finset.mul_sum, ← Finset.sum_mul, p.normalized, one_mul]

/-- Theorem 6: variance is the second moment minus the squared first moment. -/
theorem FiniteMass.variance_second_moment (p : FiniteMass Ω) (X : Ω → ℝ) :
    p.variance X = p.expectation (fun s => X s ^ 2) - (p.expectation X) ^ 2 := by
  let m := p.expectation X
  have h : p.variance X =
      (∑ s, p.weight s * X s ^ 2) - 2 * m * (∑ s, p.weight s * X s) +
        (∑ s, p.weight s) * m ^ 2 := by
    calc
      _ = ∑ s, (p.weight s * X s ^ 2 - (2 * m) * (p.weight s * X s) +
          p.weight s * m ^ 2) := by
        apply Finset.sum_congr rfl
        intro s _
        change p.weight s * (X s - m) ^ 2 = _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_mul]
  rw [h, p.normalized]
  change _ = (∑ s, p.weight s * X s ^ 2) - m ^ 2
  change (∑ s, p.weight s * X s ^ 2) - 2 * m * m + 1 * m ^ 2 = _
  ring

/-- Theorem 8: the two-sided Chebyshev bound for the mass of the deviation event. -/
theorem FiniteMass.chebyshev_deviation (p : FiniteMass Ω) (X : Ω → ℝ)
    (r : ℝ) (hr : 0 < r) :
    (∑ s ∈ Finset.univ.filter (fun s => r ≤ |X s - p.expectation X|), p.weight s) ≤
      p.variance X / r ^ 2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ s ∈ Finset.univ.filter (fun s => r ≤ |X s - p.expectation X|),
        p.weight s * (X s - p.expectation X) ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      have hh := (Finset.mem_filter.mp hs).2
      apply mul_le_mul_of_nonneg_left _ (p.nonnegative s)
      rw [← sq_abs (X s - p.expectation X)]
      exact sq_le_sq' (by linarith [abs_nonneg (X s - p.expectation X)]) hh
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro s hs ht
      exact mul_nonneg (p.nonnegative s) (sq_nonneg _)

end Moments

/-- Theorem 4: a geometric law with success parameter p has mean 1/p.
Index n represents the `n + 1`st trial and has weight `p * (1 - p)^n`. -/
theorem geometric_waiting_mean (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) :
    (∑' n : ℕ, ((n : ℝ) + 1) * (p * (1 - p) ^ n)) = 1 / p := by
  have hn : ‖(1 - p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp₁)]
    linarith
  calc
    _ = p * ∑' n : ℕ, ((n + 1).choose 1 : ℝ) * (1 - p) ^ n := by
      rw [← tsum_mul_left]
      congr 1
      funext n
      rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
      ring
    _ = 1 / p := by
      rw [tsum_choose_mul_geometric_of_norm_lt_one 1 hn]
      have h : (1 - (1 - p) : ℝ) = p := by ring
      rw [h]
      field_simp

section IndependentMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Theorem 5, in Mathlib's measure-theoretic formulation. -/
theorem independent_expectation_mul {X Y : Ω → ℝ} (h : X ⟂ᵢ[μ] Y)
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) :
    μ[X * Y] = μ[X] * μ[Y] :=
  h.integral_mul_eq_mul_integral hX hY

/-- Theorem 7: Bienaymé's formula for independent square-integrable variables. -/
theorem independent_variance_add {X Y : Ω → ℝ} (h : X ⟂ᵢ[μ] Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance (X + Y) μ = variance X μ + variance Y μ :=
  h.variance_add hX hY

/-- The finite-family clause of Theorem 7 requires only pairwise independence. -/
theorem pairwise_independent_variance_sum {ι : Type*} {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (h : Set.Pairwise ↑s fun i j => X i ⟂ᵢ[μ] X j) :
    variance (∑ i ∈ s, X i) μ = ∑ i ∈ s, variance (X i) μ :=
  IndepFun.variance_sum hX h

end IndependentMoments

end Rosen.DiscreteMaths.Chapter07

end

section

namespace Rosen.DiscreteMaths.Chapter07

section MomentExamples

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- A success indicator has variance `q(1 - q)`, where `q` is its mean. -/
theorem FiniteMass.bernoulli_indicator_variance (p : FiniteMass Ω) (success : Ω → Bool)
    (q : ℝ) (hq : p.expectation (fun s => if success s then 1 else 0) = q) :
    p.variance (fun s => if success s then 1 else 0) = q * (1 - q) := by
  have hsq : (fun s => ((if success s then 1 else 0 : ℝ) ^ 2)) =
      (fun s => if success s then 1 else 0 : Ω → ℝ) := by
    funext s
    cases success s <;> norm_num
  rw [p.variance_second_moment, hsq, hq]
  ring

/-- The series defining the expected waiting time is summable. -/
theorem geometric_waiting_summable (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * (p * (1 - p) ^ n)) := by
  have hn : ‖(1 - p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp₁)]
    linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).summable.mul_left p
  convert h using 1
  funext n
  rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  ring

end MomentExamples

end Rosen.DiscreteMaths.Chapter07

end

section

namespace Rosen.DiscreteMaths.Chapter07

/-- Each of the six faces of the die has mass one sixth. -/
noncomputable def fairDieMass : FiniteMass (Fin 6) where
  weight _ := 1 / 6
  nonnegative _ := by norm_num
  normalized := by norm_num

/-- The indexing of faces starts at zero, while their printed values start at one. -/
theorem fair_die_expectation :
    fairDieMass.expectation (fun i => (i.val : ℝ) + 1) = 7 / 2 := by
  norm_num [fairDieMass, FiniteMass.expectation, Fin.sum_univ_succ]

theorem fair_die_variance :
    fairDieMass.variance (fun i => (i.val : ℝ) + 1) = 35 / 12 := by
  rw [fairDieMass.variance_second_moment, fair_die_expectation]
  norm_num [fairDieMass, FiniteMass.expectation, Fin.sum_univ_succ]

end Rosen.DiscreteMaths.Chapter07

end
