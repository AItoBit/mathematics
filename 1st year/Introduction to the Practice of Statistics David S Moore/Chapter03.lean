import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 3
Moore, McCabe, and Craig, sixth edition. Selected finite models of
experimental design, sampling, inference, and the chapter's ethics criteria.
-/

namespace Moore.Statistics.Chapter03

open scoped BigOperators

section Experiments

/-- A treatment combines a level of each of two experimental factors. -/
abbrev factorialTreatments (levelsA levelsB : ℕ) := Fin levelsA × Fin levelsB

theorem factorial_treatment_count (a b : ℕ) :
    Fintype.card (factorialTreatments a b) = a * b := by
  simp [factorialTreatments]

/-- Select the treated members of a fixed experimental group. Units outside
the selected set, but in the experimental group, receive the control. -/
def allocations {U : Type*} (units : Finset U) (treated : ℕ) : Finset (Finset U) :=
  units.powersetCard treated

theorem allocation_count {U : Type*} (units : Finset U) (treated : ℕ) :
    (allocations units treated).card = units.card.choose treated :=
  Finset.card_powersetCard _ _

theorem control_count {U : Type*} [DecidableEq U] {units treated : Finset U} {k : ℕ}
    (h : treated ∈ allocations units k) :
    (units \ treated).card = units.card - k := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp h
  rw [Finset.card_sdiff_of_subset hsub, hcard]

/-- A matched pair has two positions. The assignment selects exactly one
position for treatment, leaving the other as control. -/
def pairTreatment (chosen position : Bool) : Bool := position == chosen

theorem matched_pair_assigns_both (chosen : Bool) :
    pairTreatment chosen chosen = true ∧ pairTreatment chosen (!chosen) = false := by
  cases chosen <;> decide

/-- A common additive pair effect cancels in the within-pair contrast.
This cancellation is conditional on the shared additive model. -/
theorem matched_pair_shared_effect_cancels (block treated control : ℚ) :
    (block + treated) - (block + control) = treated - control := by ring

end Experiments

section Sampling

variable {U : Type*} [DecidableEq U]

/-- The support of an SRS without replacement. All members of this finset
have equal probability under the uniform design. -/
def samples (population : Finset U) (n : ℕ) : Finset (Finset U) :=
  population.powersetCard n

omit [DecidableEq U] in
theorem sample_count (population : Finset U) (n : ℕ) :
    (samples population n).card = population.card.choose n :=
  Finset.card_powersetCard _ _

def inclusionSamples (population : Finset U) (n : ℕ) (u : U) : Finset (Finset U) :=
  (samples population n).filter fun s => u ∈ s

/-- Samples of size k+1 containing u are in bijection with size k samples
from the population with u removed. -/
theorem inclusion_count (population : Finset U) (u : U) (hu : u ∈ population) (k : ℕ) :
    (inclusionSamples population (k + 1) u).card = (population.card - 1).choose k := by
  rw [← Finset.card_erase_of_mem hu, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun s _ => s.erase u) (fun s _ => insert u s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs', hm⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hs'
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase u hsub, by rw [Finset.card_erase_of_mem hm, hc, Nat.add_sub_cancel]⟩
  · intro s hs
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hs
    have hnot : u ∉ s := fun hm => Finset.notMem_erase u population (hsub hm)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · exact Finset.insert_subset_iff.mpr ⟨hu, hsub.trans (Finset.erase_subset _ _)⟩
    · rw [Finset.card_insert_of_notMem hnot, hc]
  · intro s hs
    exact Finset.insert_erase ((Finset.mem_filter.mp hs).2)
  · intro s hs
    have hsub := (Finset.mem_powersetCard.mp hs).1
    exact Finset.erase_insert (fun hm => Finset.notMem_erase u population (hsub hm))

/-- Under the uniform SRS design, each unit has inclusion probability n/N. -/
theorem inclusion_probability (population : Finset U) (u : U) (hu : u ∈ population)
    (k : ℕ) (hk : k + 1 ≤ population.card) :
    ((inclusionSamples population (k + 1) u).card : ℚ) / (samples population (k + 1)).card =
      (k + 1 : ℚ) / population.card := by
  rw [inclusion_count population u hu, sample_count]
  have hn : 0 < population.card := Finset.card_pos.mpr ⟨u, hu⟩
  have hc : 0 < population.card.choose (k + 1) := Nat.choose_pos hk
  have hn' : 0 < (population.card : ℚ) := by exact_mod_cast hn
  have hc' : 0 < (population.card.choose (k + 1) : ℚ) := by exact_mod_cast hc
  have he := Nat.add_one_mul_choose_eq (population.card - 1) k
  have hcard : population.card - 1 + 1 = population.card := by omega
  rw [hcard] at he
  apply (div_eq_div_iff hc'.ne' hn'.ne').mpr
  rw [mul_comm _ (population.card : ℚ), mul_comm (k + 1 : ℚ)]
  exact_mod_cast he


/-- Arithmetic mean of a finite set of measured units. -/
def sampleMean (s : Finset U) (value : U → ℚ) : ℚ :=
  (∑ u ∈ s, value u) / s.card

/-- §3.3. Averaging the sample mean over all equally likely SRS outcomes
gives the population mean. This is exact for finite sampling without replacement. -/
theorem srs_mean_unbiased (population : Finset U) (value : U → ℚ)
    (k : ℕ) (hk : k + 1 ≤ population.card) :
    (∑ s ∈ samples population (k + 1), sampleMean s value) /
      (samples population (k + 1)).card = sampleMean population value := by
  have hsum :
      (∑ s ∈ samples population (k + 1), sampleMean s value) =
        ∑ u ∈ population,
          ((inclusionSamples population (k + 1) u).card : ℚ) * (value u / (k + 1)) := by
    calc
      _ = ∑ s ∈ samples population (k + 1),
          ∑ u ∈ population, if u ∈ s then value u / (k + 1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hs
        have hf : population.filter (· ∈ s) = s := by
          ext u
          exact ⟨fun hm => (Finset.mem_filter.mp hm).2,
            fun hm => Finset.mem_filter.mpr ⟨hsub hm, hm⟩⟩
        rw [sampleMean, hc, Nat.cast_add, Nat.cast_one, Finset.sum_div, ← Finset.sum_filter, hf]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_filter]
        simp [inclusionSamples, nsmul_eq_mul]
  rw [hsum, Finset.sum_div, sampleMean, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u hu
  have hi := inclusion_probability population u hu k hk
  have hk' : (k + 1 : ℚ) ≠ 0 := by positivity
  calc
    _ = (value u / (k + 1 : ℚ)) *
        ((inclusionSamples population (k + 1) u).card : ℚ) /
          (samples population (k + 1)).card := by rw [mul_comm]
    _ = (value u / (k + 1 : ℚ)) * ((k + 1 : ℚ) / population.card) := by
      rw [mul_div_assoc, hi]
    _ = _ := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ hk']

/-- Membership and sample size are checked separately in each stratum. -/
def IsStratifiedSample {H : Type*} (stratum sample : H → Finset U) (n : H → ℕ) : Prop :=
  ∀ h, sample h ∈ samples (stratum h) (n h)

omit [DecidableEq U] in
theorem stratum_size {H : Type*} {stratum sample : H → Finset U} {n : H → ℕ}
    (h : IsStratifiedSample stratum sample n) (i : H) : (sample i).card = n i :=
  (Finset.mem_powersetCard.mp (h i)).2

/-- Example 3.25, eight resorts in the book's displayed order. -/
inductive Resort where
  | alohaKai | captiva | palmTree | seaShell
  | anchorDown | casaDelMar | radisson | silverBeach
  deriving DecidableEq

def resorts : Finset Resort :=
  {.alohaKai, .captiva, .palmTree, .seaShell, .anchorDown, .casaDelMar, .radisson, .silverBeach}

def selectedResorts : Finset Resort := {.captiva, .radisson, .silverBeach}

theorem resort_sample_valid : selectedResorts ∈ samples resorts 3 := by
  change selectedResorts ∈ resorts.powersetCard 3
  decide +kernel

theorem resort_sample_count : (samples resorts 3).card = 56 := by
  rw [sample_count]
  decide +kernel

end Sampling

section SamplingVariability

/-- Exact proportion for a sequence of draws. Repetitions count separately. -/
def observedProportion (predicate : Nat → Bool) (draws : List Nat) : Option ℚ :=
  if draws.isEmpty then none
  else some (((draws.filter predicate).length : ℚ) / draws.length)

private def shoppingDigits : List Nat :=
  ["19223", "95034", "05756", "28713", "96409", "12531", "42544", "82853",
    "73676", "47150", "99400", "01927", "27754", "42648", "82425", "36290",
    "45467", "71709", "77558", "00095"].flatMap
      fun block => block.toList.map fun c => c.toNat - '0'.toNat

/-- Example 3.32. The digit model assigns 0–5 to the response of interest. -/
theorem digit_population_proportion :
    observedProportion (fun d => d < 6) (List.range 10) = some (3 / 5) := by
  decide +kernel

theorem first_shopping_sample :
    shoppingDigits.length = 100 ∧
      observedProportion (fun d => d < 6) shoppingDigits = some (16 / 25) := by
  decide +kernel

theorem shopping_sample_differs_from_parameter : (16 / 25 : ℚ) ≠ 3 / 5 := by
  norm_num

end SamplingVariability

section Ethics

/-- A simplified representation of the three criteria in §3.4 for a
human-subject experiment. The fields are assertions supplied by the study,
rather than an automated determination of whether the criteria are met. -/
structure HumanStudyCriteria where
  reviewed : Prop
  informedConsent : Prop
  confidential : Prop

def HumanStudyCriteria.MeetsSummary (s : HumanStudyCriteria) : Prop :=
  s.reviewed ∧ s.informedConsent ∧ s.confidential

theorem review_alone_is_insufficient (s : HumanStudyCriteria) (h : ¬ s.informedConsent) :
    ¬ s.MeetsSummary := fun hs => h hs.2.1

end Ethics

end Moore.Statistics.Chapter03
