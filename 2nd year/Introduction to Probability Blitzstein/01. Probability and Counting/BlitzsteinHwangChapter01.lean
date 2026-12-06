module
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Combinatorics.Derangements.Finite

/-! # Blitzstein and Hwang, Introduction to Probability, Chapter 1 -/

@[expose] public section

namespace BlitzsteinHwang.Chapter01

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Counting

variable {α β : Type*} [Fintype α] [Fintype β]

theorem multiplication_rule (B : α → Type*) [∀ a, Fintype (B a)] :
    Fintype.card (Σ a, B a) = ∑ a, Fintype.card (B a) :=
  Fintype.card_sigma

theorem multiplication_rule_constant (B : α → Type*) [∀ a, Fintype (B a)]
    (n : ℕ) (h : ∀ a, Fintype.card (B a) = n) :
    Fintype.card (Σ a, B a) = Fintype.card α * n := by
  simp [multiplication_rule B, h]

theorem sampling_with_replacement (k : ℕ) :
    Fintype.card (Fin k → α) = Fintype.card α ^ k := by
  simp

theorem sampling_without_replacement (k : ℕ) [DecidableEq α] :
    Fintype.card (Fin k ↪ α) = (Fintype.card α).descFactorial k := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin]

theorem permutations [DecidableEq α] :
    Fintype.card (Equiv.Perm α) = (Fintype.card α).factorial :=
  Fintype.card_perm

omit [Fintype α] in
theorem unordered_samples (s : Finset α) (k : ℕ) :
    (s.powersetCard k).card = s.card.choose k :=
  Finset.card_powersetCard k s

theorem binomial_formula {n k : ℕ} (h : k ≤ n) :
    n.choose k = n.factorial / (k.factorial * (n - k).factorial) :=
  Nat.choose_eq_factorial_div_factorial h

theorem choosing_complement {n k : ℕ} (h : k ≤ n) :
    n.choose (n - k) = n.choose k :=
  Nat.choose_symm h

theorem stars_and_bars (n k : ℕ) :
    Nat.multichoose n k = (n + k - 1).choose k :=
  Nat.multichoose_eq n k

theorem vandermonde (m n k : ℕ) :
    (m + n).choose k =
      ∑ ij ∈ Finset.antidiagonal k, m.choose ij.1 * n.choose ij.2 :=
  Nat.add_choose_eq m n k

theorem sum_binomial_squares (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2) = (2 * n).choose n :=
  Nat.sum_range_choose_sq n

theorem team_captain (n k : ℕ) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k :=
  (Nat.add_one_mul_choose_eq n k).symm

theorem partnerships_factorial (n : ℕ) :
    (2 * n).factorial = (2 ^ n * n.factorial) * (2 * n - 1).doubleFactorial := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [← Nat.doubleFactorial_two_mul]
    have h : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h, Nat.factorial_eq_mul_doubleFactorial]
    simp

theorem matching_count [DecidableEq α] :
    Fintype.card (derangements α) = numDerangements (Fintype.card α) :=
  card_derangements_eq_numDerangements α

end Counting

section Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The equiprobable finite model, on the full sample space. -/
theorem naive_probability [Fintype Ω] [Nonempty Ω] (A : Finset Ω) (hA : MeasurableSet (A : Set Ω)) :
    uniformOn (Set.univ : Set Ω) (A : Set Ω) = A.card / (Fintype.card Ω : ℝ≥0∞) := by
  rw [uniformOn_univ, Measure.count_apply_finset' hA]

theorem uniform_is_probability [Finite Ω] [Nonempty Ω] :
    IsProbabilityMeasure (uniformOn (Set.univ : Set Ω)) :=
  inferInstance

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem probability_total : μ Set.univ = 1 := measure_univ

omit [IsProbabilityMeasure μ] in
theorem probability_countable_additivity (A : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    μ (⋃ n, A n) = ∑' n, μ (A n) :=
  measure_iUnion hd hA

theorem complement_probability {A : Set Ω} (hA : MeasurableSet A) :
    μ.real Aᶜ = 1 - μ.real A := by
  rw [measureReal_compl hA, probReal_univ]

theorem probability_monotone {A B : Set Ω} (h : A ⊆ B) :
    μ.real A ≤ μ.real B :=
  measureReal_mono h

theorem two_event_union (A B : Set Ω) (hB : MeasurableSet B) :
    μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B) := by
  have h := measureReal_union_add_inter₀ (μ := μ) (s := A) hB.nullMeasurableSet
  linarith

theorem inclusion_exclusion {ι : Type*} (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    μ.real (⋃ i ∈ s, A i) =
      ∑ t ∈ s.powerset with t.Nonempty, (-1 : ℝ) ^ (t.card + 1) * μ.real (⋂ i ∈ t, A i) :=
  measureReal_biUnion_eq_sum_powerset hA

end Probability

section Birthday

open scoped Classical

/-- Count of injective assignments divided by the count of all assignments. -/
noncomputable def birthdayNoCollision (people days : ℕ) : ℝ :=
  (Fintype.card (Fin people ↪ Fin days) : ℝ) / Fintype.card (Fin people → Fin days)

theorem birthday_no_collision_formula (people days : ℕ) :
    birthdayNoCollision people days = (days.descFactorial people : ℝ) / (days : ℝ) ^ people := by
  simp [birthdayNoCollision]

/-- With at least one day, the ratio is the probability of the injective event
under the uniform law on all birthday assignments. -/
theorem birthday_no_collision_measure (people days : ℕ) [NeZero days]
    [MeasurableSpace (Fin people → Fin days)] [MeasurableSingletonClass (Fin people → Fin days)] :
    (uniformOn (Set.univ : Set (Fin people → Fin days))).real
      {f | Function.Injective f} = birthdayNoCollision people days := by
  classical
  let S : Set (Fin people → Fin days) := {f | Function.Injective f}
  change (uniformOn Set.univ S).toReal = _
  have hS : MeasurableSet S := S.toFinite.measurableSet
  rw [uniformOn_univ, Measure.count_apply hS]
  let e : S ≃ (Fin people ↪ Fin days) :=
    Equiv.subtypeInjectiveEquivEmbedding _ _
  have hcard : S.encard = (Fintype.card (Fin people ↪ Fin days) : ℕ∞) := by
    rw [Set.encard, ENat.card_congr e, ENat.card_eq_coe_fintype_card]
  rw [hcard]
  simp [birthdayNoCollision, ENNReal.toReal_div]

theorem birthday_collision_measure (people days : ℕ) [NeZero days]
    [MeasurableSpace (Fin people → Fin days)] [MeasurableSingletonClass (Fin people → Fin days)] :
    (uniformOn (Set.univ : Set (Fin people → Fin days))).real
      {f | ¬ Function.Injective f} = 1 - birthdayNoCollision people days := by
  let S : Set (Fin people → Fin days) := {f | Function.Injective f}
  change (uniformOn Set.univ).real Sᶜ = _
  rw [complement_probability _ S.toFinite.measurableSet, birthday_no_collision_measure]

theorem birthday_collision_formula (people : ℕ) :
    1 - birthdayNoCollision people 365 =
      1 - (365 : ℕ).descFactorial people / ((365 : ℕ) : ℝ) ^ people := by
  rw [birthday_no_collision_formula]

theorem birthday_collision_certain_of_more_people {people days : ℕ} (h : days < people) [NeZero days] :
    1 - birthdayNoCollision people days = 1 := by
  rw [birthday_no_collision_formula, Nat.descFactorial_eq_zero_iff_lt.mpr h]
  simp

end Birthday
end BlitzsteinHwang.Chapter01
