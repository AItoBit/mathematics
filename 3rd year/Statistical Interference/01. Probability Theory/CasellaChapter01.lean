import Mathlib.Probability.CDF
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Selected Chapter 1 results from Casella and Berger, *Statistical Inference*. -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal ProbabilityTheory Topology BigOperators

namespace CasellaBerger.Chapter01

theorem complement_union {Ω : Type*} (A B : Set Ω) :
    (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := Set.compl_union A B

theorem task_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → Type*) [∀ i, Fintype (C i)] :
    Fintype.card (∀ i, C i) = ∏ i, Fintype.card (C i) :=
  Fintype.card_pi

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

theorem probability_bounds [IsProbabilityMeasure P] (A : Set Ω) :
    0 ≤ P A ∧ P A ≤ 1 :=
  ⟨zero_le, (measure_mono (subset_univ A)).trans_eq measure_univ⟩

theorem complement_probability [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    P Aᶜ = 1 - P A := by
  rw [measure_compl hA (measure_ne_top P A), measure_univ]

theorem inclusion_exclusion (A : Set Ω) {B : Set Ω} (hB : MeasurableSet B) :
    P (A ∪ B) + P (A ∩ B) = P A + P B :=
  measure_union_add_inter A hB

theorem boole_inequality (A : ℕ → Set Ω) :
    P (⋃ i, A i) ≤ ∑' i, P (A i) :=
  measure_iUnion_le A

theorem conditional_probability {B : Set Ω} (hB : MeasurableSet B) (A : Set Ω) :
    P[A | B] = P (A ∩ B) / P B := by
  rw [cond_apply hB, div_eq_mul_inv, Set.inter_comm A B, mul_comm]

theorem multiplication_rule [IsFiniteMeasure P] {B : Set Ω}
    (hB : MeasurableSet B) (A : Set Ω) :
    P[A | B] * P B = P (A ∩ B) := by
  rw [cond_mul_eq_inter hB, Set.inter_comm]

theorem total_probability [IsFiniteMeasure P] {ι : Type*} [Countable ι]
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (hcover : (⋃ i, A i) = univ)
    {B : Set Ω} (hB : MeasurableSet B) :
    P B = ∑' i, P[B | A i] * P (A i) := by
  have he : (⋃ i, A i ∩ B) = B := by rw [← iUnion_inter, hcover, univ_inter]
  have hd' : Pairwise (Disjoint on fun i ↦ A i ∩ B) :=
    fun i j hij ↦ (hd hij).mono inter_subset_left inter_subset_left
  calc
    P B = P (⋃ i, A i ∩ B) := congrArg P he.symm
    _ = ∑' i, P (A i ∩ B) := measure_iUnion hd' (fun i ↦ (hA i).inter hB)
    _ = ∑' i, P[B | A i] * P (A i) := tsum_congr
      (fun i ↦ (cond_mul_eq_inter (hA i) B P).symm)

theorem partition_bayes [IsFiniteMeasure P] {ι : Type*} [Countable ι]
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (hcover : (⋃ i, A i) = univ)
    {B : Set Ω} (hB : MeasurableSet B) (i : ι) :
    P[A i | B] = (P[B | A i] * P (A i)) / (∑' j, P[B | A j] * P (A j)) := by
  rw [conditional_probability P hB, cond_mul_eq_inter (hA i), ← total_probability P A hA hd hcover hB]

theorem independent_iff_product [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    IndepSet A B P ↔ P (A ∩ B) = P A * P B :=
  indepSet_iff_measure_inter_eq_mul hA hB P

theorem distribution_event {X : Ω → ℝ} (hX : Measurable X) {A : Set ℝ} (hA : MeasurableSet A) :
    P.map X A = P (X ⁻¹' A) :=
  Measure.map_apply hX hA

theorem distribution_function [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (x : ℝ) :
    cdf (P.map X) x = (P (X ⁻¹' Iic x)).toReal := by
  have := Measure.isProbabilityMeasure_map_iff hX.aemeasurable |>.mpr (inferInstance : IsProbabilityMeasure P)
  rw [cdf_eq_real, Measure.real, Measure.map_apply hX measurableSet_Iic]

theorem cdf_characterization (F : ℝ → ℝ) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ x, cdf μ x = F x) ↔
      Monotone F ∧ (∀ x, ContinuousWithinAt F (Ici x) x) ∧
        Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) := by
  constructor
  · rintro ⟨μ, _, h⟩
    have he : (cdf μ : ℝ → ℝ) = F := funext h
    rw [← he]
    exact ⟨monotone_cdf μ, (cdf μ).right_continuous', tendsto_cdf_atBot μ, tendsto_cdf_atTop μ⟩
  · rintro ⟨hm, hr, hb, ht⟩
    let f : StieltjesFunction ℝ := ⟨F, hm, hr⟩
    have hp : IsProbabilityMeasure f.measure := by
      constructor
      rw [f.measure_univ hb ht, sub_zero, ENNReal.ofReal_one]
    exact ⟨f.measure, hp, fun x ↦ congrArg (fun g : StieltjesFunction ℝ ↦ g x)
      (cdf_measure_stieltjesFunction f hb ht)⟩

theorem same_law_iff_same_cdf (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ x, cdf μ x = cdf ν x) ↔ μ = ν := by
  exact ⟨fun h ↦ μ.eq_of_cdf ν (DFunLike.ext _ _ h), fun h ↦ by subst ν; simp⟩

theorem cdf_interval_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) :
    μ (Ioc a b) = ENNReal.ofReal (cdf μ b - cdf μ a) := by
  exact (congrArg (fun m : Measure ℝ ↦ m (Ioc a b)) (measure_cdf μ)).symm.trans
    ((cdf μ).measure_Ioc a b)

theorem mass_function_expansion {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (x : ℕ → α) (hx : Injective x) :
    μ (range x) = ∑' n, μ {x n} := by
  rw [← iUnion_singleton_eq_range]
  exact measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr (fun h ↦ hij (hx h)))
    (fun i ↦ measurableSet_singleton (x i))

theorem density_event {f : ℝ → ℝ≥0∞} {μ : Measure ℝ} (h : μ = volume.withDensity f)
    {A : Set ℝ} (hA : MeasurableSet A) :
    μ A = ∫⁻ x in A, f x := by
  rw [h, withDensity_apply f hA]

end CasellaBerger.Chapter01
