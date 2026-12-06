module
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.NormNum

/-! # Blitzstein and Hwang, Introduction to Probability, Chapter 2 -/

@[expose] public section

namespace BlitzsteinHwang.Chapter02

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- §2.2, conditional probability as a ratio. -/
theorem conditional_ratio {B : Set Ω} (hB : MeasurableSet B) (A : Set Ω) :
    μ[|B] A = μ (A ∩ B) / μ B := by
  rw [cond_apply hB, Set.inter_comm, ENNReal.div_eq_inv_mul]

theorem conditioned_is_probability {B : Set Ω} (hB : μ B ≠ 0) :
    IsProbabilityMeasure (μ[|B]) :=
  cond_isProbabilityMeasure hB

theorem multiplication_rule {A B : Set Ω} (hB : MeasurableSet B) :
    μ (A ∩ B) = μ B * μ[|B] A := by
  rw [mul_comm, cond_mul_eq_inter hB, Set.inter_comm]

/-- The prefix ending just before event `n`. -/
def prefixIntersection (A : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => Set.univ
  | n + 1 => prefixIntersection A n ∩ A n

theorem prefix_measurable (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MeasurableSet (prefixIntersection A n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact ih.inter (hA n)

/-- §2.3, chain rule. Mathlib's zero-extension also covers null prefixes. -/
theorem chain_rule (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    μ (prefixIntersection A n) =
      ∏ i ∈ Finset.range n, μ[|prefixIntersection A i] (A i) := by
  induction n with
  | zero => simp [prefixIntersection]
  | succ n ih =>
    rw [prefixIntersection, Finset.prod_range_succ, ← ih,
      mul_comm, cond_mul_eq_inter (prefix_measurable A hA n)]

theorem bayes_rule {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ[|B] A = (μ[|A] B * μ A) / μ B := by
  rw [cond_eq_inv_mul_cond_mul hB hA, mul_assoc, ENNReal.div_eq_inv_mul]

theorem bayes_rule_real {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ[|B]).real A = ((μ[|A]).real B * μ.real A) / μ.real B := by
  change (μ[|B] A).toReal = ((μ[|A] B).toReal * (μ A).toReal) / (μ B).toReal
  rw [bayes_rule μ hA hB, ENNReal.toReal_div, ENNReal.toReal_mul]

theorem bayes_odds {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : μ.real B ≠ 0) :
    (μ[|B]).real A / (μ[|B]).real Aᶜ =
      ((μ[|A]).real B / (μ[|Aᶜ]).real B) * (μ.real A / μ.real Aᶜ) := by
  rw [bayes_rule_real μ hA hB, bayes_rule_real μ hA.compl hB]
  rw [div_div_div_comm, div_self h, div_one, mul_div_mul_comm]

theorem total_probability_binary {A : Set Ω} (hA : MeasurableSet A) (B : Set Ω) :
    μ[|A] B * μ A + μ[|Aᶜ] B * μ Aᶜ = μ B :=
  cond_add_cond_compl_eq hA μ

theorem binary_posterior {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ[|B]).real A =
      ((μ[|A]).real B * μ.real A) /
        (((μ[|A]).real B * μ.real A) + ((μ[|Aᶜ]).real B * μ.real Aᶜ)) := by
  have h := congrArg ENNReal.toReal (total_probability_binary μ hA B)
  rw [ENNReal.toReal_add (by rw [cond_mul_eq_inter hA]; exact measure_ne_top _ _) 
    (by rw [cond_mul_eq_inter hA.compl]; exact measure_ne_top _ _),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  rw [bayes_rule_real μ hA hB]
  change _ / (μ B).toReal = _
  rw [← h]
  rfl

/-- The exact posterior in the chapter's fictional diagnostic-test example. -/
theorem diagnostic_example {D T : Set Ω} (hD : MeasurableSet D) (hT : MeasurableSet T)
    (hprior : μ.real D = 1 / 100) (hcomplement : μ.real Dᶜ = 99 / 100)
    (hsensitivity : (μ[|D]).real T = 95 / 100)
    (hfalsePositive : (μ[|Dᶜ]).real T = 5 / 100) :
    (μ[|T]).real D = 19 / 118 := by
  rw [binary_posterior μ hD hT, hprior, hcomplement, hsensitivity, hfalsePositive]
  norm_num

/-- §2.3, total probability for a measurable partition with a countable index. -/
theorem total_probability {ι : Type*} [Countable ι]
    (A : ι → Set Ω) (B : Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B)
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (hu : (⋃ i, A i) = Set.univ) :
    μ B = ∑' i, μ[|A i] B * μ (A i) := by
  have hd' : Pairwise fun i j => Disjoint (A i ∩ B) (A j ∩ B) :=
    fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left
  have hU : (⋃ i, A i ∩ B) = B := by rw [← Set.iUnion_inter, hu, Set.univ_inter]
  simp_rw [cond_mul_eq_inter (hA _) B μ]
  rw [← measure_iUnion hd' (fun i => (hA i).inter hB), hU]

theorem total_probability_finite {ι : Type*} [Fintype ι]
    (A : ι → Set Ω) (B : Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B)
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (hu : (⋃ i, A i) = Set.univ) :
    μ B = ∑ i, μ[|A i] B * μ (A i) := by
  simpa only [tsum_fintype] using total_probability μ A B hA hB hd hu

theorem repeated_conditioning {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E) :
    (μ[|E])[|A] = μ[|E ∩ A] :=
  cond_cond_eq_cond_inter hE hA μ

theorem bayes_extra_conditioning {A B E : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hE : MeasurableSet E) (h : μ E ≠ 0) :
    μ[|E ∩ B] A = (μ[|E ∩ A] B * μ[|E] A) / μ[|E] B := by
  let : IsProbabilityMeasure (μ[|E]) := conditioned_is_probability μ h
  simpa only [repeated_conditioning μ hB hE, repeated_conditioning μ hA hE] using
    bayes_rule (μ[|E]) hA hB

theorem total_probability_extra {ι : Type*} [Countable ι] (A : ι → Set Ω) (B E : Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (h : μ E ≠ 0) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hu : (⋃ i, A i) = Set.univ) :
    μ[|E] B = ∑' i, μ[|E ∩ A i] B * μ[|E] (A i) := by
  let : IsProbabilityMeasure (μ[|E]) := conditioned_is_probability μ h
  simpa only [repeated_conditioning μ (hA _) hE] using
    total_probability (μ[|E]) A B hA hB hd hu

theorem independent_iff_multiplicative {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    IndepSet A B μ ↔ μ (A ∩ B) = μ A * μ B :=
  indepSet_iff_measure_inter_eq_mul hA hB μ

theorem independent_iff_conditioning_unchanged {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : μ B ≠ 0) :
    IndepSet A B μ ↔ μ[|B] A = μ A := by
  rw [independent_iff_multiplicative μ hA hB, Set.inter_comm A B, ← cond_mul_eq_inter hB A μ]
  exact ENNReal.mul_left_inj h (measure_ne_top μ B)

omit [IsProbabilityMeasure μ] in
theorem independent_complements {A B : Set Ω} (h : IndepSet A B μ) :
    IndepSet Aᶜ B μ ∧ IndepSet A Bᶜ μ ∧ IndepSet Aᶜ Bᶜ μ := by
  have hc (C : Set Ω) : MeasurableSpace.generateFrom {Cᶜ} = MeasurableSpace.generateFrom {C} := by
    apply le_antisymm
    · exact MeasurableSpace.generateFrom_singleton_le
        (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton C)).compl
    · apply MeasurableSpace.generateFrom_singleton_le
      simpa only [compl_compl] using
        (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton Cᶜ)).compl
  exact ⟨by simpa only [IndepSet_iff_Indep, hc] using h,
    by simpa only [IndepSet_iff_Indep, hc] using h,
    by simpa only [IndepSet_iff_Indep, hc] using h⟩

omit [IsProbabilityMeasure μ] in
theorem mutually_independent_iff {ι : Type*} (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) :
    iIndepSet A μ ↔ ∀ s : Finset ι, μ (⋂ i ∈ s, A i) = ∏ i ∈ s, μ (A i) :=
  iIndepSet_iff_meas_biInter hA

theorem independent_given_event_iff {A B E : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : μ E ≠ 0) :
    IndepSet A B (μ[|E]) ↔ μ[|E] (A ∩ B) = μ[|E] A * μ[|E] B := by
  let : IsProbabilityMeasure (μ[|E]) := conditioned_is_probability μ h
  exact independent_iff_multiplicative (μ[|E]) hA hB

end BlitzsteinHwang.Chapter02
