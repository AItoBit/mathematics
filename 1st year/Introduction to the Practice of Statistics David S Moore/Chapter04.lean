import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 4
Moore, McCabe, and Craig, sixth edition. Selected results and examples from
"Probability: The Study of Randomness", §§4.1–4.5. The finite-mass and
conditioning proofs reuse constructions from the repository's Rosen chapter 7.
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped BigOperators ProbabilityTheory ENNReal Topology

namespace Moore.Statistics.Chapter04

/-- §4.1. Empirical heads proportion for a finite sequence of tosses. -/
def headsFrequency (xs : List Bool) : Option ℚ :=
  if xs.isEmpty then none else some (((xs.filter id).length : ℚ) / xs.length)

theorem coin_toss_prefix :
    headsFrequency [false, true] = some (1 / 2) ∧
      headsFrequency [false, true, false, false] = some (1 / 4) := by decide +kernel

section Events

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem complement_rule (E : Set Ω) (hE : MeasurableSet E) :
    μ.real Eᶜ = 1 - μ.real E := by
  rw [measureReal_compl hE, probReal_univ]

theorem addition_rule (E F : Set Ω) (hF : MeasurableSet F) :
    μ.real (E ∪ F) = μ.real E + μ.real F - μ.real (E ∩ F) := by
  have h := measureReal_union_add_inter (μ := μ) (s := E) hF
  linarith

theorem disjoint_addition_rule (E F : Set Ω) (hF : MeasurableSet F) (hd : Disjoint E F) :
    μ.real (E ∪ F) = μ.real E + μ.real F :=
  measureReal_union hd hF

theorem independence_rule {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    IndepSet E F μ ↔ μ (E ∩ F) = μ E * μ F :=
  indepSet_iff_measure_inter_eq_mul hE hF μ

end Events

section Continuous

/-- The uniform probability law on the unit interval, as restricted volume. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)

theorem unitUniform_mass : unitUniform univ = 1 := by
  simp [unitUniform, Measure.restrict_apply, Real.volume_Icc]

theorem unitUniform_interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    unitUniform.real (Icc a b) = b - a := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  rw [Measure.real, unitUniform, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr hsub, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- §4.3, Example 4.25. -/
theorem uniform_middle_example :
    unitUniform.real (Icc (3 / 10 : ℝ) (7 / 10)) = 2 / 5 := by
  rw [unitUniform_interval] <;> norm_num

end Continuous

section Bayes

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real-valued conditional probability used in §4.5.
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

end Bayes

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

/-- §4.4: group the contributions by the values of the random variable. -/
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

/-- §4.4: linearity for sums of finitely many random variables. -/
theorem FiniteMass.expectation_sum (p : FiniteMass Ω) {ι : Type*} (t : Finset ι)
    (X : ι → Ω → ℝ) :
    p.expectation (fun s => ∑ i ∈ t, X i s) = ∑ i ∈ t, p.expectation (X i) := by
  simp only [expectation, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- §4.4: expected number of successes of trials with the same marginal
success probability. Linearity proves this even without independence. -/
theorem FiniteMass.expected_successes (p : FiniteMass Ω) {ι : Type*} (t : Finset ι)
    (success : ι → Ω → Bool) (q : ℝ)
    (hq : ∀ i ∈ t, p.expectation (fun s => if success i s then 1 else 0) = q) :
    p.expectation (fun s => ∑ i ∈ t, if success i s then 1 else 0) = (t.card : ℝ) * q := by
  rw [expectation_sum]
  rw [Finset.sum_congr rfl hq]
  simp

/-- §4.4: expectation commutes with affine transformations. -/
theorem FiniteMass.expectation_affine (p : FiniteMass Ω) (X : Ω → ℝ) (a b : ℝ) :
    p.expectation (fun s => a * X s + b) = a * p.expectation X + b := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]
  simp_rw [show ∀ c x : ℝ, c * (a * x) = a * (c * x) from fun c x => by ring]
  rw [← Finset.mul_sum, ← Finset.sum_mul, p.normalized, one_mul]

/-- §4.4: variance is the second moment minus the squared first moment. -/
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

end Moments

section IndependentMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Product rule for independent variables, in Mathlib's measure-theoretic formulation. -/
theorem independent_expectation_mul {X Y : Ω → ℝ} (h : X ⟂ᵢ[μ] Y)
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) :
    μ[X * Y] = μ[X] * μ[Y] :=
  h.integral_mul_eq_mul_integral hX hY

/-- Bienaymé's formula for independent square-integrable variables. -/
theorem independent_variance_add {X Y : Ω → ℝ} (h : X ⟂ᵢ[μ] Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance (X + Y) μ = variance X μ + variance Y μ :=
  h.variance_add hX hY


theorem variance_sum_with_covariance [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance (X + Y) μ = variance X μ + variance Y μ + 2 * covariance X Y μ := by
  rw [ProbabilityTheory.variance_add hX hY]
  ring

theorem variance_scale (a : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    variance (fun s => a * X s) μ = a ^ 2 * variance X μ :=
  variance_const_mul a X μ

end IndependentMoments

/-- §4.4. For pairwise independent, identically distributed integrable
observations, the running mean converges to the expected value almost surely. -/
theorem running_mean_converges {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hint : Integrable (X 0) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / n)
      atTop (𝓝 μ[X 0]) :=
  strong_law_ae_real X hint hindep hident

section Examples

/-- Examples 4.12–4.13 use probabilities rounded to thousandths.
Index i represents the leading digit i+1. -/
def benfordWeights : Fin 9 → ℚ :=
  ![301, 176, 125, 97, 79, 67, 58, 51, 46]

theorem benford_table :
    (∑ i, benfordWeights i / 1000) = 1 ∧
      (∑ i : Fin 9, if 5 ≤ i.val then benfordWeights i / 1000 else 0) = 222 / 1000 := by
  norm_num [benfordWeights, Fin.sum_univ_succ]

theorem benford_mean :
    (∑ i : Fin 9, (benfordWeights i / 1000) * (i.val + 1 : ℚ)) = 3441 / 1000 := by
  norm_num [benfordWeights, Fin.sum_univ_succ]

noncomputable def ticketMass : FiniteMass Bool where
  weight b := if b then 1 / 1000 else 999 / 1000
  nonnegative b := by cases b <;> norm_num
  normalized := by norm_num [Fintype.sum_bool]

def ticketPayoff (b : Bool) : ℝ := if b then 500 else 0

/-- Example 4.34, before subtracting the price of a ticket. -/
theorem lottery_ticket :
    ticketMass.expectation ticketPayoff = 1 / 2 ∧
      ticketMass.variance ticketPayoff = 999 / 4 := by
  norm_num [FiniteMass.variance, FiniteMass.expectation, ticketMass, ticketPayoff, Fintype.sum_bool]

private def chatPrior : Fin 3 → ℚ := ![29 / 100, 47 / 100, 24 / 100]
private def chatLikelihood : Fin 3 → ℚ := ![47 / 100, 21 / 100, 7 / 100]

/-- Examples 4.47–4.48. The posterior is represented before rounding. -/
theorem chat_room_example :
    let total := ∑ i, chatPrior i * chatLikelihood i
    total = 1259 / 5000 ∧ chatPrior 0 * chatLikelihood 0 / total = 1363 / 2518 := by
  norm_num [chatPrior, chatLikelihood, Fin.sum_univ_succ]

end Examples

end Moore.Statistics.Chapter04
