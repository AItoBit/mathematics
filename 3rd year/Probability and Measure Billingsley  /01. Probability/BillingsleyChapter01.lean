import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw

/-! Selected results from Chapter 1 of Billingsley's *Probability and Measure*. -/

open Filter Finset Function MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal Function Matrix Topology unitInterval

namespace Billingsley.Chapter01

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section ProbabilityMeasures

theorem continuity_from_below {A : ℕ → Set Ω} (hA : Monotone A) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) :=
  tendsto_measure_iUnion_atTop hA

theorem continuity_from_above [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (hA : Antitone A) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) :=
  tendsto_measure_iInter_atTop (fun n ↦ (hm n).nullMeasurableSet) hA
    ⟨0, measure_ne_top _ _⟩

theorem countable_subadditivity (A : ℕ → Set Ω) :
    μ (⋃ n, A n) ≤ ∑' n, μ (A n) :=
  measure_iUnion_le A

theorem unit_interval_probability : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

theorem unit_interval_measure_of_subinterval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (volume.restrict (Ioc (0 : ℝ) 1)) (Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc ha hb), Real.volume_Ioc]

/-- Extension from a set ring containing the universe, stated using ENNReal-valued premeasures. -/
theorem probability_extension {C : Set (Set Ω)} (hgen : ‹MeasurableSpace Ω› = generateFrom C)
    (hC : IsSetRing C) (hu : (univ : Set Ω) ∈ C)
    (p : AddContent ℝ≥0∞ C) (hp : p univ = 1)
    (hadd : ∀ A : ℕ → Set Ω, (∀ n, A n ∈ C) → (⋃ n, A n) ∈ C →
      Pairwise (Disjoint on A) → p (⋃ n, A n) = ∑' n, p (A n)) :
    ∃! P : Measure Ω, IsProbabilityMeasure P ∧ ∀ A ∈ C, P A = p A := by
  let hsub := isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC hadd
  let P := p.measure hC.isSetSemiring hgen.le hsub
  have hP (A : Set Ω) (hA : A ∈ C) : P A = p A :=
    p.measure_eq hC.isSetSemiring hgen hsub hA
  refine ⟨P, ⟨⟨(hP univ hu).trans hp⟩, hP⟩, ?_⟩
  intro Q ⟨hQ, hQeq⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ ↦ univ) hgen
    hC.isSetSemiring.isPiSystem (Set.iUnion_const _) (fun _ ↦ hu) (fun _ ↦ measure_ne_top Q _) ?_
  exact fun A hA ↦ (hQeq A hA).trans (hP A hA).symm

omit [MeasurableSpace Ω] in
theorem pi_lambda {C : Set (Set Ω)} (hC : IsPiSystem C) (D : DynkinSystem Ω)
    (hD : ∀ A ∈ C, D.Has A) {A : Set Ω} (hA : MeasurableSet[generateFrom C] A) :
    D.Has A := by
  rw [DynkinSystem.generateFrom_eq hC] at hA
  exact DynkinSystem.generate_le D hD A hA

end ProbabilityMeasures

section Events

theorem generated_sigma_algebras_independent {ι : Type*} (C : ι → Set (Set Ω))
    (hle : ∀ i, generateFrom (C i) ≤ ‹MeasurableSpace Ω›) (hpi : ∀ i, IsPiSystem (C i))
    (hi : iIndepSets C μ) : iIndep (fun i ↦ generateFrom (C i)) μ :=
  hi.iIndep hle C hpi (fun _ ↦ rfl)

theorem first_borel_cantelli {A : ℕ → Set Ω} (hs : (∑' n, μ (A n)) ≠ ∞) :
    μ (limsup A atTop) = 0 :=
  measure_limsup_atTop_eq_zero hs

theorem second_borel_cantelli {A : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (A n))
    (hi : iIndepSet A μ) (hs : (∑' n, μ (A n)) = ∞) :
    μ (limsup A atTop) = 1 :=
  measure_limsup_eq_one hm hi hs

theorem tail_zero_one {m : ℕ → MeasurableSpace Ω} (hle : ∀ n, m n ≤ ‹MeasurableSpace Ω›)
    (hi : iIndep m μ) {A : Set Ω} (hA : MeasurableSet[limsup m atTop] A) :
    μ A = 0 ∨ μ A = 1 :=
  measure_zero_or_one_of_measurableSet_limsup_atTop hle hi hA

end Events

section RandomVariables

theorem almost_sure_implies_in_probability [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    {Y : Ω → ℝ} (hm : ∀ n, Measurable (X n))
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) :
    TendstoInMeasure μ X atTop Y :=
  tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm n).aestronglyMeasurable) h

universe u

theorem independent_variables_with_prescribed_laws {E : Type u} [MeasurableSpace E]
    (ν : ℕ → Measure E) [∀ n, IsProbabilityMeasure (ν n)] :
    ∃ S : Type u, ∃ _ : MeasurableSpace S, ∃ P : Measure S, ∃ X : ℕ → S → E,
      (∀ n, Measurable (X n)) ∧ (∀ n, HasLaw (X n) (ν n) P) ∧
        iIndepFun X P ∧ IsProbabilityMeasure P :=
  exists_hasLaw_indepFun (fun _ ↦ E) ν

theorem expectation_of_uniformly_bounded_limit [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    {Y : Ω → ℝ} (hm : ∀ n, Measurable (X n)) (c : ℝ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ c)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n ↦ ∫ ω, X n ω ∂μ) atTop (𝓝 (∫ ω, Y ω ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ c)
    (fun n ↦ (hm n).aestronglyMeasurable) (integrable_const c)
    (fun n ↦ by simpa only [Real.norm_eq_abs] using hbound n) hlim

theorem chebyshev [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε ≤ |X ω - ∫ a, X a ∂μ|} ≤ ENNReal.ofReal (variance X μ / ε ^ 2) :=
  meas_ge_le_variance_div_sq hX hε

theorem strong_law (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ n, IdentDistrib (X n) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, X i ω) / n)
      atTop (𝓝 (∫ ω, X 0 ω ∂μ)) :=
  strong_law_ae_real X hint (fun _ _ hij ↦ hi.indepFun hij) hd

theorem weak_law [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hint : Integrable (X 0) μ)
    (hi : iIndepFun X μ) (hd : ∀ n, IdentDistrib (X n) (X 0) μ μ) :
    TendstoInMeasure μ (fun n ω ↦ (∑ i ∈ range n, X i ω) / n) atTop
      (fun _ ↦ ∫ ω, X 0 ω ∂μ) := by
  apply almost_sure_implies_in_probability
  · intro n
    exact (Finset.measurable_sum _ (fun i _ ↦ hm i)).div_const _
  · exact strong_law X hint hi hd

/-- On a probability space carrying independent Bernoulli digits, their frequency
converges to their common success probability. -/
theorem bernoulli_digit_frequency {X : ℕ → Ω → ℝ} (p : I)
    (hi : iIndepFun X μ) (hlaw : ∀ n, HasLaw (X n) (bernoulliMeasure 1 0 p) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, X i ω) / n)
      atTop (𝓝 (p : ℝ)) := by
  have hmean : (∫ ω, X 0 ω ∂μ) = (p : ℝ) := by
    rw [(hlaw 0).integral_eq, integral_bernoulliMeasure]
    simp
  rw [← hmean]
  exact strong_law X ((hlaw 0).integrable (integrable_bernoulliMeasure 1 0 p id))
    hi (fun n ↦ (hlaw n).identDistrib (hlaw 0))

theorem bernstein_polynomials_converge_uniformly (f : C(I, ℝ)) :
    Tendsto (fun n : ℕ ↦ bernsteinApproximation n f) atTop (𝓝 f) :=
  bernsteinApproximation_uniform f

end RandomVariables

/-- The fair gambler's-ruin boundary recurrence has the solution `x / target`. -/
theorem fair_ruin_probability_from_recurrence {target : ℕ} (ht : 0 < target)
    (q : ℕ → ℝ) (hq0 : q 0 = 0) (hqt : q target = 1)
    (hstep : ∀ x : ℕ, x + 2 ≤ target → 2 * q (x + 1) = q x + q (x + 2))
    {x : ℕ} (hx : x ≤ target) : q x = (x : ℝ) / target := by
  have hlinear (k : ℕ) (hk : k ≤ target) : q k = (k : ℝ) * q 1 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simpa using hq0
      · simp
      · have h₀ := ih k (by omega) (by omega)
        have h₁ := ih (k + 1) (by omega) (by omega)
        have h₂ := hstep k (by omega)
        rw [h₀, h₁] at h₂
        push_cast at h₂ ⊢
        linarith
  have ht' : (target : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hq1 : q 1 = 1 / (target : ℝ) := by
    apply (eq_div_iff ht').2
    rw [mul_comm, ← hlinear target le_rfl, hqt]
  rw [hlinear x hx, hq1]
  ring

section FiniteMarkovMatrices

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem stochastic_powers (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S) (n : ℕ) :
    P ^ n ∈ Matrix.rowStochastic ℝ S :=
  pow_mem hP n

theorem chapman_kolmogorov (P : Matrix S S ℝ) (m n : ℕ) (i j : S) :
    (P ^ (m + n)) i j = ∑ k, (P ^ m) i k * (P ^ n) k j := by
  rw [pow_add, Matrix.mul_apply]

end FiniteMarkovMatrices

theorem chernoff_upper_tail [IsProbabilityMeasure μ] {X : Ω → ℝ} (a : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hint : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) :
    μ.real {ω | a ≤ X ω} ≤ Real.exp (-t * a) * mgf X μ t :=
  measure_ge_le_exp_mul_mgf a ht hint

end Billingsley.Chapter01
