module
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-! # Blitzstein and Hwang, Introduction to Probability, Chapter 4 -/

@[expose] public section

namespace BlitzsteinHwang.Chapter04

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal unitInterval Topology ProbabilityTheory

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

theorem expectation_add {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    (∫ ω, X ω + Y ω ∂P) = (∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P :=
  integral_add hX hY

theorem expectation_scale (c : ℝ) (X : Ω → ℝ) :
    (∫ ω, c * X ω ∂P) = c * ∫ ω, X ω ∂P :=
  integral_const_mul c X

theorem expectation_finite_sum {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, Integrable (X i) P) :
    (∫ ω, ∑ i ∈ s, X i ω ∂P) = ∑ i ∈ s, ∫ ω, X i ω ∂P :=
  integral_finsetSum s hX

theorem indicator_expectation {A : Set Ω} (hA : MeasurableSet A) :
    (∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P) = P.real A :=
  integral_indicator_one hA

omit [MeasurableSpace Ω] in
theorem indicator_union (A B : Set Ω) (ω : Ω) :
    (A ∪ B).indicator (1 : Ω → ℝ) ω =
      A.indicator (1 : Ω → ℝ) ω + B.indicator (1 : Ω → ℝ) ω -
      A.indicator (1 : Ω → ℝ) ω * B.indicator (1 : Ω → ℝ) ω := by
  classical
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

omit [MeasurableSpace Ω] in
theorem indicator_intersection (A B : Set Ω) (ω : Ω) :
    (A ∩ B).indicator (1 : Ω → ℝ) ω =
      A.indicator (1 : Ω → ℝ) ω * B.indicator (1 : Ω → ℝ) ω := by
  classical
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

omit [MeasurableSpace Ω] in
theorem indicator_complement (A : Set Ω) (ω : Ω) :
    Aᶜ.indicator (1 : Ω → ℝ) ω = 1 - A.indicator (1 : Ω → ℝ) ω := by
  classical
  by_cases h : ω ∈ A <;> simp [h]

omit [MeasurableSpace Ω] in
theorem indicator_power (A : Set Ω) (ω : Ω) {k : ℕ} (hk : k ≠ 0) :
    (A.indicator (1 : Ω → ℝ) ω) ^ k = A.indicator (1 : Ω → ℝ) ω := by
  classical
  by_cases h : ω ∈ A <;> simp [h, hk]

theorem count_expectation {ι : Type*} [IsFiniteMeasure P] (s : Finset ι)
    (A : ι → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (∫ ω, ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω ∂P) = ∑ i ∈ s, P.real (A i) := by
  rw [expectation_finite_sum P s (fun i => (A i).indicator (1 : Ω → ℝ))
    (fun i hi => (integrable_const (1 : ℝ)).indicator (hA i hi))]
  exact Finset.sum_congr rfl fun i hi => indicator_expectation P (hA i hi)

theorem discrete_expectation {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) {g : α → ℝ} (hg : Integrable g μ) :
    (∫ x, g x ∂μ) = ∑' x, g x * μ.real {x} := by
  simpa only [smul_eq_mul, mul_comm] using integral_countable hg

/-- §4.5, LOTUS for a countable-valued random variable. -/
theorem lotus {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {X : Ω → α} (hX : Measurable X) (g : α → ℝ) (hg : Integrable g (P.map X)) :
    (∫ ω, g (X ω) ∂P) = ∑' x, g x * P.real (X ⁻¹' {x}) := by
  rw [← integral_map hX.aemeasurable hg.aestronglyMeasurable, discrete_expectation _ hg]
  simp_rw [measureReal_def, Measure.map_apply hX (measurableSet_singleton _)]

/-- §4.4, the integer-valued survival sum. Extended expectation permits infinity. -/
theorem integer_survival_sum {X : Ω → ℕ} (hX : Measurable X) :
    (∫⁻ ω, (X ω : ℝ≥0∞) ∂P) = ∑' k : ℕ, P {ω | k < X ω} := by
  classical
  let f (n : ℕ) := ({ω | n < X ω} : Set Ω).indicator (1 : Ω → ℝ≥0∞)
  have hmeas (n : ℕ) : MeasurableSet ({ω | n < X ω} : Set Ω) := hX measurableSet_Ioi
  calc
    _ = ∫⁻ ω, ∑' n, f n ω ∂P := by
      congr with ω
      symm
      rw [tsum_eq_sum (s := Finset.range (X ω))]
      · simp [f, Set.indicator_apply, Finset.filter_true_of_mem,
          Finset.mem_range]
      · intro n hn
        simp [f, Finset.mem_range.mpr.mt hn]
    _ = ∑' n, P {ω | n < X ω} := by
      rw [lintegral_tsum (f := f) (fun n => (measurable_const.indicator (hmeas n)).aemeasurable)]
      congr with n
      exact lintegral_indicator_one (hmeas n)

theorem survival_integral {X : Ω → ℝ} (hX : Integrable X P) (hn : 0 ≤ᵐ[P] X) :
    (∫ ω, X ω ∂P) = ∫ t in Ioi 0, P.real {ω | t < X ω} :=
  hX.integral_eq_integral_meas_lt hn

end Expectation

section Variance

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem variance_definition {X : Ω → ℝ} (hX : AEMeasurable X P) :
    variance X P = ∫ ω, (X ω - ∫ x, X x ∂P) ^ 2 ∂P :=
  variance_eq_integral hX

theorem variance_second_moment {X : Ω → ℝ} (hX : MemLp X 2 P) :
    variance X P = (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 :=
  variance_eq_sub hX

omit [IsProbabilityMeasure P] in
theorem variance_add_independent {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (h : IndepFun X Y P) :
    variance (fun ω => X ω + Y ω) P = variance X P + variance Y P :=
  h.variance_fun_add hX hY

end Variance

section Distributions

theorem bernoulli_mean (p : I) :
    (∫ x : ℝ, x ∂bernoulliMeasure 1 0 p) = p := by
  rw [integral_bernoulliMeasure]
  simp

theorem binomial_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {n : ℕ} {p : I} (h : HasLaw X (Bin(ℝ, n, p)) P) :
    (∫ ω, X ω ∂P) = (p : ℝ) * n :=
  integral_of_hasLaw_binomial h

theorem geometric_failures_mass {p : I} (hp : p ≠ 0) (k : ℕ) :
    (geometricMeasure p).real {k} = (1 - (p : ℝ)) ^ k * (p : ℝ) :=
  geometricMeasure_real_singleton hp k

theorem geometric_failures_mean {p : I} (hp : p ≠ 0) :
    (∫ k : ℕ, (k : ℝ) ∂geometricMeasure p) = (1 - (p : ℝ)) / p := by
  have hp0 : (p : ℝ) ≠ 0 := fun h => hp (Subtype.ext h)
  have hr : ‖1 - (p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.property.2)]
    linarith [lt_of_le_of_ne p.property.1 (Ne.symm hp0)]
  rw [integral_geometricMeasure hp]
  simp only [smul_eq_mul]
  simp_rw [show ∀ k : ℕ, (1 - (p : ℝ)) ^ k * (p : ℝ) * k =
    (p : ℝ) * ((k : ℝ) * (1 - (p : ℝ)) ^ k) by intro k; ring]
  rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hr, sub_sub_cancel]
  field_simp

theorem first_success_mass {p : I} (hp : p ≠ 0) (k : ℕ) :
    ((geometricMeasure p).map Nat.succ).real {k + 1} = (1 - (p : ℝ)) ^ k * (p : ℝ) := by
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have h : Nat.succ ⁻¹' ({k + 1} : Set ℕ) = {k} := by ext n; simp [Nat.succ_eq_add_one]
  rw [h, ← measureReal_def, geometric_failures_mass hp]

theorem poisson_mass (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real {k} = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial :=
  poissonMeasure_real_singleton r k

theorem poisson_mean (r : ℝ≥0) :
    (∫ k : ℕ, (k : ℝ) ∂poissonMeasure r) = r := by
  let f (n : ℕ) : ℝ := (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) * n
  have hs (n : ℕ) :
      f (n + 1) = (Real.exp (-(r : ℝ)) * r) * ((r : ℝ) ^ n / n.factorial) := by
    simp only [f, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hsum : Summable (fun n => f (n + 1)) := by
    simp_rw [hs]
    exact (Real.summable_pow_div_factorial (r : ℝ)).mul_left _
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  change (∑' n, f n) = _
  rw [tsum_eq_zero_add' hsum]
  simp only [f, Nat.cast_zero, mul_zero, zero_add]
  change (∑' n, f (n + 1)) = _
  simp_rw [hs]
  rw [tsum_mul_left, ← show Real.exp (r : ℝ) = ∑' n : ℕ, (r : ℝ) ^ n / n.factorial by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]

theorem independent_poisson_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r s : ℝ≥0} {X Y : Ω → ℕ} (h : IndepFun X Y P)
    (hX : HasLaw X (poissonMeasure r) P) (hY : HasLaw Y (poissonMeasure s) P) :
    HasLaw (X + Y) (poissonMeasure (r + s)) P :=
  h.hasLaw_add_poissonMeasure hX hY

/-- §4.8, pointwise convergence of the binomial masses. -/
theorem binomial_poisson_limit {r : ℝ≥0} {p : ℕ → I}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 (r : ℝ))) (k : ℕ) :
    Tendsto (fun n => (binomial n (p n)).real {k}) atTop
      (𝓝 ((poissonMeasure r).real {k})) := by
  simp_rw [binomial_real_singleton, poissonMeasure_real_singleton]
  exact tendsto_choose_mul_pow_of_tendsto_mul_atTop k h

end Distributions
end BlitzsteinHwang.Chapter04
