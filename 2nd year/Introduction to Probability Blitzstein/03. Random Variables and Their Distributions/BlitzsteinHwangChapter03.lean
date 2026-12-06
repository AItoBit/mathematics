module
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Binomial
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde

/-! # Blitzstein and Hwang, Introduction to Probability, Chapter 3 -/

@[expose] public section

namespace BlitzsteinHwang.Chapter03

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal unitInterval Topology ProbabilityTheory

section Laws

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- A random variable's law is the pushforward of the sample-space measure. -/
noncomputable def law (P : Measure Ω) (X : Ω → α) : Measure α := P.map X

theorem law_probability (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α}
    (hX : Measurable X) : IsProbabilityMeasure (law P X) :=
  (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance

theorem law_event (P : Measure Ω) {X : Ω → α} (hX : Measurable X)
    {B : Set α} (hB : MeasurableSet B) : law P X B = P (X ⁻¹' B) :=
  Measure.map_apply hX hB

theorem law_composition (P : Measure Ω) {X : Ω → α} (hX : Measurable X)
    {g : α → β} (hg : Measurable g) :
    law P (g ∘ X) = law (law P X) g :=
  (Measure.map_map hg hX).symm

theorem independent_events (P : Measure Ω) {X : Ω → α} {Y : Ω → β}
    (h : IndepFun X Y P) {A : Set α} {B : Set β} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    P (X ⁻¹' A ∩ Y ⁻¹' B) = P (X ⁻¹' A) * P (Y ⁻¹' B) :=
  h.measure_inter_preimage_eq_mul A B hA hB

theorem independence_iff (P : Measure Ω) (X : Ω → α) (Y : Ω → β) :
    IndepFun X Y P ↔ ∀ A B, MeasurableSet A → MeasurableSet B →
      P (X ⁻¹' A ∩ Y ⁻¹' B) = P (X ⁻¹' A) * P (Y ⁻¹' B) :=
  indepFun_iff_measure_inter_preimage_eq_mul

omit [MeasurableSpace β] in
theorem conditional_point_mass (P : Measure Ω) {X : Ω → α} {Z : Ω → β}
    (hX : Measurable X) {x : α} {z : β}
    (hx : MeasurableSet ({x} : Set α)) (hz : MeasurableSet (Z ⁻¹' {z})) :
    law (P[|Z ⁻¹' {z}]) X {x} =
      P ((Z ⁻¹' {z}) ∩ (X ⁻¹' {x})) / P (Z ⁻¹' {z}) := by
  rw [law_event _ hX hx, cond_apply hz, ENNReal.div_eq_inv_mul]

end Laws

section MassFunctions

variable {α β : Type*}

theorem pmf_total (p : PMF α) : ∑' x, p x = 1 :=
  p.tsum_coe

theorem pmf_at_most_one (p : PMF α) (x : α) : p x ≤ 1 :=
  p.coe_le_one x

theorem pmf_support_countable (p : PMF α) : p.support.Countable :=
  p.support_countable

/-- Nonnegative weights with total mass one define a PMF. -/
def pmfOfMasses (f : α → ℝ≥0∞) (h : ∑' x, f x = 1) : PMF α :=
  ⟨f, h ▸ ENNReal.summable.hasSum⟩

theorem pmf_of_masses_apply (f : α → ℝ≥0∞) (h : ∑' x, f x = 1) (x : α) :
    pmfOfMasses f h x = f x := rfl

open scoped Classical in
/-- §3.7, sum the masses in the fiber of a function. -/
theorem pmf_of_function (p : PMF α) (g : α → β) (y : β) :
    (p.map g) y = ∑' x, if y = g x then p x else 0 := by
  classical
  exact PMF.map_apply g p y

theorem discrete_law_mass [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α)
    (x : α) : p.toMeasure {x} = p x :=
  p.toMeasure_apply_singleton x (measurableSet_singleton x)

theorem finite_uniform_mass [Fintype α] [Nonempty α] (x : α) :
    PMF.uniformOfFintype α x = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  PMF.uniformOfFintype_apply x

end MassFunctions

section BernoulliBinomial

theorem bernoulli_mass_one (p : I) :
    (bernoulliMeasure (1 : ℕ) 0 p).real {1} = p :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) (by simp) (by simp)

theorem bernoulli_mass_zero (p : I) :
    (bernoulliMeasure (1 : ℕ) 0 p).real {0} = 1 - p :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) (by simp)

theorem indicator_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    HasLaw (A.indicator (1 : Ω → ℕ)) (bernoulliMeasure 1 0 ⟨P.real A, by simp⟩) P :=
  hasLaw_indicator_one_bernoulliMeasure hA.nullMeasurableSet

theorem binomial_pmf (n k : ℕ) (p : I) :
    (binomial n p).real {k} = (n.choose k : ℝ) * (p : ℝ) ^ k *
      (1 - (p : ℝ)) ^ (n - k) :=
  binomial_real_singleton n k p

theorem binomial_mass_outside (n k : ℕ) (p : I) (hk : n < k) :
    (binomial n p).real {k} = 0 := by
  simp [binomial_pmf, Nat.choose_eq_zero_of_lt hk]

theorem binomial_failure_mass (n k : ℕ) (p : I) (hk : k ≤ n) :
    (binomial n p).real {n - k} = (binomial n (σ p)).real {k} := by
  rw [binomial_pmf, binomial_pmf, Nat.choose_symm hk, Nat.sub_sub_self hk]
  change _ = (n.choose k : ℝ) * (1 - (p : ℝ)) ^ k * (1 - (1 - (p : ℝ))) ^ (n - k)
  rw [sub_sub_cancel]
  ring

end BernoulliBinomial

section Hypergeometric

/-- A count of samples with `k` white balls. The index is bounded by total sample size. -/
def urnWeight (w b n : ℕ) (k : Fin (n + 1)) : ℕ :=
  w.choose k * b.choose (n - k)

/-- The hypergeometric numerator counts sum to the total number of samples. -/
theorem urn_weights_total (w b n : ℕ) :
    ∑ k : Fin (n + 1), urnWeight w b n k = (w + b).choose n := by
  change (∑ k : Fin (n + 1), (fun i : ℕ => w.choose i * b.choose (n - i)) k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => w.choose i * b.choose (n - i)) (n + 1)]
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

noncomputable def hypergeometric (w b n : ℕ) (hn : n ≤ w + b) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun k => (urnWeight w b n k : ℝ≥0∞) / ((w + b).choose n : ℝ≥0∞)) (by
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, ← Nat.cast_sum, urn_weights_total, ENNReal.inv_mul_cancel]
    · exact_mod_cast (Nat.choose_pos hn).ne'
    · exact ENNReal.natCast_ne_top _)

theorem hypergeometric_mass (w b n : ℕ) (hn : n ≤ w + b) (k : Fin (n + 1)) :
    hypergeometric w b n hn k = (urnWeight w b n k : ℝ≥0∞) / ((w + b).choose n : ℝ≥0∞) :=
  rfl

end Hypergeometric

section CDF

theorem cdf_event (P : Measure ℝ) [IsProbabilityMeasure P] (x : ℝ) :
    cdf P x = P.real (Iic x) :=
  cdf_eq_real P x

theorem cdf_bounds (P : Measure ℝ) (x : ℝ) : 0 ≤ cdf P x ∧ cdf P x ≤ 1 :=
  ⟨cdf_nonneg P x, cdf_le_one P x⟩

theorem cdf_interval_mass (P : Measure ℝ) [IsProbabilityMeasure P] {a b : ℝ}
    (h : a ≤ b) : P.real (Ioc a b) = cdf P b - cdf P a := by
  have he := (cdf P).measure_Ioc a b
  rw [measure_cdf P] at he
  exact (congrArg ENNReal.toReal he).trans
    (ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf P h)))

theorem cdf_monotone (P : Measure ℝ) : Monotone (cdf P) :=
  monotone_cdf P

theorem cdf_right_continuous (P : Measure ℝ) (x : ℝ) :
    ContinuousWithinAt (cdf P) (Ici x) x :=
  (cdf P).right_continuous x

theorem cdf_lower_limit (P : Measure ℝ) : Tendsto (cdf P) atBot (𝓝 0) :=
  tendsto_cdf_atBot P

theorem cdf_upper_limit (P : Measure ℝ) : Tendsto (cdf P) atTop (𝓝 1) :=
  tendsto_cdf_atTop P

theorem cdf_determines_law (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : cdf P = cdf Q) : P = Q :=
  Measure.eq_of_cdf P Q h

end CDF
end BlitzsteinHwang.Chapter03
