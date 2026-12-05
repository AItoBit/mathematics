import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 5
Moore, McCabe, and Craig, sixth edition. Selected results and examples
from "Sampling Distributions", §§5.1–5.2.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory NNReal ENNReal

namespace Moore.Statistics.Chapter05

section Counts

/-- One pattern of independent Bernoulli trials, recorded by its success positions. -/
noncomputable def successPatternWeight (n : ℕ) (p : ℝ) (s : Finset (Fin n)) : ℝ :=
  p ^ s.card * (1 - p) ^ (n - s.card)

/-- §5.1. Summing the product weights of the patterns with k successes
gives the binomial mass. -/
theorem count_success_weight (n k : ℕ) (p : ℝ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, successPatternWeight n p s) =
      (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by
  calc
    _ = ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        p ^ k * (1 - p) ^ (n - k) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [successPatternWeight, (Finset.mem_powersetCard.mp hs).2]
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

theorem binomial_mass (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) (k : Fin (n + 1)) :
    PMF.binomial p hp n k =
      (n.choose k : ℝ≥0∞) * (p : ℝ≥0∞) ^ (k : ℕ) *
        (1 - (p : ℝ≥0∞)) ^ (n - (k : ℕ)) := by
  rw [PMF.binomial_apply]
  simp [mul_comm, mul_left_comm, mul_assoc]

def binomialMassRat (n k : ℕ) (p : ℚ) : ℚ :=
  (n.choose k : ℚ) * p ^ k * (1 - p) ^ (n - k)

/-- Example 5.4. -/
theorem survey_proportion : (840 / 2000 : ℚ) = 21 / 50 := by norm_num

/-- Example 5.5(a). Probability of exactly one child with type O blood. -/
theorem blood_type_example : binomialMassRat 3 1 (1 / 4) = 27 / 64 := by
  norm_num [binomialMassRat, Nat.choose]

/-- Example 5.16. Exact within the binomial model used to approximate
the auditor's without-replacement sample. The textbook rounds to 0.6597. -/
theorem audit_example :
    binomialMassRat 15 0 (2 / 25) + binomialMassRat 15 1 (2 / 25) =
      614420325200553739877 / 931322574615478515625 := by
  norm_num [binomialMassRat, Nat.choose]

end Counts

section Means

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Arithmetic mean over the chosen observation indices. -/
noncomputable def sampleMean (s : Finset ι) (X : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω

theorem count_mean (s : Finset ι) (X : ι → Ω → ℝ) (m : ℝ)
    (hX : ∀ i ∈ s, Integrable (X i) P)
    (hm : ∀ i ∈ s, P[X i] = m) :
    P[fun ω => ∑ i ∈ s, X i ω] = (s.card : ℝ) * m := by
  rw [integral_finset_sum s hX, Finset.sum_congr rfl hm]
  simp

theorem count_variance (s : Finset ι) (X : ι → Ω → ℝ) (v : ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (hind : Set.Pairwise ↑s fun i j => X i ⟂ᵢ[P] X j)
    (hv : ∀ i ∈ s, variance (X i) P = v) :
    variance (fun ω => ∑ i ∈ s, X i ω) P = (s.card : ℝ) * v := by
  have he : (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i := by
    funext ω
    simp [Finset.sum_apply]
  rw [he, IndepFun.variance_sum hX hind, Finset.sum_congr rfl hv]
  simp

/-- The success count for independent 0–1 observations has variance np(1−p). -/
theorem bernoulli_count_variance [IsProbabilityMeasure P]
    (s : Finset ι) (X : ι → Ω → ℝ) (p : ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (hind : Set.Pairwise ↑s fun i j => X i ⟂ᵢ[P] X j)
    (hm : ∀ i ∈ s, P[X i] = p)
    (hbinary : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) :
    variance (fun ω => ∑ i ∈ s, X i ω) P = (s.card : ℝ) * (p * (1 - p)) := by
  apply count_variance s X _ hX hind
  intro i hi
  have he : X i ^ 2 = X i := by
    funext ω
    rcases hbinary i hi ω with h | h <;> simp [Pi.pow_apply, h]
  rw [variance_eq_sub (hX i hi), he, hm i hi]
  ring

/-- §5.2. A common population mean is preserved by averaging. -/
theorem sampleMean_expectation (s : Finset ι) (hs : s.Nonempty)
    (X : ι → Ω → ℝ) (m : ℝ) (hX : ∀ i ∈ s, Integrable (X i) P)
    (hm : ∀ i ∈ s, P[X i] = m) :
    P[sampleMean s X] = m := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  simp only [sampleMean, integral_const_mul, count_mean s X m hX hm]
  field_simp

/-- §5.2. The variance of the mean is the common variance divided by
the sample size for pairwise independent observations. -/
theorem sampleMean_variance (s : Finset ι) (hs : s.Nonempty) (X : ι → Ω → ℝ) (v : ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (hind : Set.Pairwise ↑s fun i j => X i ⟂ᵢ[P] X j)
    (hv : ∀ i ∈ s, variance (X i) P = v) :
    variance (sampleMean s X) P = v / s.card := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  change variance (fun ω => (s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω) P = _
  rw [variance_const_mul, count_variance s X v hX hind hv]
  field_simp

noncomputable def standardError (σ : ℝ) (n : ℕ) : ℝ := σ / Real.sqrt n

theorem standardError_sq (σ : ℝ) {n : ℕ} (hn : 0 < n) :
    standardError σ n ^ 2 = σ ^ 2 / n := by
  rw [standardError, div_pow, Real.sq_sqrt (by positivity)]

theorem sampleMean_standardError (s : Finset ι) (hs : s.Nonempty)
    (X : ι → Ω → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (hind : Set.Pairwise ↑s fun i j => X i ⟂ᵢ[P] X j)
    (hv : ∀ i ∈ s, variance (X i) P = σ ^ 2) :
    Real.sqrt (variance (sampleMean s X) P) = standardError σ s.card := by
  rw [sampleMean_variance s hs X _ hX hind hv, ← standardError_sq σ hs.card_pos]
  exact Real.sqrt_sq (div_nonneg hσ (Real.sqrt_nonneg _))

/-- Example 5.18. Increasing the sample size from 20 to 80 halves the SE. -/
theorem call_length_standardError :
    standardError (18481 / 100) 20 = 2 * standardError (18481 / 100) 80 := by
  have he : Real.sqrt 80 = 2 * Real.sqrt 20 := by
    rw [show (80 : ℝ) = 4 * 20 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  simp only [standardError, Nat.cast_ofNat]
  rw [he]
  have hn : Real.sqrt 20 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

/-- Independent Gaussian observations with a common law have a Gaussian sum. -/
theorem gaussian_sum [IsProbabilityMeasure P]
    (s : Finset ι) (X : ι → Ω → ℝ) (m : ℝ) (v : ℝ≥0)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = gaussianReal m v) :
    P.map (∑ i ∈ s, X i) = gaussianReal (s.card * m) (s.card * v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, gaussianReal_zero_var]
    change P.map (fun _ : Ω => (0 : ℝ)) = Measure.dirac 0
    simp [Measure.map_const]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, gaussianReal_add_gaussianReal_of_indepFun
      (hind.indepFun_finset_sum_of_notMem hX hi).symm (hlaw i) ih,
      Finset.card_insert_of_notMem hi]
    push_cast
    congr 1 <;> ring

/-- §5.2. For independent Gaussian observations, the sample mean has an
exact Gaussian distribution with the population mean and variance v/n. -/
theorem gaussian_sampleMean [IsProbabilityMeasure P]
    (s : Finset ι) (hs : s.Nonempty) (X : ι → Ω → ℝ) (m : ℝ) (v : ℝ≥0)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = gaussianReal m v) :
    P.map (sampleMean s X) = gaussianReal m (v / s.card) := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hm : Measurable (∑ i ∈ s, X i) := by
    convert Finset.measurable_sum s (f := X) (fun i _ => hX i) using 1
    funext ω
    simp [Finset.sum_apply]
  have he : sampleMean s X = ((s.card : ℝ)⁻¹ * ·) ∘ (∑ i ∈ s, X i) := by
    funext ω
    simp [sampleMean, Finset.sum_apply]
  rw [he, ← Measure.map_map (by fun_prop) hm,
    gaussian_sum s X m v hX hind hlaw, gaussianReal_map_const_mul]
  rw [inv_mul_cancel_left₀ hn]
  congr 1
  apply NNReal.eq
  push_cast
  field_simp

end Means

end Moore.Statistics.Chapter05
