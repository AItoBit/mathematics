import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 8
Moore, McCabe, and Craig, sixth edition, §§8.1–8.2.
The normal-approximation formulas use tabulated critical values as inputs.
-/

namespace Moore.Statistics.Chapter08

noncomputable section

structure Sample where
  successes : ℕ
  size : ℕ
  valid : successes ≤ size

namespace Sample

def proportion (s : Sample) : ℝ := (s.successes : ℝ) / s.size

/-- Add k pseudo-successes and k pseudo-failures. -/
def adjusted (s : Sample) (k : ℕ) : Sample :=
  ⟨s.successes + k, s.size + 2 * k, by have := s.valid; omega⟩

/-- Single-proportion plus four adds two successes and two failures. -/
def plusFour (s : Sample) : Sample := s.adjusted 2

theorem proportion_bounds (s : Sample) (hn : 0 < s.size) :
    0 ≤ s.proportion ∧ s.proportion ≤ 1 := by
  unfold proportion
  have hn' : (0 : ℝ) < s.size := by exact_mod_cast hn
  exact ⟨div_nonneg (by positivity) hn'.le,
    (div_le_one hn').2 (by exact_mod_cast s.valid)⟩

theorem adjusted_proportion_strict (s : Sample) {k : ℕ} (hk : 0 < k) :
    0 < (s.adjusted k).proportion ∧ (s.adjusted k).proportion < 1 := by
  have hp : 0 < s.successes + k := by omega
  have hn : 0 < s.size + 2 * k := by omega
  have hi : s.successes + k < s.size + 2 * k := by have := s.valid; omega
  have hn' : (0 : ℝ) < (↑(s.size + 2 * k) : ℝ) := by exact_mod_cast hn
  unfold adjusted proportion
  exact ⟨div_pos (by exact_mod_cast hp) hn', (div_lt_one hn').2 (by exact_mod_cast hi)⟩

def pool (a b : Sample) : Sample :=
  ⟨a.successes + b.successes, a.size + b.size, Nat.add_le_add a.valid b.valid⟩

theorem pooled_proportion (a b : Sample) (ha : 0 < a.size) (hb : 0 < b.size) :
    (a.pool b).proportion =
      ((a.size : ℝ) * a.proportion + (b.size : ℝ) * b.proportion) / (a.size + b.size) := by
  have ha' : (a.size : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.size : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp [proportion, pool, ha', hb', mul_div_cancel₀]

end Sample

def samplingVariance (p : ℝ) (n : ℕ) : ℝ := p * (1 - p) / n

def standardError (p : ℝ) (n : ℕ) : ℝ := Real.sqrt (samplingVariance p n)

def normalInterval (estimate error critical : ℝ) : Set ℝ :=
  Set.Icc (estimate - critical * error) (estimate + critical * error)

def waldInterval (s : Sample) (critical : ℝ) : Set ℝ :=
  normalInterval s.proportion (standardError s.proportion s.size) critical

def plusFourInterval (s : Sample) (critical : ℝ) : Set ℝ :=
  waldInterval s.plusFour critical

/-- The null value determines the denominator in the one-proportion z test. -/
def oneProportionZ (s : Sample) (p₀ : ℝ) : ℝ :=
  (s.proportion - p₀) / standardError p₀ s.size

/-- Switching the success label reverses the one-proportion statistic. -/
theorem complement_z (phat p₀ : ℝ) (n : ℕ) :
    ((1 - phat) - (1 - p₀)) / standardError (1 - p₀) n =
      -((phat - p₀) / standardError p₀ n) := by
  have he : samplingVariance (1 - p₀) n = samplingVariance p₀ n := by
    unfold samplingVariance
    ring
  simp only [standardError, he, ← neg_div]
  congr 1
  ring

theorem bernoulli_variance_max (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

theorem standardError_max (p : ℝ) {n : ℕ} (hn : 0 < n) :
    standardError p n ≤ standardError (1 / 2) n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply Real.sqrt_le_sqrt
  unfold samplingVariance
  apply div_le_div_of_nonneg_right _ hn'.le
  norm_num
  exact bernoulli_variance_max p

/-- The planning rule uses the upper bound attained at p = 1/2. -/
theorem conservative_margin {critical target : ℝ} {n : ℕ}
    (hc : 0 < critical) (ht : 0 < target) (hn : 0 < n)
    (hsize : (critical / target) ^ 2 / 4 ≤ (n : ℝ)) (p : ℝ) :
    critical * standardError p n ≤ target := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (1 / 4 : ℝ) / n ≤ (target / critical) ^ 2 := by
    have h := (div_le_iff₀ (show (0 : ℝ) < 4 by norm_num)).mp hsize
    rw [div_pow] at h ⊢
    have h' := (div_le_iff₀ (sq_pos_of_pos ht)).mp h
    apply (div_le_div_iff₀ hn' (sq_pos_of_pos hc)).mpr
    nlinarith
  have hs : standardError (1 / 2) n ≤ target / critical := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(div_pos ht hc).le, ?_⟩
    have hquarter : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
    simpa only [samplingVariance, hquarter] using he
  have h := (standardError_max p hn).trans hs
  exact (le_div_iff₀' hc).mp h

/-- Example 8.2. -/
theorem equol_plus_four :
    (Sample.plusFour ⟨4, 12, by decide⟩).proportion = 3 / 8 := by
  norm_num [Sample.plusFour, Sample.adjusted, Sample.proportion]

/-- Example 8.6. A 3% margin with critical value 1.96 requires rounding up. -/
theorem student_survey_size :
    ⌈((196 / 100 : ℝ) / (3 / 100)) ^ 2 / 4⌉₊ = 1068 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    norm_num
  · exact (Nat.add_one_le_ceil_iff (n := 1067)).mpr (by norm_num)

def difference (a b : Sample) : ℝ := a.proportion - b.proportion

def unpooledSE (a b : Sample) : ℝ :=
  Real.sqrt (samplingVariance a.proportion a.size + samplingVariance b.proportion b.size)

/-- For two proportions, plus four adds one success and one failure to each sample. -/
def plusFourDifferenceInterval (a b : Sample) (critical : ℝ) : Set ℝ :=
  normalInterval (difference (a.adjusted 1) (b.adjusted 1))
    (unpooledSE (a.adjusted 1) (b.adjusted 1)) critical

def pooledSE (a b : Sample) : ℝ :=
  let p := (a.pool b).proportion
  Real.sqrt (p * (1 - p) * ((a.size : ℝ)⁻¹ + (b.size : ℝ)⁻¹))

def twoProportionZ (a b : Sample) : ℝ := difference a b / pooledSE a b

theorem pooledSE_swap (a b : Sample) : pooledSE a b = pooledSE b a := by
  simp only [pooledSE, Sample.pool, Sample.proportion]
  rw [Nat.add_comm a.successes, Nat.add_comm a.size, add_comm ((a.size : ℝ)⁻¹)]

theorem twoProportionZ_swap (a b : Sample) : twoProportionZ b a = -twoProportionZ a b := by
  rw [twoProportionZ, twoProportionZ, pooledSE_swap b a, difference, difference, ← neg_div, neg_sub]

/-- Example 8.11. Exact pooled proportion from the two study groups. -/
theorem binge_drinking_pooled :
    (Sample.pool ⟨1392, 5348, by decide⟩ ⟨1748, 8471, by decide⟩).proportion = 3140 / 13819 := by
  norm_num [Sample.pool, Sample.proportion]

/-- Example 8.10. The adjusted difference for high Tanner scores (4 or 5). -/
theorem tanner_plus_four_difference :
    difference ((⟨4, 12, by decide⟩ : Sample).adjusted 1)
      ((⟨3, 12, by decide⟩ : Sample).adjusted 1) = 1 / 14 := by
  norm_num [difference, Sample.adjusted, Sample.proportion]

def relativeRisk (exposed reference : Sample) : ℝ :=
  exposed.proportion / reference.proportion

/-- Example 8.12. The reported relative risk before rounding. -/
theorem binge_drinking_relative_risk :
    relativeRisk ⟨1392, 5348, by decide⟩ ⟨1748, 8471, by decide⟩ = 736977 / 584269 := by
  norm_num [relativeRisk, Sample.proportion]

end
end Moore.Statistics.Chapter08
