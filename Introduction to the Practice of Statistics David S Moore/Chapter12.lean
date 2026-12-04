import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 12
Moore, McCabe, and Craig, sixth edition, §§12.1–12.2.
Finite one-way ANOVA algebra, contrasts, and Bonferroni control.
Reference critical values are inputs.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace Moore.Statistics.Chapter12

noncomputable section

variable {G : Type*} [Fintype G]

/-- One list of observations per group, indexed by its own sample size. -/
abbrev Observations (sizes : G → ℕ) := (g : G) → Fin (sizes g) → ℝ

variable {sizes : G → ℕ}

def groupMean (y : Observations sizes) (g : G) : ℝ :=
  (∑ i, y g i) / sizes g

def grandMean (y : Observations sizes) : ℝ :=
  (∑ g, ∑ i, y g i) / (∑ g, sizes g : ℕ)

def withinGroupSS (y : Observations sizes) (g : G) : ℝ :=
  ∑ i, (y g i - groupMean y g) ^ 2

def withinSS (y : Observations sizes) : ℝ := ∑ g, withinGroupSS y g

def betweenSS (y : Observations sizes) : ℝ :=
  ∑ g, (sizes g : ℝ) * (groupMean y g - grandMean y) ^ 2

def totalSS (y : Observations sizes) : ℝ :=
  ∑ g, ∑ i, (y g i - grandMean y) ^ 2

omit [Fintype G] in
theorem sum_group_residuals (y : Observations sizes) (g : G) (hg : 0 < sizes g) :
    ∑ i, (y g i - groupMean y g) = 0 := by
  have hn : (sizes g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, groupMean, mul_div_cancel₀ _ hn, sub_self]

/-- §12.1. Total squared variation splits into within and between groups. -/
theorem anova_decomposition (y : Observations sizes) (hsize : ∀ g, 0 < sizes g) :
    totalSS y = withinSS y + betweenSS y := by
  unfold totalSS withinSS betweenSS
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  calc
    _ = ∑ i : Fin (sizes g),
        ((y g i - groupMean y g) ^ 2 + (groupMean y g - grandMean y) ^ 2 +
          (2 * (groupMean y g - grandMean y)) * (y g i - groupMean y g)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_group_residuals y g (hsize g),
        mul_zero, add_zero, Finset.sum_add_distrib]
      simp [withinGroupSS, nsmul_eq_mul]

def groupVariance (y : Observations sizes) (g : G) : ℝ :=
  withinGroupSS y g / ((sizes g - 1 : ℕ) : ℝ)

theorem withinSS_from_group_variances (y : Observations sizes) (hsize : ∀ g, 1 < sizes g) :
    withinSS y = ∑ g, ((sizes g - 1 : ℕ) : ℝ) * groupVariance y g := by
  apply Finset.sum_congr rfl
  intro g _
  have hn : 0 < sizes g - 1 := by have := hsize g; omega
  have hn' : ((sizes g - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [groupVariance, mul_div_cancel₀ _ hn']

def errorDF (sizes : G → ℕ) : ℕ := (∑ g, sizes g) - Fintype.card G

theorem errorDF_eq_sum (sizes : G → ℕ) (h : ∀ g, 0 < sizes g) :
    errorDF sizes = ∑ g, (sizes g - 1) := by
  have he : (∑ g, (sizes g - 1)) + Fintype.card G = ∑ g, sizes g := by
    calc
      _ = ∑ g, (sizes g - 1 + 1) := by simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl fun g _ => by have := h g; omega
  unfold errorDF
  omega

theorem anova_df (sizes : G → ℕ) [Nonempty G] (h : ∀ g, 0 < sizes g) :
    (Fintype.card G - 1) + errorDF sizes = (∑ g, sizes g) - 1 := by
  have hc : 0 < Fintype.card G := Fintype.card_pos
  have hn : Fintype.card G ≤ ∑ g, sizes g := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : G => (1 : ℕ))
      (g := sizes) (fun g _ => h g))
  unfold errorDF
  omega

def pooledVariance (sizes : G → ℕ) (sd : G → ℝ) : ℝ :=
  (∑ g, ((sizes g - 1 : ℕ) : ℝ) * sd g ^ 2) / errorDF sizes

def mse (y : Observations sizes) : ℝ := withinSS y / errorDF sizes

theorem mse_eq_weighted_variances (y : Observations sizes) (h : ∀ g, 1 < sizes g) :
    mse y = (∑ g, ((sizes g - 1 : ℕ) : ℝ) * groupVariance y g) / errorDF sizes := by
  rw [mse, withinSS_from_group_variances y h]

def anovaF (y : Observations sizes) : ℝ :=
  (betweenSS y / ((Fintype.card G - 1 : ℕ) : ℝ)) / mse y

/-- §12.2. For coefficients summing to zero, a common shift cancels. -/
def contrast (weights means : G → ℝ) : ℝ := ∑ g, weights g * means g

theorem contrast_shift (weights means : G → ℝ) (h : ∑ g, weights g = 0) (a : ℝ) :
    contrast weights (fun g => means g + a) = contrast weights means := by
  simp only [contrast, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h, zero_mul, add_zero]

def contrastSE (sizes : G → ℕ) (weights : G → ℝ) (pooledSD : ℝ) : ℝ :=
  pooledSD * Real.sqrt (∑ g, weights g ^ 2 / sizes g)

def contrastInterval (estimate se critical : ℝ) : Set ℝ :=
  Set.Icc (estimate - critical * se) (estimate + critical * se)

/-- Bonferroni familywise bound for a finite, nonempty family of tests.
The individual bounds are on false rejections, under the relevant law. -/
theorem bonferroni {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [Nonempty J]
    (P : Measure Ω) (falseReject : J → Set Ω) (α : ℝ≥0∞)
    (h : ∀ j, P (falseReject j) ≤ α / Fintype.card J) :
    P (⋃ j, falseReject j) ≤ α := by
  have hn : (Fintype.card J : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ ∑ j, P (falseReject j) := measure_iUnion_fintype_le P falseReject
    _ ≤ ∑ _ : J, α / (Fintype.card J : ℝ≥0∞) := Finset.sum_le_sum fun j _ => h j
    _ = α := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
        ENNReal.div_mul_cancel hn (by simp)]

/-- Example 12.5. Using the printed group deviations, the pooled variance
lies between 326.6 and 326.8. -/
theorem worker_safety_pooled :
    (3266 / 10 : ℝ) < pooledVariance (![448, 91, 51] : Fin 3 → ℕ) ![1827 / 100, 1883 / 100, 1458 / 100] ∧
    pooledVariance (![448, 91, 51] : Fin 3 → ℕ) ![1827 / 100, 1883 / 100, 1458 / 100] < 3268 / 10 := by
  norm_num [pooledVariance, errorDF, Fin.sum_univ_succ]


/-- Example 12.18. Contrast computed with the printed group means. -/
theorem worker_safety_supervisor_contrast :
    contrast (![-1 / 2, -1 / 2, 1] : Fin 3 → ℝ)
      ![7042 / 100, 7121 / 100, 8051 / 100] = 1939 / 200 := by
  norm_num [contrast, Fin.sum_univ_succ]

/-- Example 12.23. With the reported Bonferroni cutoff, both comparisons
with supervisors exceed the threshold, and the other comparison does not. -/
theorem worker_safety_bonferroni :
    |(-38 / 100 : ℝ)| < 213 / 100 ∧
      213 / 100 < |(-378 / 100 : ℝ)| ∧ 213 / 100 < |(-294 / 100 : ℝ)| := by
  norm_num

end
end Moore.Statistics.Chapter12
