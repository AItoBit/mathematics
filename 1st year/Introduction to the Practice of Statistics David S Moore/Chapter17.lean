import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Introduction to the Practice of Statistics — Chapter 17
Moore, McCabe, and Craig, sixth edition, §§17.1–17.4.
Control limits for sample means, standard deviations and proportions,
process capability indices, and selected exercises. Tabulated chart
constants are inputs; the code checks the chart algebra.
-/

namespace Moore.Statistics.Chapter17

noncomputable section

structure Limits where
  lower : ℝ
  center : ℝ
  upper : ℝ

def threeSigma (center spread : ℝ) : Limits :=
  ⟨center - 3 * spread, center, center + 3 * spread⟩

def xbarChart (μ σ : ℝ) (n : ℕ) : Limits :=
  threeSigma μ (σ / Real.sqrt n)

theorem xbar_center (μ σ : ℝ) (n : ℕ) : (xbarChart μ σ n).center = μ := rfl

/-- Increasing the sample size narrows both sides of the mean chart. -/
theorem xbar_limits_narrow (μ σ : ℝ) (hσ : 0 ≤ σ) {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ m) :
    (xbarChart μ σ n).lower ≤ (xbarChart μ σ m).lower ∧
      (xbarChart μ σ m).upper ≤ (xbarChart μ σ n).upper := by
  have h : σ / Real.sqrt (m : ℝ) ≤ σ / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_left hσ (Real.sqrt_pos.2 (by exact_mod_cast hn))
      (Real.sqrt_le_sqrt (by exact_mod_cast hnm))
  change μ - 3 * (σ / Real.sqrt n) ≤ μ - 3 * (σ / Real.sqrt m) ∧
    μ + 3 * (σ / Real.sqrt m) ≤ μ + 3 * (σ / Real.sqrt n)
  constructor <;> linarith

def outside (limits : Limits) (value : ℝ) : Prop :=
  value < limits.lower ∨ limits.upper < value

/-- Changing units by a positive scale and shift preserves chart signals. -/
theorem threeSigma_units (center spread value scale shift : ℝ) (hs : 0 < scale) :
    outside (threeSigma (scale * center + shift) (scale * spread)) (scale * value + shift) ↔
      outside (threeSigma center spread) value := by
  change (scale * value + shift < scale * center + shift - 3 * (scale * spread) ∨
    scale * center + shift + 3 * (scale * spread) < scale * value + shift) ↔ _
  have hl : scale * value + shift < scale * center + shift - 3 * (scale * spread) ↔
      value < center - 3 * spread := by
    rw [show scale * center + shift - 3 * (scale * spread) =
      scale * (center - 3 * spread) + shift by ring, add_lt_add_iff_right,
      mul_lt_mul_iff_of_pos_left hs]
  have hu : scale * center + shift + 3 * (scale * spread) < scale * value + shift ↔
      center + 3 * spread < value := by
    rw [show scale * center + shift + 3 * (scale * spread) =
      scale * (center + 3 * spread) + shift by ring, add_lt_add_iff_right,
      mul_lt_mul_iff_of_pos_left hs]
  exact or_congr hl hu

/-- The s chart from tabulated c₄, B₅, B₆; use B₅ = 0 where the
lower limit is truncated. -/
def sChart (σ c4 b5 b6 : ℝ) : Limits := ⟨b5 * σ, c4 * σ, b6 * σ⟩

/-- Phase I estimate from the average subgroup standard deviation. -/
def estimateSigma (meanSD c4 : ℝ) : ℝ := meanSD / c4

theorem estimated_sChart_center (meanSD c4 b5 b6 : ℝ) (hc : c4 ≠ 0) :
    (sChart (estimateSigma meanSD c4) c4 b5 b6).center = meanSD :=
  mul_div_cancel₀ _ hc

/-- Example 17.7, mesh tension, with the tabulated constants for n=4. -/
theorem mesh_s_limits :
    (sChart 43 (9213 / 10000) 0 (2088 / 1000)).lower = 0 ∧
    (sChart 43 (9213 / 10000) 0 (2088 / 1000)).center = 396159 / 10000 ∧
    (sChart 43 (9213 / 10000) 0 (2088 / 1000)).upper = 11223 / 125 := by
  norm_num [sChart]

/-- Process capability against specification limits, not chart limits. -/
def cp (lsl usl σ : ℝ) : ℝ := (usl - lsl) / (6 * σ)

/-- Moore's convention sets Cpk to zero outside specifications. -/
def cpk (lsl usl μ σ : ℝ) : ℝ :=
  max 0 (min (μ - lsl) (usl - μ) / (3 * σ))

theorem cpk_le_cp {lsl usl μ σ : ℝ} (h : lsl ≤ usl) (hσ : 0 < σ) :
    cpk lsl usl μ σ ≤ cp lsl usl σ := by
  have hd : 0 < 3 * σ := by positivity
  unfold cpk cp
  apply max_le
  · exact div_nonneg (sub_nonneg.mpr h) (by positivity)
  · apply (div_le_iff₀ hd).mpr
    have he : (usl - lsl) / (6 * σ) * (3 * σ) = (usl - lsl) / 2 := by
      field_simp
      ring
    rw [he]
    linarith [min_le_left (μ - lsl) (usl - μ), min_le_right (μ - lsl) (usl - μ)]

theorem cpk_centered {lsl usl σ : ℝ} (h : lsl ≤ usl) (hσ : 0 < σ) :
    cpk lsl usl ((lsl + usl) / 2) σ = cp lsl usl σ := by
  have hl : (lsl + usl) / 2 - lsl = (usl - lsl) / 2 := by ring
  have hu : usl - (lsl + usl) / 2 = (usl - lsl) / 2 := by ring
  have hnon : 0 ≤ (usl - lsl) / 2 / (3 * σ) :=
    div_nonneg (div_nonneg (sub_nonneg.mpr h) (by norm_num)) (by positivity)
  rw [cpk, hl, hu, min_self, max_eq_right hnon, cp]
  ring

theorem cpk_outside {lsl usl μ σ : ℝ} (hσ : 0 < σ)
    (h : μ < lsl ∨ usl < μ) : cpk lsl usl μ σ = 0 := by
  unfold cpk
  apply max_eq_left
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rcases h with h | h
  · exact (min_le_left _ _).trans (sub_nonpos.mpr h.le)
  · exact (min_le_right _ _).trans (sub_nonpos.mpr h.le)


/-- Exercise 17.5. Exact mean-chart limits in seconds. -/
theorem sandwich_six_orders :
    (xbarChart 168 30 6).lower = 168 - 90 / Real.sqrt 6 ∧
    (xbarChart 168 30 6).upper = 168 + 90 / Real.sqrt 6 := by
  simp only [xbarChart, threeSigma, Nat.cast_ofNat]
  constructor <;> ring

/-- Example 17.10. Of the 512 equally likely side sequences for a fixed
block of nine independent fair sides, two are constant. -/
theorem fixed_nine_same_side :
    Fintype.card (Fin 9 → Bool) = 512 ∧ (2 / 512 : ℚ) = 1 / 256 := by
  norm_num [Fintype.card_fun]
/-- Exercise 17.6(a), four orders rather than six. -/
theorem sandwich_four_orders :
    (xbarChart 168 30 4).lower = 123 ∧
    (xbarChart 168 30 4).center = 168 ∧ (xbarChart 168 30 4).upper = 213 := by
  norm_num [xbarChart, threeSigma]

/-- Example 17.17, with the printed viscosity estimates. -/
theorem viscosity_capability :
    cp 40 50 (85 / 100) = 100 / 51 ∧ cpk 40 50 (487 / 10) (85 / 100) = 26 / 51 := by
  norm_num [cp, cpk, min_def, max_def]

/-- Exercise 17.52. One common set of specifications and scale gives
the three requested capability-index pairs. -/
theorem capability_exercise :
    cp 0 12 1 = 2 ∧ cpk 0 12 0 1 = 0 ∧
      cpk 0 12 (9 / 4) 1 = 3 / 4 ∧ cpk 0 12 (9 / 2) 1 = 3 / 2 := by
  norm_num [cp, cpk, min_def, max_def]

/-- Lower limits below zero are truncated as in §17.4's exercises. -/
def pChart (p : ℝ) (n : ℕ) : Limits :=
  let limits := threeSigma p (Real.sqrt (p * (1 - p) / n))
  {limits with lower := max 0 limits.lower}

theorem pChart_lower_nonnegative (p : ℝ) (n : ℕ) : 0 ≤ (pChart p n).lower :=
  le_max_left _ _

/-- Exercise 17.69(a). Pool successes over all invoice opportunities. -/
theorem unpaid_invoices :
    10 * 2875 = (28750 : ℕ) ∧ (960 / (10 * 2875) : ℝ) = 96 / 2875 := by norm_num

/-- Exercise 17.70, the lower limit is zero after truncation. -/
theorem baggage_lower_limit : (pChart (1 / 200) 1000).lower = 0 := by
  apply max_eq_left
  change 1 / 200 - 3 * Real.sqrt ((1 / 200) * (1 - 1 / 200) / 1000) ≤ 0
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ (1 / 200) * (1 - 1 / 200) / 1000 by norm_num)
  have hp := Real.sqrt_nonneg ((1 / 200 : ℝ) * (1 - 1 / 200) / 1000)
  nlinarith

end
end Moore.Statistics.Chapter17
