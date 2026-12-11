import Mathlib.Probability.StrongLaw
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace Ross.Chapter07

def walk (X : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, X i

theorem walk_succ (X : ℕ → ℝ) (n : ℕ) :
    walk X (n + 1) = walk X n + X n := Finset.sum_range_succ X n

/-- The pathwise reflection identity used for reversal of increments. -/
theorem reverse_increment_sum (X : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, X (n - 1 - j)) = walk X n := by
  unfold walk
  exact Finset.sum_range_reflect X n

/-- Section 7.1, positive drift from the strong law. -/
theorem walk_positive_drift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hi : Integrable (X 0) μ)
    (hd : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hs : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hm : 0 < ∫ ω, X 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => walk (fun i => X i ω) n) atTop atTop := by
  filter_upwards [strong_law_ae_real X hi hd hs] with ω hω
  have hp : ∀ᶠ n : ℕ in atTop, (∫ ω, X 0 ω ∂μ) / 2 < walk (fun i => X i ω) n / n :=
    hω.eventually (lt_mem_nhds (half_lt_self hm))
  have hN : Tendsto (fun n : ℕ => ((∫ ω, X 0 ω ∂μ) / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hm zero_lt_two)
  refine tendsto_atTop_mono' atTop ?_ hN
  filter_upwards [hp, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  exact ((lt_div_iff₀ (by exact_mod_cast hn' : 0 < (n : ℝ))).mp hn).le

/-- Problem 7.1, the deterministic two-barrier update after release. -/
theorem dam_reflecting_update (x y a C : ℝ) :
    max 0 (min (x + y) C - a) = max 0 (min (x + (y - a)) (C - a)) := by
  congr 1
  rcases le_total (x + y) C with h | h
  · rw [min_eq_left h, min_eq_left (by linarith : x + (y - a) ≤ C - a)]
    ring
  · rw [min_eq_right h, min_eq_right (by linarith : C - a ≤ x + (y - a))]

/-- Section 7.4, Lindley's recursion in terms of the running minimum. -/
def runningMin (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => min (runningMin X n) (walk X (n + 1))

def delay (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max 0 (delay X n + X n)

theorem lindley_reflected_walk (X : ℕ → ℝ) (n : ℕ) :
    delay X n = walk X n - runningMin X n := by
  induction n with
  | zero => simp [delay, runningMin, walk]
  | succ n ih =>
    rw [delay, runningMin, ih, walk_succ]
    rcases le_total (runningMin X n) (walk X n + X n) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith : 0 ≤ walk X n - runningMin X n + X n)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith : walk X n - runningMin X n + X n ≤ 0), sub_self]

/-- Problem 7.9, the sign conclusion from the Jensen bound on the MGF. -/
theorem adjustment_root_positive (θ m : ℝ) (hθ : θ ≠ 0) (hm : m < 0)
    (hJensen : Real.exp (θ * m) ≤ 1) : 0 < θ := by
  rw [Real.exp_le_one_iff] at hJensen
  by_contra! h
  have hp := mul_pos_of_neg_of_neg (lt_of_le_of_ne h hθ) hm
  exact (not_lt_of_ge hJensen) hp

end Ross.Chapter07
