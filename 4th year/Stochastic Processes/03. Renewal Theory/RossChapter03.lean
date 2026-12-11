import Mathlib.Probability.Distributions.Poisson
import Mathlib.Tactic

open Filter
open scoped BigOperators Topology

namespace Ross.Chapter03

/-- Renewal epochs, with the zeroth epoch at time zero. -/
def epoch (X : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, X i

theorem epoch_succ (X : ℕ → ℝ) (n : ℕ) :
    epoch X (n + 1) = epoch X n + X n := Finset.sum_range_succ X n

theorem epoch_monotone (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) :
    Monotone (epoch X) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [epoch_succ]
  exact le_add_of_nonneg_right (hX n)

/-- Problem 3.1. With N the last epoch by t, the correct inequalities
use ≤ at arrival and < before the next arrival. -/
theorem count_epoch_equivalences (S : ℕ → ℝ) (hS : Monotone S)
    (N n : ℕ) (t : ℝ) (h₀ : S N ≤ t) (h₁ : t < S (N + 1)) :
    (n ≤ N ↔ S n ≤ t) ∧ (N < n ↔ t < S n) ∧
      (N = n ↔ S n ≤ t ∧ t < S (n + 1)) := by
  have h (j : ℕ) : j ≤ N ↔ S j ≤ t := by
    constructor
    · exact fun hj => (hS hj).trans h₀
    · intro hj
      by_contra! hj'
      exact (not_le_of_gt (h₁.trans_le (hS hj'))) hj
  refine ⟨h n, ?_, ?_⟩
  · simpa only [not_le] using not_congr (h n)
  · rw [← h n, ← not_le, ← h (n + 1)]
    omega

/-- Problem 3.2: summing survival probabilities of the shifted geometric
count, given independent survival probability p at each renewal. -/
theorem defective_renewal_tail_mean {p : ℝ} (hp : 0 ≤ p) (hq : p < 1) :
    (∑' n : ℕ, p ^ n) = 1 / (1 - p) := by
  rw [tsum_geometric_of_abs_lt_one (by simpa [abs_of_nonneg hp]), one_div]

/-- Problem 3.7: summing the uniform-interarrival simplex probabilities
tⁿ/n! for n≥1. The simplex probability formula is used as the input. -/
theorem uniform_renewal_sum (t : ℝ) :
    (∑' n : ℕ, t ^ (n + 1) / ((n + 1).factorial : ℝ)) = Real.exp t - 1 := by
  have h := NormedSpace.expSeries_div_hasSum_exp ℝ t
  rw [Real.exp_eq_exp_ℝ] 
  have hs := h.summable
  have ht := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at ht
  rw [h.tsum_eq] at ht
  linarith

/-- Renewal-reward limiting ratio once the time and reward averages per cycle
converge and the cycle count tends to infinity. -/
theorem renewal_reward_ratio (T R : ℕ → ℝ) (N : ℝ → ℕ) {m r : ℝ} (hm : m ≠ 0)
    (ht : Tendsto T atTop (𝓝 m)) (hr : Tendsto R atTop (𝓝 r))
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun t => R (N t) / T (N t)) atTop (𝓝 (r / m)) :=
  (hr.comp hN).div (ht.comp hN) hm

/-- Inverting the convergence of average epoch times gives the long-run
renewal rate, once the count and epoch bracket are specified. -/
theorem renewal_rate_from_epoch_limit (S : ℕ → ℝ) (N : ℝ → ℕ) {m : ℝ} (hm : 0 < m)
    (hS : Tendsto (fun n : ℕ => S n / (n : ℝ)) atTop (𝓝 m))
    (hN : Tendsto N atTop atTop)
    (hb : ∀ t, S (N t) ≤ t ∧ t < S (N t + 1)) :
    Tendsto (fun t => (N t : ℝ) / t) atTop (𝓝 (1 / m)) := by
  have hp : ∀ᶠ t in (atTop : Filter ℝ), 0 < N t :=
    hN.eventually (eventually_gt_atTop 0)
  have hc : Tendsto (fun t => (N t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hi : Tendsto (fun t => (1 : ℝ) / (N t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc
  have hf : Tendsto (fun t => 1 + 1 / (N t : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hi
  have hUpper : Tendsto (fun t => S (N t + 1) / (N t : ℝ)) atTop (𝓝 m) := by
    have h := (hS.comp ((tendsto_add_atTop_nat 1).comp hN)).mul hf
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [hp] with t ht
    have hn : (N t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    field_simp
  have hmid : Tendsto (fun t => t / (N t : ℝ)) atTop (𝓝 m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hS.comp hN) hUpper
    · filter_upwards [hp] with t ht
      exact div_le_div_of_nonneg_right (hb t).1 (by positivity)
    · filter_upwards [hp] with t ht
      exact div_le_div_of_nonneg_right (hb t).2.le (by positivity)
  simpa only [one_div, inv_div] using hmid.inv₀ hm.ne'

end Ross.Chapter03
