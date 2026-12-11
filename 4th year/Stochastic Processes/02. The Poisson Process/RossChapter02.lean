import Mathlib.Probability.Distributions.Poisson
import Mathlib.Tactic

open ProbabilityTheory
open scoped BigOperators NNReal

namespace Ross.Chapter02

theorem poisson_normalized (r : ℝ≥0) : HasSum (poissonPMFReal r) 1 :=
  poissonPMFRealSum r

theorem no_arrival (r : ℝ≥0) : poissonPMFReal r 0 = Real.exp (-(r : ℝ)) := by
  simp [poissonPMFReal]

/-- Problem 2.2(a), for the Poisson count law with constant rate. -/
theorem no_arrival_add (r : ℝ≥0) (s t : ℝ≥0) :
    poissonPMFReal (r * (s + t)) 0 =
      poissonPMFReal (r * s) 0 * poissonPMFReal (r * t) 0 := by
  simp only [no_arrival, NNReal.coe_mul, NNReal.coe_add, mul_add, neg_add, Real.exp_add]

theorem interarrival_survival_ratio (r s t : ℝ) :
    Real.exp (-(r * (s + t))) / Real.exp (-(r * s)) = Real.exp (-(r * t)) := by
  rw [mul_add, neg_add, Real.exp_add, mul_comm, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

private theorem poisson_product (a b : ℝ≥0) {n k : ℕ} (hk : k ≤ n) :
    poissonPMFReal a k * poissonPMFReal b (n - k) =
      Real.exp (-((a : ℝ) + (b : ℝ))) / (n.factorial : ℝ) *
        ((a : ℝ) ^ k * (b : ℝ) ^ (n - k) * (n.choose k : ℝ)) := by
  have h : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  simp only [poissonPMFReal, neg_add, Real.exp_add]
  field_simp
  linear_combination -(Real.exp (-(a : ℝ)) * Real.exp (-(b : ℝ)) *
    (a : ℝ) ^ k * (b : ℝ) ^ (n - k)) * h

/-- Problem 2.5, the convolution identity for the count laws. -/
theorem poisson_superposition_mass (a b : ℝ≥0) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), poissonPMFReal a k * poissonPMFReal b (n - k)) =
      poissonPMFReal (a + b) n := by
  calc
    _ = Real.exp (-((a : ℝ) + (b : ℝ))) / (n.factorial : ℝ) *
        (∑ k ∈ Finset.range (n + 1), (a : ℝ) ^ k * (b : ℝ) ^ (n - k) *
          (n.choose k : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => poisson_product a b (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by rw [← add_pow]; simp only [poissonPMFReal, NNReal.coe_add]; ring

/-- Problem 2.3, the ratio of joint increment mass to total mass. -/
theorem poisson_conditioned_count (a b : ℝ≥0) (h : 0 < a + b) {n k : ℕ} (hk : k ≤ n) :
    poissonPMFReal a k * poissonPMFReal b (n - k) / poissonPMFReal (a + b) n =
      (n.choose k : ℝ) * ((a : ℝ) / (↑(a + b) : ℝ)) ^ k *
        ((b : ℝ) / (↑(a + b) : ℝ)) ^ (n - k) := by
  have hn : (↑(a + b) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [poisson_product a b hk]
  simp only [poissonPMFReal, NNReal.coe_add, div_pow]
  have hp : ((a : ℝ) + (b : ℝ)) ^ n =
      ((a : ℝ) + (b : ℝ)) ^ k * ((a : ℝ) + (b : ℝ)) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hp]
  field_simp [show (a : ℝ) + (b : ℝ) ≠ 0 by exact hn, Real.exp_ne_zero]; ring

/-- The probability generating function of the Poisson law. The power
series converges for every real argument. -/
theorem poisson_pgf (r : ℝ≥0) (z : ℝ) :
    HasSum (fun n : ℕ => poissonPMFReal r n * z ^ n) (Real.exp ((r : ℝ) * (z - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ ((r : ℝ) * z)).mul_left
    (Real.exp (-(r : ℝ)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · funext n
    simp only [poissonPMFReal, mul_pow, div_eq_mul_inv]
    ring
  · congr 1
    ring

end Ross.Chapter02
