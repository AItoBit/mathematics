import Mathlib.Probability.Distributions.Poisson
import Mathlib.Tactic

open ProbabilityTheory
open scoped BigOperators NNReal

namespace Ross.Chapter10

theorem poisson_size_bias_mass (r : ℝ≥0) (n : ℕ) :
    (n + 1 : ℝ) * poissonPMFReal r (n + 1) = (r : ℝ) * poissonPMFReal r n := by
  simp only [poissonPMFReal, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  ring

/-- Problem 10.4, formulated as an equality of expectations of the
Poisson mass function. Summability on the shifted side suffices. -/
theorem poisson_size_bias (r : ℝ≥0) (g : ℕ → ℝ)
    (h : Summable (fun n => poissonPMFReal r n * g (n + 1))) :
    (∑' n : ℕ, (n : ℝ) * poissonPMFReal r n * g n) =
      (r : ℝ) * ∑' n : ℕ, poissonPMFReal r n * g (n + 1) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) * poissonPMFReal r n * g n
  have he (n : ℕ) : f (n + 1) = (r : ℝ) * (poissonPMFReal r n * g (n + 1)) := by
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one, poisson_size_bias_mass, mul_assoc]
  have hh : Summable f := by
    apply (summable_nat_add_iff 1).mp
    simpa only [he] using h.mul_left (r : ℝ)
  have hz : f 0 = 0 := by simp [f]
  have ht := hh.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, hz, zero_add, he, tsum_mul_left] at ht
  exact ht.symm

/-- The Poisson Stein identity for summable test functions. -/
theorem poisson_stein_identity (r : ℝ≥0) (g : ℕ → ℝ)
    (h : Summable (fun n => poissonPMFReal r n * g (n + 1))) :
    (∑' n : ℕ, (n : ℝ) * poissonPMFReal r n * g n) -
      (r : ℝ) * (∑' n : ℕ, poissonPMFReal r n * g (n + 1)) = 0 :=
  sub_eq_zero.mpr (poisson_size_bias r g h)

/-- For independent Bernoulli trials, the zero-count probability is the
product of the failure probabilities. This bounds its Poisson error. -/
theorem zero_count_error {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ Real.exp (-(∑ i ∈ s, p i)) - ∏ i ∈ s, (1 - p i) ∧
      Real.exp (-(∑ i ∈ s, p i)) - ∏ i ∈ s, (1 - p i) ≤ ∑ i ∈ s, p i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hp := h i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1 :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hp₁ : 0 ≤ Real.exp (-p i) - (1 - p i) := by
      linarith [Real.add_one_le_exp (-p i)]
    have hp₂ : Real.exp (-p i) - (1 - p i) ≤ p i ^ 2 := by
      have hb := Real.abs_exp_sub_one_sub_id_le
        (x := -p i) (by simpa [abs_of_nonneg hp.1] using hp.2)
      have hh := (abs_le.mp hb).2
      nlinarith
    have he₀ : 0 ≤ Real.exp (-(∑ j ∈ s, p j)) := (Real.exp_pos _).le
    have he₁ : Real.exp (-(∑ j ∈ s, p j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j hj => (hs j hj).1))
    obtain ⟨hl, hu⟩ := ih hs
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, neg_add, Real.exp_add]
    have he :
        Real.exp (-p i) * Real.exp (-(∑ j ∈ s, p j)) -
          (1 - p i) * (∏ j ∈ s, (1 - p j)) =
        (Real.exp (-p i) - (1 - p i)) * Real.exp (-(∑ j ∈ s, p j)) +
          (1 - p i) * (Real.exp (-(∑ j ∈ s, p j)) - ∏ j ∈ s, (1 - p j)) := by ring
    rw [he]
    exact ⟨add_nonneg (mul_nonneg hp₁ he₀) (mul_nonneg (by linarith) hl),
      add_le_add ((mul_le_mul_of_nonneg_left he₁ hp₁).trans (by simpa using hp₂))
        ((mul_le_mul_of_nonneg_right (show 1 - p i ≤ 1 by linarith) hl).trans
          (by simpa using hu))⟩

end Ross.Chapter10
