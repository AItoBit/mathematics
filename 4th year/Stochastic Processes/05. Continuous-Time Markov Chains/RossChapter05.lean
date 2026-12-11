import Mathlib.Data.Matrix.Mul
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Tactic

open scoped BigOperators Matrix
namespace Ross.Chapter05

variable {S : Type*} [Fintype S]

def IsGenerator (Q : Matrix S S ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 0

noncomputable def uniformized [DecidableEq S] (Q : Matrix S S ℝ) (ν : ℝ) : Matrix S S ℝ :=
  fun i j => (if i = j then 1 else 0) + Q i j / ν

/-- The discrete transition matrix used by uniformization. -/
theorem uniformized_stochastic [DecidableEq S] {Q : Matrix S S ℝ} (hQ : IsGenerator Q)
    {ν : ℝ} (hν : 0 < ν) (hd : ∀ i, -Q i i ≤ ν) :
    (∀ i j, 0 ≤ uniformized Q ν i j) ∧ ∀ i, ∑ j, uniformized Q ν i j = 1 := by
  constructor
  · intro i j
    by_cases h : i = j
    · subst j
      simp only [uniformized, if_pos rfl, if_true]
      have hh := (le_div_iff₀ hν).2 (show (-1 : ℝ) * ν ≤ Q i i by linarith [hd i])
      linarith
    · simp [uniformized, h, div_nonneg (hQ.1 i j h) hν.le]
  · intro i
    simp only [uniformized, Finset.sum_add_distrib, ← Finset.sum_div, hQ.2, zero_div, add_zero]
    simp

theorem detailed_balance_global_balance {Q : Matrix S S ℝ} (hQ : IsGenerator Q)
    (π : S → ℝ) (h : ∀ i j, π i * Q i j = π j * Q j i) (j : S) :
    ∑ i, π i * Q i j = 0 := by
  simp_rw [h]
  rw [← Finset.mul_sum, hQ.2, mul_zero]

theorem uniformized_balance_iff [DecidableEq S] (Q : Matrix S S ℝ) {ν : ℝ} (hν : ν ≠ 0)
    (π : S → ℝ) (j : S) :
    (∑ i, π i * uniformized Q ν i j) = π j ↔ (∑ i, π i * Q i j) = 0 := by
  simp only [uniformized, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← mul_div_assoc, ← Finset.sum_div]
  rw [add_eq_left, div_eq_zero_iff]
  simp [hν]

/-- Adjacent detailed balance for the birth–death weights. -/
noncomputable def birthDeathWeight (birth μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, birth i / μ (i + 1)

theorem birth_death_balance (birth μ : ℕ → ℝ) (n : ℕ) (h : μ (n + 1) ≠ 0) :
    birthDeathWeight birth μ (n + 1) * μ (n + 1) = birthDeathWeight birth μ n * birth n := by
  unfold birthDeathWeight
  rw [Finset.prod_range_succ, mul_assoc, div_mul_cancel₀ _ h]

/-- Problem 5.21: normalized stationary weights for capacity two. -/
theorem capacity_two_balance (ρ : ℝ) (hρ : 0 ≤ ρ) :
    let Z := 1 + ρ + ρ ^ 2
    (1 / Z + ρ / Z + ρ ^ 2 / Z = 1) ∧
    ((1 / Z) * ρ = ρ / Z) ∧ ((ρ / Z) * ρ = ρ ^ 2 / Z) := by
  dsimp only
  have h : 1 + ρ + ρ ^ 2 ≠ 0 := by positivity
  exact ⟨by field_simp, by ring, by ring⟩

/-- Problem 5.10(b), from Chapman–Kolmogorov and nonnegative off-diagonal contributions. -/
theorem return_supermultiplicative (P : ℝ → Matrix S S ℝ)
    (hP : ∀ t i j, 0 ≤ P t i j)
    (hCK : ∀ t s i j, P (t + s) i j = ∑ k, P t i k * P s k j)
    (i : S) (s t : ℝ) :
    P t i i * P s i i ≤ P (t + s) i i := by
  classical
  rw [hCK]
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hP t i k) (hP s k i)) (Finset.mem_univ i)

omit [Fintype S] in
/-- Problem 5.34(a), conditioning finite stationary mass on a subset. -/
theorem stationary_conditional_mass [DecidableEq S] (B : Finset S) (π : S → ℝ)
    (i : S) (hi : i ∈ B) :
    (∑ j ∈ B, if j = i then π j else 0) / (∑ j ∈ B, π j) =
      π i / (∑ j ∈ B, π j) := by simp [hi]

end Ross.Chapter05
