import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

open scoped BigOperators Matrix
namespace Ross.Chapter04

variable {S : Type*} [Fintype S]

def RowStochastic (P : Matrix S S ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

theorem stochastic_mul {P Q : Matrix S S ℝ} (hP : RowStochastic P) (hQ : RowStochastic Q) :
    RowStochastic (P * Q) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hP.1 i k) (hQ.1 k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.2, mul_one]
    exact hP.2 i

theorem stochastic_pow [DecidableEq S] {P : Matrix S S ℝ} (hP : RowStochastic P) (n : ℕ) :
    RowStochastic (P ^ n) := by
  induction n with
  | zero =>
    classical
    refine ⟨?_, fun i => by simp [Matrix.one_apply]⟩
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ n ih => simpa only [pow_succ] using stochastic_mul ih hP

/-- The Chapman–Kolmogorov equation for the transition powers. -/
theorem chapman_kolmogorov [DecidableEq S] (P : Matrix S S ℝ) (m n : ℕ) (i j : S) :
    (P ^ (m + n)) i j = ∑ k, (P ^ m) i k * (P ^ n) k j := by
  rw [pow_add, Matrix.mul_apply]

/-- Detailed balance implies stationarity. -/
theorem detailed_balance_stationary {P : Matrix S S ℝ} (hP : RowStochastic P) (π : S → ℝ)
    (h : ∀ i j, π i * P i j = π j * P j i) (j : S) :
    (∑ i, π i * P i j) = π j := by
  simp_rw [h]
  rw [← Finset.mul_sum, hP.2, mul_one]

/-- Problem 4.1: the inventory update before and after demand. -/
def stockAfterDemand (s S x d : ℕ) : ℕ := (if x < s then S else x) - d

theorem inventory_zero_iff (s S x d : ℕ) :
    stockAfterDemand s S x d = 0 ↔ (if x < s then S else x) ≤ d :=
  Nat.sub_eq_zero_iff_le

theorem inventory_positive_state_iff (s S x d j : ℕ) (hj : 0 < j) :
    stockAfterDemand s S x d = j ↔ d + j = (if x < s then S else x) := by
  unfold stockAfterDemand
  omega

/-- Transition mass for finitely supported daily demand. -/
def inventoryTransition (D : Finset ℕ) (p : ℕ → ℝ) (s S x j : ℕ) : ℝ :=
  ∑ d ∈ D, if stockAfterDemand s S x d = j then p d else 0

theorem inventory_transition_zero (D : Finset ℕ) (p : ℕ → ℝ) (s S x : ℕ) :
    inventoryTransition D p s S x 0 =
      ∑ d ∈ D, if (if x < s then S else x) ≤ d then p d else 0 := by
  simp only [inventoryTransition, inventory_zero_iff]

theorem inventory_transition_positive (D : Finset ℕ) (p : ℕ → ℝ) (s S x j : ℕ)
    (hj : 0 < j) (h : j ≤ (if x < s then S else x)) :
    inventoryTransition D p s S x j =
      if (if x < s then S else x) - j ∈ D then p ((if x < s then S else x) - j) else 0 := by
  have he (d : ℕ) : stockAfterDemand s S x d = j ↔ d = (if x < s then S else x) - j := by
    rw [inventory_positive_state_iff _ _ _ _ _ hj]
    omega
  simp only [inventoryTransition, he, Finset.sum_ite_eq']

end Ross.Chapter04
