import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace HillierLieberman.Chapter16

def IsStochastic {S : Type*} [Fintype S] (P : S → S → ℚ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def compose {S : Type*} [Fintype S] (P Q : S → S → ℚ) (i j : S) : ℚ :=
  ∑ k, P i k * Q k j

/-- Chapman–Kolmogorov composition preserves nonnegative entries and row sums. -/
theorem compose_isStochastic {S : Type*} [Fintype S] {P Q : S → S → ℚ}
    (hP : IsStochastic P) (hQ : IsStochastic Q) :
    IsStochastic (compose P Q) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hP.1 i k) (hQ.1 k j)
  · intro i
    unfold compose
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.2, mul_one]
    exact hP.2 i

def IsStationary {S : Type*} [Fintype S] (P : S → S → ℚ) (p : S → ℚ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ j, (∑ i, p i * P i j) = p j

def weather : Fin 2 → Fin 2 → ℚ :=
  ![![4 / 5, 1 / 5], ![3 / 5, 2 / 5]]

theorem weather_stochastic : IsStochastic weather := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [weather]
  · intro i
    fin_cases i <;> norm_num [weather, Fin.sum_univ_succ]

def weatherTwoStep : Fin 2 → Fin 2 → ℚ :=
  ![![19 / 25, 6 / 25], ![18 / 25, 7 / 25]]

theorem weather_two_step (i j : Fin 2) : compose weather weather i j = weatherTwoStep i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [weather, weatherTwoStep, compose, Fin.sum_univ_succ]

/-- State 0 is dry and state 1 is rain. This order follows the transition
matrix and balance equations; the displayed pair in Section 16.5 is reversed. -/
def weatherStationary : Fin 2 → ℚ := ![3 / 4, 1 / 4]

theorem weather_stationary : IsStationary weather weatherStationary := by
  refine ⟨?_, by norm_num [weatherStationary, Fin.sum_univ_succ], ?_⟩
  · intro i
    fin_cases i <;> norm_num [weatherStationary]
  · intro j
    fin_cases j <;> norm_num [weather, weatherStationary, Fin.sum_univ_succ]

theorem weather_stationary_unique (p : Fin 2 → ℚ) (h : IsStationary weather p) :
    p = weatherStationary := by
  have hn := h.2.1
  have hbal := h.2.2 0
  norm_num [weather, Fin.sum_univ_succ] at hn hbal
  funext i
  fin_cases i <;> norm_num [weatherStationary] <;> linarith

/-- The interior one-step equations of the second gambling example. -/
def GamblingHarmonic (f : Fin 5 → ℚ) : Prop :=
  f 1 = (2 / 3) * f 0 + (1 / 3) * f 2 ∧
  f 2 = (2 / 3) * f 1 + (1 / 3) * f 3 ∧
  f 3 = (2 / 3) * f 2 + (1 / 3) * f 4

def absorbAtZero : Fin 5 → ℚ := ![1, 14 / 15, 4 / 5, 8 / 15, 0]
def absorbAtFour : Fin 5 → ℚ := ![0, 1 / 15, 1 / 5, 7 / 15, 1]

theorem gamble_zero_equations :
    GamblingHarmonic absorbAtZero ∧ absorbAtZero 0 = 1 ∧ absorbAtZero 4 = 0 := by
  norm_num [GamblingHarmonic, absorbAtZero]

theorem gamble_four_equations :
    GamblingHarmonic absorbAtFour ∧ absorbAtFour 0 = 0 ∧ absorbAtFour 4 = 1 := by
  norm_num [GamblingHarmonic, absorbAtFour]

theorem gamble_absorption_from_two (f g : Fin 5 → ℚ)
    (hf : GamblingHarmonic f) (hf0 : f 0 = 1) (hf4 : f 4 = 0)
    (hg : GamblingHarmonic g) (hg0 : g 0 = 0) (hg4 : g 4 = 1) :
    f 2 = 4 / 5 ∧ g 2 = 1 / 5 := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨hg1, hg2, hg3⟩ := hg
  constructor <;> linarith

def repairGenerator : Fin 3 → Fin 3 → ℚ :=
  ![![-2, 2, 0], ![2, -3, 1], ![0, 2, -2]]

def repairStationary : Fin 3 → ℚ := ![2 / 5, 2 / 5, 1 / 5]

def InGeneratorBalance {S : Type*} [Fintype S] (Q : S → S → ℚ) (p : S → ℚ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ j, (∑ i, p i * Q i j) = 0

theorem repair_stationary : InGeneratorBalance repairGenerator repairStationary := by
  refine ⟨?_, by norm_num [repairStationary, Fin.sum_univ_succ], ?_⟩
  · intro i
    fin_cases i <;> norm_num [repairStationary]
  · intro j
    fin_cases j <;> norm_num [repairGenerator, repairStationary, Fin.sum_univ_succ]

theorem repair_stationary_unique (p : Fin 3 → ℚ)
    (h : InGeneratorBalance repairGenerator p) : p = repairStationary := by
  have hn := h.2.1
  have h0 := h.2.2 0
  have h2 := h.2.2 2
  norm_num [repairGenerator, Fin.sum_univ_succ] at hn h0 h2
  funext i
  fin_cases i <;> norm_num [repairStationary] <;> linarith

end HillierLieberman.Chapter16
