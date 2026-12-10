import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace HillierLieberman.Chapter19

def continuation {S : Type*} [Fintype S] (row value : S → ℚ) : ℚ :=
  ∑ j, row j * value j

def discountedStep {S : Type*} [Fintype S]
    (δ cost : ℚ) (row value : S → ℚ) : ℚ :=
  cost + δ * continuation row value

/-- A Bellman lower certificate is bounded above by every discounted policy value
that satisfies its fixed-policy equations. -/
theorem discounted_certificate {S : Type*} [Fintype S] [Nonempty S]
    (P : S → S → ℚ) (c v w : S → ℚ) (δ : ℚ)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1)
    (hv : ∀ i, v i ≤ discountedStep δ (c i) (P i) v)
    (hw : ∀ i, w i = discountedStep δ (c i) (P i) w) :
    ∀ i, v i ≤ w i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v i - w i)
    Finset.univ_nonempty
  have hm (j : S) : v j - w j ≤ v i - w i := hi j (Finset.mem_univ j)
  have hsum : (∑ j, P i j * (v j - w j)) ≤ v i - w i := by
    calc
      _ ≤ ∑ j, P i j * (v i - w i) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j) (hn i j)
      _ = _ := by rw [← Finset.sum_mul, hs i, one_mul]
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hstep := hv i
  have heq := hw i
  unfold discountedStep continuation at hstep heq
  have hb : v i - w i ≤ δ * (v i - w i) := by
    linarith [mul_le_mul_of_nonneg_left hsum hδ₀]
  have hle : v i - w i ≤ 0 := by
    by_contra! hpos
    nlinarith [mul_pos (sub_pos.mpr hδ₁) hpos]
  intro j
  linarith [hm j]

abbrev MachineState := Fin 4

inductive Action
  | keep | overhaul | replace
  deriving DecidableEq

def Allowed (i : MachineState) : Action → Prop
  | .keep => i ≠ 3
  | .overhaul => i = 2
  | .replace => i ≠ 0

def machineCost (i : MachineState) : Action → ℚ
  | .keep => ![0, 1, 3, 0] i
  | .overhaul => 4
  | .replace => 6

/-- Rows for inadmissible actions are unused. Costs are in thousands of dollars. -/
def machineRow (i : MachineState) : Action → MachineState → ℚ
  | .keep => ![![0, 7 / 8, 1 / 16, 1 / 16], ![0, 3 / 4, 1 / 8, 1 / 8],
      ![0, 0, 1 / 2, 1 / 2], ![0, 0, 0, 1]] i
  | .overhaul => ![0, 1, 0, 0]
  | .replace => ![1, 0, 0, 0]

def preferredPolicy : MachineState → Action := ![.keep, .keep, .overhaul, .replace]

def preferredStationary : MachineState → ℚ := ![2 / 21, 15 / 21, 2 / 21, 2 / 21]

theorem preferred_average_cost :
    (∀ i, Allowed i (preferredPolicy i)) ∧
    (∀ i, 0 ≤ preferredStationary i) ∧
    (∑ i, preferredStationary i) = 1 ∧
    (∀ j, (∑ i, preferredStationary i * machineRow i (preferredPolicy i) j) =
      preferredStationary j) ∧
    (∑ i, preferredStationary i * machineCost i (preferredPolicy i)) = 5 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Allowed, preferredPolicy]
  · intro i
    fin_cases i <;> norm_num [preferredStationary]
  · norm_num [preferredStationary, Fin.sum_univ_succ]
  · intro j
    fin_cases j <;>
      norm_num [preferredStationary, preferredPolicy, machineRow, Fin.sum_univ_succ]
  · norm_num [preferredStationary, preferredPolicy, machineCost, Fin.sum_univ_succ]

def averageBias : MachineState → ℚ := ![-13 / 3, -3, -2 / 3, 0]

theorem machine_average_bellman (i : MachineState) (a : Action) (ha : Allowed i a) :
    5 / 3 + averageBias i ≤ machineCost i a + continuation (machineRow i a) averageBias := by
  fin_cases i <;> cases a <;> norm_num [Allowed] at ha <;>
    norm_num [averageBias, machineCost, machineRow, continuation, Fin.sum_univ_succ]

def preferredDiscounted : MachineState → ℚ :=
  ![30510 / 2041, 33190 / 2041, 38035 / 2041, 39705 / 2041]

theorem preferred_discounted_equations (i : MachineState) :
    preferredDiscounted i =
      discountedStep (9 / 10) (machineCost i (preferredPolicy i))
        (machineRow i (preferredPolicy i)) preferredDiscounted := by
  fin_cases i <;> norm_num [preferredDiscounted, discountedStep, machineCost,
    preferredPolicy, machineRow, continuation, Fin.sum_univ_succ]

theorem machine_discounted_bellman (i : MachineState) (a : Action) (ha : Allowed i a) :
    preferredDiscounted i ≤
      discountedStep (9 / 10) (machineCost i a) (machineRow i a) preferredDiscounted := by
  fin_cases i <;> cases a <;> norm_num [Allowed] at ha <;>
    norm_num [preferredDiscounted, discountedStep, machineCost, machineRow,
      continuation, Fin.sum_univ_succ]

theorem machine_discounted_optimum
    (policy : MachineState → Action) (w : MachineState → ℚ)
    (ha : ∀ i, Allowed i (policy i))
    (hw : ∀ i, w i = discountedStep (9 / 10) (machineCost i (policy i)) (machineRow i (policy i)) w) :
    ∀ i, preferredDiscounted i ≤ w i := by
  apply discounted_certificate (fun i => machineRow i (policy i))
    (fun i => machineCost i (policy i)) preferredDiscounted w (9 / 10)
    (by norm_num) (by norm_num) _ _ (fun i => machine_discounted_bellman i _ (ha i)) hw
  · intro i j
    fin_cases i <;> fin_cases j <;> cases policy _ <;> norm_num [machineRow]
  · intro i
    fin_cases i <;> cases policy _ <;> norm_num [machineRow, Fin.sum_univ_succ]

/-- The average-cost Bellman inequalities bound every stationary policy average. -/
theorem stationary_average_certificate {S : Type*} [Fintype S]
    (P : S → S → ℚ) (c bias π : S → ℚ) (g : ℚ)
    (hn : ∀ i, 0 ≤ π i) (hone : (∑ i, π i) = 1)
    (hstat : ∀ j, (∑ i, π i * P i j) = π j)
    (hg : ∀ i, g + bias i ≤ c i + continuation (P i) bias) :
    g ≤ ∑ i, π i * c i := by
  have hcancel : (∑ i, π i * continuation (P i) bias) = ∑ i, π i * bias i := by
    unfold continuation
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hstat]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset S))
    fun i _ => mul_le_mul_of_nonneg_left (hg i) (hn i)
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  rw [← Finset.sum_mul, hone, one_mul, hcancel] at hsum
  exact le_of_add_le_add_right hsum

theorem machine_average_optimum (policy : MachineState → Action) (π : MachineState → ℚ)
    (ha : ∀ i, Allowed i (policy i)) (hn : ∀ i, 0 ≤ π i) (hone : (∑ i, π i) = 1)
    (hstat : ∀ j, (∑ i, π i * machineRow i (policy i) j) = π j) :
    5 / 3 ≤ ∑ i, π i * machineCost i (policy i) :=
  stationary_average_certificate _ _ averageBias π _ hn hone hstat
    (fun i => machine_average_bellman i _ (ha i))

end HillierLieberman.Chapter19
