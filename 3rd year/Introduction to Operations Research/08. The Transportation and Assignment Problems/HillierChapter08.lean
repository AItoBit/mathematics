import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected results from Hillier and Lieberman,
*Introduction to Operations Research*, 9th edition, Chapter 8. -/

open Finset
open scoped BigOperators

namespace HillierLieberman.Chapter08

variable {I J : Type*} [Fintype I] [Fintype J]

def Feasible (s : I → ℝ) (d : J → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, (∑ j, x i j) = s i) ∧ (∀ j, (∑ i, x i j) = d j)

def cost (c x : I → J → ℝ) : ℝ := ∑ i, ∑ j, c i j * x i j

/-- For the complete transportation model, equal totals are necessary and sufficient. -/
theorem balanced_iff_feasible (s : I → ℝ) (d : J → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) :
    (∑ i, s i) = (∑ j, d j) ↔ ∃ x, Feasible s d x := by
  constructor
  · intro h
    by_cases hz : (∑ i, s i) = 0
    · have hs₀ i := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hs i)).mp hz i (mem_univ i)
      have hd₀ j := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hd j)).mp (h.symm.trans hz) j (mem_univ j)
      exact ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun i ↦ by simp [hs₀ i],
        fun j ↦ by simp [hd₀ j]⟩
    · let t := ∑ i, s i
      have ht : 0 ≤ t := sum_nonneg fun i _ ↦ hs i
      refine ⟨fun i j ↦ s i * d j / t, fun i j ↦ div_nonneg (mul_nonneg (hs i) (hd j)) ht, ?_, ?_⟩
      · intro i
        rw [← sum_div, ← mul_sum, ← h]
        exact mul_div_cancel_right₀ _ hz
      · intro j
        rw [← sum_div, ← sum_mul, mul_comm]
        exact mul_div_cancel_right₀ _ hz
  · rintro ⟨x, _, hr, hc⟩
    calc
      (∑ i, s i) = ∑ i, ∑ j, x i j := by simp_rw [hr]
      _ = ∑ j, ∑ i, x i j := sum_comm
      _ = ∑ j, d j := by simp_rw [hc]

private theorem potential_cost {s : I → ℝ} {d : J → ℝ} {x : I → J → ℝ}
    (hx : Feasible s d x) (u : I → ℝ) (v : J → ℝ) :
    cost (fun i j ↦ u i + v j) x = (∑ i, u i * s i) + ∑ j, v j * d j := by
  unfold cost
  simp_rw [add_mul, sum_add_distrib]
  congr 1
  · simp_rw [← mul_sum, hx.2.1]
  · rw [sum_comm]
    simp_rw [← mul_sum, hx.2.2]

/-- Transportation potentials certify a lower bound when uᵢ+vⱼ ≤ cᵢⱼ. -/
theorem transportation_potential_bound {s : I → ℝ} {d : J → ℝ} {x c : I → J → ℝ}
    (hx : Feasible s d x) (u : I → ℝ) (v : J → ℝ) (h : ∀ i j, u i + v j ≤ c i j) :
    (∑ i, u i * s i) + (∑ j, v j * d j) ≤ cost c x := by
  rw [← potential_cost hx u v]
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h i j) (hx.1 i j)

/-- A feasible shipment supported on tight cells is optimal. -/
theorem tight_shipping_optimal {s : I → ℝ} {d : J → ℝ} {x c : I → J → ℝ}
    (hx : Feasible s d x) (u : I → ℝ) (v : J → ℝ)
    (h : ∀ i j, u i + v j ≤ c i j)
    (ht : ∀ i j, x i j ≠ 0 → c i j = u i + v j) :
    ∀ y, Feasible s d y → cost c x ≤ cost c y := by
  have he : cost c x = cost (fun i j ↦ u i + v j) x := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hz : x i j = 0
    · simp [hz]
    · rw [ht i j hz]
  intro y hy
  rw [he, potential_cost hx u v]
  exact transportation_potential_bound hy u v h

/-- Hungarian row and column reductions shift the cost of every unit-marginal
assignment by the same constant. This also holds for fractional assignments. -/
theorem assignment_cost_shift {x c : I → J → ℝ}
    (hx : Feasible (fun _ ↦ 1) (fun _ ↦ 1) x) (u : I → ℝ) (v : J → ℝ) :
    cost (fun i j ↦ c i j - (u i + v j)) x =
      cost c x - ((∑ i, u i) + ∑ j, v j) := by
  have h := potential_cost hx u v
  simp only [mul_one] at h
  unfold cost at *
  simp_rw [sub_mul, sum_sub_distrib]
  rw [h]

/-- A signed adjustment with zero row and column totals preserves all margins
when its addition leaves shipments nonnegative. -/
theorem zero_margin_adjustment {s : I → ℝ} {d : J → ℝ} {x δ : I → J → ℝ}
    (hx : Feasible s d x) (hr : ∀ i, (∑ j, δ i j) = 0)
    (hc : ∀ j, (∑ i, δ i j) = 0) (hn : ∀ i j, 0 ≤ x i j + δ i j) :
    Feasible s d (fun i j ↦ x i j + δ i j) := by
  refine ⟨hn, ?_, ?_⟩
  · intro i
    rw [sum_add_distrib, hr i, add_zero, hx.2.1 i]
  · intro j
    rw [sum_add_distrib, hc j, add_zero, hx.2.2 j]

/-- In a nonnegative reduced cost table, a zero-cost assignment is optimal. -/
theorem zero_cost_assignment_optimal {x c : I → J → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    (hz : cost c x = 0) {S : I → ℝ} {D : J → ℝ} (hx : Feasible S D x) :
    Feasible S D x ∧ ∀ y, Feasible S D y → cost c x ≤ cost c y := by
  refine ⟨hx, fun y hy ↦ ?_⟩
  rw [hz]
  exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hc i j) (hy.1 i j)

omit [Fintype I] in
/-- A nonnegative integer shipment with unit row totals has only binary entries. -/
theorem integer_unit_row_binary (x : I → J → ℕ) (hr : ∀ i, (∑ j, x i j) = 1) (i : I) (j : J) :
    x i j = 0 ∨ x i j = 1 := by
  classical
  have h : x i j ≤ ∑ k, x i k := single_le_sum (fun k _ ↦ Nat.zero_le (x i k)) (mem_univ j)
  rw [hr] at h
  omega

section Examples

def ptCost : Fin 3 → Fin 4 → ℝ :=
  ![![464, 513, 654, 867], ![352, 416, 690, 791], ![995, 682, 388, 685]]
def ptPlan : Fin 3 → Fin 4 → ℝ :=
  ![![0, 20, 0, 55], ![80, 45, 0, 0], ![0, 0, 70, 30]]

/-- The shipment in Figure 8.4 minimizes cost, with exact cost 152535. -/
theorem pt_shipping_optimal :
    Feasible (![75, 125, 100] : Fin 3 → ℝ) (![80, 65, 70, 85] : Fin 4 → ℝ) ptPlan ∧
    cost ptCost ptPlan = 152535 ∧
      ∀ x, Feasible (![75, 125, 100] : Fin 3 → ℝ) (![80, 65, 70, 85] : Fin 4 → ℝ) x →
        cost ptCost ptPlan ≤ cost ptCost x := by
  have hf : Feasible (![75, 125, 100] : Fin 3 → ℝ) (![80, 65, 70, 85] : Fin 4 → ℝ) ptPlan := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [ptPlan]
    · intro i
      fin_cases i <;> norm_num [ptPlan, Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [ptPlan, Fin.sum_univ_succ]
  refine ⟨hf, by norm_num [cost, ptCost, ptPlan, Fin.sum_univ_succ], ?_⟩
  apply tight_shipping_optimal hf (![0, -97, -182]) (![449, 513, 570, 867])
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [ptCost]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [ptCost, ptPlan]

def jobCost (M : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![13, 16, 12, 11], ![15, M, 13, 20], ![5, 7, 10, 6], ![0, 0, 0, 0]]
def jobPlan : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]]

/-- The textbook Job Shop assignment has cost 29, and the same lower bound
holds in the fractional relaxation whenever the penalty is at least 13. -/
theorem job_shop_optimal (M : ℝ) (hM : 13 ≤ M) :
    Feasible (fun _ : Fin 4 ↦ 1) (fun _ : Fin 4 ↦ 1) jobPlan ∧
    cost (jobCost M) jobPlan = 29 ∧
      ∀ x, Feasible (fun _ : Fin 4 ↦ 1) (fun _ : Fin 4 ↦ 1) x →
        cost (jobCost M) jobPlan ≤ cost (jobCost M) x := by
  have hf : Feasible (fun _ : Fin 4 ↦ 1) (fun _ : Fin 4 ↦ 1) jobPlan := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [jobPlan]
    · intro i
      fin_cases i <;> norm_num [jobPlan, Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [jobPlan, Fin.sum_univ_succ]
  refine ⟨hf, by norm_num [cost, jobCost, jobPlan, Fin.sum_univ_succ], ?_⟩
  apply tight_shipping_optimal hf (![11, 13, 5, 0]) (fun _ ↦ 0)
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [jobCost, hM]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [jobCost, jobPlan]

end Examples

end HillierLieberman.Chapter08
