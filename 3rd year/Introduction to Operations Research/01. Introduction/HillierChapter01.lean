import Mathlib.Data.Finset.Max

/-! A finite optimization companion to Hillier and Lieberman,
*Introduction to Operations Research*, 9th edition, Chapter 1. -/

namespace HillierLieberman.Chapter01

variable {Decision Value : Type*} [LinearOrder Value]

/-- A maximizing decision is feasible and does at least as well as every feasible decision. -/
def IsOptimal (feasible : Finset Decision) (objective : Decision → Value) (x : Decision) : Prop :=
  x ∈ feasible ∧ ∀ y ∈ feasible, objective y ≤ objective x

theorem finite_optimum_exists (feasible : Finset Decision) (objective : Decision → Value)
    (h : feasible.Nonempty) : ∃ x, IsOptimal feasible objective x := by
  obtain ⟨x, hx, hmax⟩ := feasible.exists_max_image objective h
  exact ⟨x, hx, hmax⟩

/-- Feasibility and attainment of a global upper bound certify optimality. -/
theorem optimal_of_upper_bound {feasible : Finset Decision} {objective : Decision → Value}
    {x : Decision} (hx : x ∈ feasible) (bound : Value)
    (hb : ∀ y ∈ feasible, objective y ≤ bound) (he : objective x = bound) :
    IsOptimal feasible objective x := by
  exact ⟨hx, fun y hy ↦ (hb y hy).trans_eq he.symm⟩

theorem optimal_values_equal {feasible : Finset Decision} {objective : Decision → Value}
    {x y : Decision} (hx : IsOptimal feasible objective x) (hy : IsOptimal feasible objective y) :
    objective x = objective y :=
  le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)

theorem feasible_tie_is_optimal {feasible : Finset Decision} {objective : Decision → Value}
    {x y : Decision} (hx : IsOptimal feasible objective x) (hy : y ∈ feasible)
    (h : objective y = objective x) : IsOptimal feasible objective y :=
  ⟨hy, fun z hz ↦ (hx.2 z hz).trans_eq h.symm⟩

/-- Adding feasible choices cannot decrease the optimal value. -/
theorem optimal_value_mono {small large : Finset Decision} {objective : Decision → Value}
    {x y : Decision} (hs : small ⊆ large)
    (hx : IsOptimal small objective x) (hy : IsOptimal large objective y) :
    objective x ≤ objective y :=
  hy.2 x (hs hx.1)

section DeliveryExample

/-- Illustrative service plans. The data are invented for this finite example. -/
inductive Plan
  | economy | scheduled | reserve | express
  deriving DecidableEq

def delivered : Plan → ℕ
  | .economy => 70
  | .scheduled => 90
  | .reserve => 90
  | .express => 100

def cost : Plan → ℕ
  | .economy => 4
  | .scheduled => 7
  | .reserve => 7
  | .express => 9

def choices : Finset Plan := {.economy, .scheduled, .reserve, .express}

def underBudget (budget : ℕ) : Finset Plan :=
  choices.filter fun p ↦ cost p ≤ budget

theorem budget_seven_upper_bound (p : Plan) (hp : p ∈ underBudget 7) :
    delivered p ≤ 90 := by
  cases p with
  | economy => decide
  | scheduled => decide
  | reserve => decide
  | express => exact (by decide : Plan.express ∉ underBudget 7) hp |>.elim

theorem scheduled_optimal_at_seven : IsOptimal (underBudget 7) delivered .scheduled :=
  optimal_of_upper_bound (by decide) 90 budget_seven_upper_bound rfl

theorem reserve_optimal_at_seven : IsOptimal (underBudget 7) delivered .reserve :=
  feasible_tie_is_optimal scheduled_optimal_at_seven (by decide) rfl

theorem express_optimal_at_nine : IsOptimal (underBudget 9) delivered .express := by
  refine optimal_of_upper_bound (objective := delivered) (x := Plan.express) (by decide) 100 ?_ rfl
  intro p _
  cases p <;> decide

end DeliveryExample

end HillierLieberman.Chapter01
