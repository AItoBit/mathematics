import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HillierLieberman.Chapter09

/-- A finite walk indexed by its endpoints and total cost. -/
inductive Walk {V : Type*} (edge : V → V → ℤ → Prop) : V → V → ℤ → Prop
  | nil (v : V) : Walk edge v v 0
  | cons {u v w : V} {c d : ℤ} :
      edge u v c → Walk edge v w d → Walk edge u w (c + d)

/-- Feasible distance labels bound the cost of every walk from below. -/
theorem potential_le_walk_cost {V : Type*} {edge : V → V → ℤ → Prop}
    (p : V → ℤ) (hp : ∀ u v c, edge u v c → p v - p u ≤ c)
    {u v : V} {d : ℤ} (hw : Walk edge u v d) : p v - p u ≤ d := by
  induction hw with
  | nil => simp
  | @cons u v w c d he _ ih => have h := hp u v c he; omega

inductive Park where
  | o | a | b | c | d | e | t
  deriving DecidableEq

/-- One orientation of each road in Figure 9.1. -/
inductive Road : Park → Park → ℤ → Prop
  | oa : Road .o .a 2
  | ob : Road .o .b 5
  | oc : Road .o .c 4
  | ab : Road .a .b 2
  | ad : Road .a .d 7
  | bc : Road .b .c 1
  | bd : Road .b .d 4
  | be : Road .b .e 3
  | ce : Road .c .e 4
  | de : Road .d .e 1
  | dt : Road .d .t 5
  | et : Road .e .t 7

def parkEdge (u v : Park) (c : ℤ) : Prop := Road u v c ∨ Road v u c

def parkLabel : Park → ℤ
  | .o => 0
  | .a => 2
  | .b => 4
  | .c => 4
  | .d => 8
  | .e => 7
  | .t => 13

theorem parkLabel_feasible (u v : Park) (c : ℤ) (h : parkEdge u v c) :
    parkLabel v - parkLabel u ≤ c := by
  rcases h with h | h <;> cases h <;> decide

theorem park_route_via_d : Walk parkEdge .o .t 13 :=
  show Walk parkEdge Park.o Park.t (2 + (2 + (4 + (5 + 0)))) from
  .cons (Or.inl Road.oa) (.cons (Or.inl Road.ab)
    (.cons (Or.inl Road.bd) (.cons (Or.inl Road.dt) (.nil Park.t))))

theorem park_route_via_e : Walk parkEdge .o .t 13 :=
  show Walk parkEdge Park.o Park.t (2 + (2 + (3 + (1 + (5 + 0))))) from
  .cons (Or.inl Road.oa) (.cons (Or.inl Road.ab) (.cons (Or.inl Road.be)
    (.cons (Or.inr Road.de) (.cons (Or.inl Road.dt) (.nil Park.t)))))

theorem park_shortest_distance (d : ℤ) (h : Walk parkEdge .o .t d) : 13 ≤ d :=
  potential_le_walk_cost parkLabel parkLabel_feasible h

/-- The directed arc variables of Figure 9.6. -/
structure ParkFlow where
  oa : ℝ
  ob : ℝ
  oc : ℝ
  ab : ℝ
  ad : ℝ
  bc : ℝ
  bd : ℝ
  be : ℝ
  ce : ℝ
  ed : ℝ
  dt : ℝ
  et : ℝ

def ParkFlow.value (f : ParkFlow) : ℝ := f.oa + f.ob + f.oc

def ParkFlow.Feasible (f : ParkFlow) : Prop :=
  f.oa ∈ Set.Icc 0 5 ∧ f.ob ∈ Set.Icc 0 7 ∧ f.oc ∈ Set.Icc 0 4 ∧
  f.ab ∈ Set.Icc 0 1 ∧ f.ad ∈ Set.Icc 0 3 ∧ f.bc ∈ Set.Icc 0 2 ∧
  f.bd ∈ Set.Icc 0 4 ∧ f.be ∈ Set.Icc 0 5 ∧ f.ce ∈ Set.Icc 0 4 ∧
  f.ed ∈ Set.Icc 0 1 ∧ f.dt ∈ Set.Icc 0 9 ∧ f.et ∈ Set.Icc 0 6 ∧
  f.oa = f.ab + f.ad ∧ f.ob + f.ab = f.bc + f.bd + f.be ∧
  f.oc + f.bc = f.ce ∧ f.ad + f.bd + f.ed = f.dt ∧
  f.be + f.ce = f.ed + f.et

/-- The flow in Figure 9.8. -/
def parkOptimalFlow : ParkFlow where
  oa := 4
  ob := 7
  oc := 3
  ab := 1
  ad := 3
  bc := 0
  bd := 4
  be := 4
  ce := 3
  ed := 1
  dt := 8
  et := 6

theorem parkOptimalFlow_feasible : parkOptimalFlow.Feasible := by
  norm_num [ParkFlow.Feasible, parkOptimalFlow, Set.mem_Icc]

/-- Summing conservation over the source side of the cut in Figure 9.10. -/
theorem park_cut_balance (f : ParkFlow) (h : f.Feasible) :
    f.value = f.ad + f.bd + f.ed + f.et := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha, hb, hc, _, he⟩
  unfold ParkFlow.value
  linarith

theorem park_flow_le_cut_capacity (f : ParkFlow) (h : f.Feasible) : f.value ≤ 14 := by
  rw [park_cut_balance f h]
  rcases h with ⟨_, _, _, _, had, _, hbd, _, _, hed, _, het, _⟩
  linarith [had.2, hbd.2, hed.2, het.2]

theorem park_maximum_flow :
    (∃ f : ParkFlow, f.Feasible ∧ f.value = 14) ∧
      ∀ f : ParkFlow, f.Feasible → f.value ≤ 14 := by
  exact ⟨⟨parkOptimalFlow, parkOptimalFlow_feasible, by
    norm_num [ParkFlow.value, parkOptimalFlow]⟩, park_flow_le_cut_capacity⟩

/-- Arc variables for the distribution network in Section 9.6. -/
structure DistributionFlow where
  ab : ℝ
  ac : ℝ
  ad : ℝ
  bc : ℝ
  ce : ℝ
  de : ℝ
  ed : ℝ

def DistributionFlow.cost (f : DistributionFlow) : ℝ :=
  2 * f.ab + 4 * f.ac + 9 * f.ad + 3 * f.bc + f.ce + 3 * f.de + 2 * f.ed

def DistributionFlow.Feasible (f : DistributionFlow) : Prop :=
  f.ab ∈ Set.Icc 0 10 ∧ 0 ≤ f.ac ∧ 0 ≤ f.ad ∧ 0 ≤ f.bc ∧
  f.ce ∈ Set.Icc 0 80 ∧ 0 ≤ f.de ∧ 0 ≤ f.ed ∧
  f.ab + f.ac + f.ad = 50 ∧ f.bc - f.ab = 40 ∧
  f.ce - f.ac - f.bc = 0 ∧ f.de - f.ad - f.ed = -30 ∧
  f.ed - f.ce - f.de = -60

def distributionOptimalFlow : DistributionFlow := ⟨0, 40, 10, 40, 80, 0, 20⟩

theorem distribution_cost_identity (f : DistributionFlow) (h : f.Feasible) :
    f.cost = 650 + f.ab + 5 * f.de - 2 * f.ce := by
  rcases h with ⟨_, _, _, _, _, _, _, ha, hb, hc, hd, he⟩
  unfold DistributionFlow.cost
  linarith

theorem distribution_minimum_cost :
    (∃ f : DistributionFlow, f.Feasible ∧ f.cost = 490) ∧
      ∀ f : DistributionFlow, f.Feasible → 490 ≤ f.cost := by
  constructor
  · refine ⟨distributionOptimalFlow, ?_, ?_⟩
    · norm_num [DistributionFlow.Feasible, distributionOptimalFlow, Set.mem_Icc]
    · norm_num [DistributionFlow.cost, distributionOptimalFlow]
  · intro f hf
    rw [distribution_cost_identity f hf]
    rcases hf with ⟨hab, _, _, _, hce, hde, _⟩
    linarith [hab.1, hce.2]

end HillierLieberman.Chapter09
