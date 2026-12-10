import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! A mathematical modeling companion to Hillier and Lieberman,
*Introduction to Operations Research*, 9th edition, Chapter 2. -/

open Finset
open scoped BigOperators

namespace HillierLieberman.Chapter02

variable {D I J : Type*}

/-- A family of resource-use functions, a budget vector, and an objective. -/
structure Model (D I : Type*) where
  usage : I → D → ℝ
  budget : I → ℝ
  objective : D → ℝ

def Model.Feasible (M : Model D I) (x : D) : Prop :=
  ∀ i, M.usage i x ≤ M.budget i

def Model.Optimal (M : Model D I) (x : D) : Prop :=
  M.Feasible x ∧ ∀ y, M.Feasible y → M.objective y ≤ M.objective x

/-- A feasible decision whose model value is within ε of every feasible alternative. -/
def Model.Within (M : Model D I) (ε : ℝ) (x : D) : Prop :=
  M.Feasible x ∧ ∀ y, M.Feasible y → M.objective y ≤ M.objective x + ε

theorem optimal_iff_zero_gap (M : Model D I) (x : D) :
    M.Optimal x ↔ M.Within 0 x := by
  simp [Model.Optimal, Model.Within]

theorem within_of_bound {M : Model D I} {x : D} {ε upper : ℝ}
    (hx : M.Feasible x) (hupper : ∀ y, M.Feasible y → M.objective y ≤ upper)
    (hgap : upper - M.objective x ≤ ε) : M.Within ε x :=
  ⟨hx, fun y hy ↦ (hupper y hy).trans (by linarith)⟩

/-- Nonnegative resource multipliers turn all the constraints into an objective bound. -/
theorem weighted_resource_bound [Fintype I] (M : Model D I) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hobj : ∀ x, M.objective x ≤ ∑ i, w i * M.usage i x)
    (x : D) (hx : M.Feasible x) :
    M.objective x ≤ ∑ i, w i * M.budget i :=
  (hobj x).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hw i))

/-- Relaxing limits preserves feasibility. -/
theorem budget_relaxation (M : Model D I) (b : I → ℝ) (hb : ∀ i, M.budget i ≤ b i)
    {x : D} (hx : M.Feasible x) : ({M with budget := b}).Feasible x :=
  fun i ↦ (hx i).trans (hb i)

/-- An optimum under relaxed limits bounds the value of every original feasible decision. -/
theorem relaxed_optimum_bounds (M : Model D I) (b : I → ℝ) (hb : ∀ i, M.budget i ≤ b i)
    {x y : D} (hx : M.Feasible x) (hy : ({M with budget := b}).Optimal y) :
    M.objective x ≤ M.objective y :=
  hy.2 x (budget_relaxation M b hb hx)

/-- Slack protects a fixed decision against simultaneous bounded increases in usage
and decreases in budget. -/
theorem feasible_of_slack (M N : Model D I) (x : D) (δ ε : I → ℝ)
    (hd : ∀ i, N.usage i x ≤ M.usage i x + δ i)
    (he : ∀ i, M.budget i - ε i ≤ N.budget i)
    (hs : ∀ i, δ i + ε i ≤ M.budget i - M.usage i x) :
    N.Feasible x := by
  intro i
  linarith only [hd i, he i, hs i]

/-- With the same feasible set, uniform objective error ≤ ε transfers an optimizer
to a 2ε-gap certificate. -/
theorem objective_error_transfer (M N : Model D I) (ε : ℝ) {x : D}
    (hfeas : ∀ y, N.Feasible y ↔ M.Feasible y)
    (herr : ∀ y, N.Feasible y → |N.objective y - M.objective y| ≤ ε)
    (hx : M.Optimal x) : N.Within (2 * ε) x := by
  have hnx := (hfeas x).mpr hx.1
  refine ⟨hnx, fun y hy ↦ ?_⟩
  have ha := (abs_le.mp (herr y hy)).2
  have hb := (abs_le.mp (herr x hnx)).1
  have hc := hx.2 y ((hfeas y).mp hy)
  linarith only [ha, hb, hc]

open scoped Classical in
/-- A retrospective check records the worst absolute prediction error on a
finite nonempty set of observations. A bound applies to every checked observation. -/
theorem retrospective_error_certificate [DecidableEq J] (cases : Finset J)
    (h : cases.Nonempty) (predicted observed : J → ℝ) (ε : ℝ) :
    (cases.image (fun i ↦ |predicted i - observed i|)).max'
      (h.image _) ≤ ε ↔ ∀ i ∈ cases, |predicted i - observed i| ≤ ε := by
  classical
  rw [Finset.max'_le_iff]
  constructor
  · intro hh i hi
    exact hh _ (Finset.mem_image_of_mem _ hi)
  · intro hh t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact hh i hi

/-- A common baseline shift preserves the set of model optimizers. -/
theorem objective_shift (M : Model D I) (c : ℝ) (x : D) :
    ({M with objective := fun y ↦ M.objective y + c}).Optimal x ↔ M.Optimal x := by
  constructor
  · intro h
    exact ⟨h.1, fun y hy ↦ (add_le_add_iff_right c).mp (h.2 y hy)⟩
  · intro h
    exact ⟨h.1, fun y hy ↦ (add_le_add_iff_right c).mpr (h.2 y hy)⟩

/-- A satisficing decision meets all specified minimum performance goals. -/
def Satisfices (M : Model D I) (performance : J → D → ℝ) (target : J → ℝ) (x : D) : Prop :=
  M.Feasible x ∧ ∀ j, target j ≤ performance j x

theorem satisficing_target_relaxation (M : Model D I) (performance : J → D → ℝ)
    {lower upper : J → ℝ} (ht : ∀ j, lower j ≤ upper j) {x : D}
    (hx : Satisfices M performance upper x) : Satisfices M performance lower x :=
  ⟨hx.1, fun j ↦ (ht j).trans (hx.2 j)⟩

/-- An illustrative two-resource model with invented data. -/
def productionExample : Model (ℝ × ℝ) Bool where
  usage
    | false, x => x.1 + x.2
    | true, x => x.1
  budget
    | false => 8
    | true => 5
  objective x := 3 * x.1 + 2 * x.2

theorem production_example_optimal : productionExample.Optimal (5, 3) := by
  constructor
  · intro i
    cases i <;> norm_num [productionExample]
  · intro y hy
    have hsum := hy false
    have hx := hy true
    change y.1 + y.2 ≤ 8 at hsum
    change y.1 ≤ 5 at hx
    change 3 * y.1 + 2 * y.2 ≤ 3 * 5 + 2 * 3
    linarith only [hsum, hx]

end HillierLieberman.Chapter02
