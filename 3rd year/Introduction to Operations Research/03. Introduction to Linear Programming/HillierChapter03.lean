import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected linear programming results from Hillier and Lieberman,
*Introduction to Operations Research*, 9th edition, Chapter 3. -/

open Finset
open scoped BigOperators

namespace HillierLieberman.Chapter03

variable {I J : Type*}

/-- The chapter's standard form: maximize c·x subject to Ax ≤ b and x ≥ 0. -/
structure LinearProgram (I J : Type*) where
  A : I → J → ℝ
  b : I → ℝ
  c : J → ℝ

def LinearProgram.Feasible [Fintype J] (P : LinearProgram I J) (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, (∑ j, P.A i j * x j) ≤ P.b i

def LinearProgram.value [Fintype J] (P : LinearProgram I J) (x : J → ℝ) : ℝ :=
  ∑ j, P.c j * x j

def LinearProgram.Optimal [Fintype J] (P : LinearProgram I J) (x : J → ℝ) : Prop :=
  P.Feasible x ∧ ∀ y, P.Feasible y → P.value y ≤ P.value x

private theorem sum_affine [Fintype J] (a x y : J → ℝ) (s t : ℝ) :
    (∑ j, a j * (s * x j + t * y j)) =
      s * (∑ j, a j * x j) + t * (∑ j, a j * y j) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem feasible_convex_combination [Fintype J] {P : LinearProgram I J} {x y : J → ℝ}
    (hx : P.Feasible x) (hy : P.Feasible y) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    P.Feasible (fun j ↦ (1 - t) * x j + t * y j) := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr h₁
  refine ⟨fun j ↦ add_nonneg (mul_nonneg hs (hx.1 j)) (mul_nonneg h₀ (hy.1 j)), ?_⟩
  intro i
  rw [sum_affine]
  calc
    _ ≤ (1 - t) * P.b i + t * P.b i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) hs) (mul_le_mul_of_nonneg_left (hy.2 i) h₀)
    _ = _ := by ring

theorem optimal_convex_combination [Fintype J] {P : LinearProgram I J} {x y : J → ℝ}
    (hx : P.Optimal x) (hy : P.Optimal y) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    P.Optimal (fun j ↦ (1 - t) * x j + t * y j) := by
  have he := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  refine ⟨feasible_convex_combination hx.1 hy.1 h₀ h₁, fun z hz ↦ ?_⟩
  have hv : P.value (fun j ↦ (1 - t) * x j + t * y j) = P.value x := by
    unfold LinearProgram.value at *
    rw [sum_affine, he]
    ring
  rw [hv]
  exact hx.2 z hz

/-- A nonnegative combination of constraint rows certifies a global upper bound. -/
theorem objective_upper_bound [Fintype I] [Fintype J] {P : LinearProgram I J}
    {x : J → ℝ} (hx : P.Feasible x) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hcol : ∀ j, P.c j ≤ ∑ i, w i * P.A i j) :
    P.value x ≤ ∑ i, w i * P.b i := by
  calc
    _ ≤ ∑ j, (∑ i, w i * P.A i j) * x j :=
      sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (hx.1 j)
    _ = ∑ i, w i * ∑ j, P.A i j * x j := by
      simp_rw [sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx.2 i) (hw i)

section Wyndor

/-- Production rates are real, in batches per week. -/
def wyndorFeasible (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ 4 ∧ 2 * y ≤ 12 ∧ 3 * x + 2 * y ≤ 18

def wyndorProfit (x y : ℝ) : ℝ := 3 * x + 5 * y

theorem wyndor_optimal :
    wyndorFeasible 2 6 ∧ wyndorProfit 2 6 = 36 ∧
    ∀ x y, wyndorFeasible x y → wyndorProfit x y ≤ 36 := by
  refine ⟨by norm_num [wyndorFeasible], by norm_num [wyndorProfit], ?_⟩
  intro x y h
  unfold wyndorProfit
  linarith only [h.2.2.2.1, h.2.2.2.2]

theorem wyndor_unique {x y : ℝ} (h : wyndorFeasible x y) (hp : wyndorProfit x y = 36) :
    x = 2 ∧ y = 6 := by
  unfold wyndorProfit at hp
  constructor <;> linarith only [h.2.2.2.1, h.2.2.2.2, hp]

/-- Figure 3.5's altered objective has exactly the optimal edge from (2,6) to (4,3). -/
theorem wyndor_alternative_optimal_edge (x y : ℝ) :
    (wyndorFeasible x y ∧ 3 * x + 2 * y = 18) ↔
      (2 ≤ x ∧ x ≤ 4 ∧ y = (18 - 3 * x) / 2) := by
  constructor
  · rintro ⟨h, he⟩
    exact ⟨by linarith only [he, h.2.2.2.1], h.2.2.1, by linarith only [he]⟩
  · rintro ⟨h₀, h₁, rfl⟩
    unfold wyndorFeasible
    exact ⟨⟨by linarith only [h₀], by linarith only [h₁], h₁,
      by linarith only [h₀], by linarith⟩, by ring⟩

/-- Figure 3.6 keeps only the first plant constraint and nonnegativity. -/
theorem wyndor_relaxation_unbounded (B : ℝ) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x ≤ 4 ∧ B < wyndorProfit x y := by
  refine ⟨4, max 0 B, by norm_num, le_max_left _ _, le_rfl, ?_⟩
  unfold wyndorProfit
  linarith only [le_max_right (0 : ℝ) B, le_max_left (0 : ℝ) B]

end Wyndor

section Staffing

/-- The ten time-period requirements and five nonnegativity constraints of
the Union Airways staffing model in §3.4. -/
def staffingFeasible (a b c d e : ℝ) : Prop :=
  48 ≤ a ∧ 79 ≤ a + b ∧ 65 ≤ a + b ∧ 87 ≤ a + b + c ∧ 64 ≤ b + c ∧
  73 ≤ c + d ∧ 82 ≤ c + d ∧ 43 ≤ d ∧ 52 ≤ d + e ∧ 15 ≤ e ∧
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e

def staffingCost (a b c d e : ℝ) : ℝ :=
  170 * a + 160 * b + 175 * c + 180 * d + 195 * e

/-- The textbook staffing plan attains the global cost bound even for real
staffing levels, hence also minimizes cost among integer staffing plans. -/
theorem staffing_optimal :
    staffingFeasible 48 31 39 43 15 ∧ staffingCost 48 31 39 43 15 = 30610 ∧
    ∀ a b c d e, staffingFeasible a b c d e → 30610 ≤ staffingCost a b c d e := by
  refine ⟨by norm_num [staffingFeasible], by norm_num [staffingCost], ?_⟩
  intro a b c d e h
  rcases h with ⟨h₁, h₂, _, _, _, _, h₇, h₈, _, h₁₀, _⟩
  unfold staffingCost
  linarith only [h₁, h₂, h₇, h₈, h₁₀]

end Staffing

section Agriculture

/-- Acreage by crop (sugar beets, cotton, sorghum) and by site. -/
def cropFeasible (s₁ s₂ s₃ c₁ c₂ c₃ g₁ g₂ g₃ : ℝ) : Prop :=
  s₁ + c₁ + g₁ ≤ 400 ∧ s₂ + c₂ + g₂ ≤ 600 ∧ s₃ + c₃ + g₃ ≤ 300 ∧
  3 * s₁ + 2 * c₁ + g₁ ≤ 600 ∧ 3 * s₂ + 2 * c₂ + g₂ ≤ 800 ∧
  3 * s₃ + 2 * c₃ + g₃ ≤ 375 ∧
  s₁ + s₂ + s₃ ≤ 600 ∧ c₁ + c₂ + c₃ ≤ 500 ∧ g₁ + g₂ + g₃ ≤ 325 ∧
  (s₁ + c₁ + g₁) / 400 = (s₂ + c₂ + g₂) / 600 ∧
  (s₂ + c₂ + g₂) / 600 = (s₃ + c₃ + g₃) / 300 ∧
  0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ s₃ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
  0 ≤ g₁ ∧ 0 ≤ g₂ ∧ 0 ≤ g₃

def cropReturn (s₁ s₂ s₃ c₁ c₂ c₃ g₁ g₂ g₃ : ℝ) : ℝ :=
  1000 * (s₁ + s₂ + s₃) + 750 * (c₁ + c₂ + c₃) + 250 * (g₁ + g₂ + g₃)

/-- The agricultural allocation from Table 3.11 attains the exact profit bound. -/
theorem crop_allocation_optimal :
    cropFeasible (400 / 3) 100 25 100 250 150 0 0 0 ∧
    cropReturn (400 / 3) 100 25 100 250 150 0 0 0 = 1900000 / 3 ∧
    ∀ s₁ s₂ s₃ c₁ c₂ c₃ g₁ g₂ g₃,
      cropFeasible s₁ s₂ s₃ c₁ c₂ c₃ g₁ g₂ g₃ →
      cropReturn s₁ s₂ s₃ c₁ c₂ c₃ g₁ g₂ g₃ ≤ 1900000 / 3 := by
  refine ⟨by norm_num [cropFeasible], by norm_num [cropReturn], ?_⟩
  intro s₁ s₂ s₃ c₁ c₂ c₃ g₁ g₂ g₃ h
  rcases h with ⟨_, _, _, hw₁, hw₂, hw₃, _, hc, _, _, _, _, _, _, _, _, _, hg₁, hg₂, hg₃⟩
  unfold cropReturn
  linarith only [hw₁, hw₂, hw₃, hc, hg₁, hg₂, hg₃]

end Agriculture

end HillierLieberman.Chapter03
