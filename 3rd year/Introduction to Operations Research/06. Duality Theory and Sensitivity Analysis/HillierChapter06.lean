import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected duality and sensitivity results from Hillier and Lieberman,
*Introduction to Operations Research*, 9th edition, Chapter 6. -/
open Matrix Finset
open scoped BigOperators Matrix

namespace HillierLieberman.Chapter06

variable {I J : Type*} [Fintype I] [Fintype J]

def PrimalFeasible (A : Matrix I J ℝ) (b : I → ℝ) (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, (A *ᵥ x) i ≤ b i

def DualFeasible (A : Matrix I J ℝ) (c : J → ℝ) (y : I → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ ∀ j, c j ≤ (y ᵥ* A) j

def Complementary (A : Matrix I J ℝ) (b : I → ℝ) (c x : J → ℝ) (y : I → ℝ) : Prop :=
  (∀ i, y i * (b i - (A *ᵥ x) i) = 0) ∧
    ∀ j, ((y ᵥ* A) j - c j) * x j = 0

/-- The duality gap splits into the primal and dual slack products. -/
theorem duality_gap (A : Matrix I J ℝ) (b : I → ℝ) (c x : J → ℝ) (y : I → ℝ) :
    y ⬝ᵥ b - c ⬝ᵥ x =
      (y ⬝ᵥ (b - A *ᵥ x)) + (((y ᵥ* A) - c) ⬝ᵥ x) := by
  rw [dotProduct_sub, sub_dotProduct, dotProduct_mulVec]
  ring

theorem weak_duality {A : Matrix I J ℝ} {b : I → ℝ} {c x : J → ℝ} {y : I → ℝ}
    (hx : PrimalFeasible A b x) (hy : DualFeasible A c y) : c ⬝ᵥ x ≤ y ⬝ᵥ b := by
  apply sub_nonneg.mp
  rw [duality_gap]
  exact add_nonneg
    (sum_nonneg fun i _ ↦ mul_nonneg (hy.1 i) (sub_nonneg.mpr (hx.2 i)))
    (sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hy.2 j)) (hx.1 j))

theorem equal_values_iff_complementary {A : Matrix I J ℝ} {b : I → ℝ}
    {c x : J → ℝ} {y : I → ℝ} (hx : PrimalFeasible A b x) (hy : DualFeasible A c y) :
    y ⬝ᵥ b = c ⬝ᵥ x ↔ Complementary A b c x y := by
  let p i := y i * (b i - (A *ᵥ x) i)
  let q j := ((y ᵥ* A) j - c j) * x j
  have hp i : 0 ≤ p i := mul_nonneg (hy.1 i) (sub_nonneg.mpr (hx.2 i))
  have hq j : 0 ≤ q j := mul_nonneg (sub_nonneg.mpr (hy.2 j)) (hx.1 j)
  rw [← sub_eq_zero, duality_gap]
  change (∑ i, p i) + (∑ j, q j) = 0 ↔ _
  unfold Complementary
  rw [add_eq_zero_iff_of_nonneg (sum_nonneg fun i _ ↦ hp i) (sum_nonneg fun j _ ↦ hq j)]
  simp [sum_eq_zero_iff_of_nonneg (fun i _ ↦ hp i), sum_eq_zero_iff_of_nonneg (fun j _ ↦ hq j), p, q]

/-- Complementary feasible solutions certify both optima. -/
theorem complementary_certifies_optima {A : Matrix I J ℝ} {b : I → ℝ}
    {c x : J → ℝ} {y : I → ℝ} (hx : PrimalFeasible A b x) (hy : DualFeasible A c y)
    (hc : Complementary A b c x y) :
    (∀ z, PrimalFeasible A b z → c ⬝ᵥ z ≤ c ⬝ᵥ x) ∧
      (∀ w, DualFeasible A c w → y ⬝ᵥ b ≤ w ⬝ᵥ b) := by
  have h := (equal_values_iff_complementary hx hy).mpr hc
  exact ⟨fun z hz ↦ (weak_duality hz hy).trans_eq h,
    fun w hw ↦ h.trans_le (weak_duality hx hw)⟩

/-- Any unchanged feasible dual vector bounds improvement after a RHS change,
provided it attained the original objective. -/
theorem rhs_shadow_bound {A : Matrix I J ℝ} {b d : I → ℝ}
    {c old new : J → ℝ} {y : I → ℝ} (hy : DualFeasible A c y)
    (he : y ⬝ᵥ b = c ⬝ᵥ old) (hn : PrimalFeasible A (b + d) new) :
    c ⬝ᵥ new - c ⬝ᵥ old ≤ y ⬝ᵥ d := by
  have h := weak_duality hn hy
  rw [dotProduct_add, he] at h
  linarith

theorem dual_unbounded_implies_primal_infeasible (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ)
    (hu : ∀ B : ℝ, ∃ y, DualFeasible A c y ∧ y ⬝ᵥ b < B) :
    ¬ ∃ x, PrimalFeasible A b x := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, hv⟩ := hu (c ⬝ᵥ x)
  exact (not_lt_of_ge (weak_duality hx hy)) hv

theorem primal_unbounded_implies_dual_infeasible (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ)
    (hu : ∀ B : ℝ, ∃ x, PrimalFeasible A b x ∧ B < c ⬝ᵥ x) :
    ¬ ∃ y, DualFeasible A c y := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, hv⟩ := hu (y ⬝ᵥ b)
  exact (not_lt_of_ge (weak_duality hx hy)) hv

/-- A free primal variable can be represented by two nonnegative variables. -/
theorem free_variable_split (x : ℝ) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ x = u - v := by
  refine ⟨max x 0, max (-x) 0, le_max_right _ _, le_max_right _ _, ?_⟩
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · have hh : x ≤ 0 := le_of_not_ge h
    rw [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh)]
    ring

section Wyndor

def feasible (b₁ b₂ b₃ x z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ z ∧ x ≤ b₁ ∧ 2 * z ≤ b₂ ∧ 3 * x + 2 * z ≤ b₃

noncomputable def rhsOptimizer (b₂ b₃ : ℝ) : ℝ × ℝ := ((b₃ - b₂) / 3, b₂ / 2)

/-- Simultaneous RHS region where the original final basis stays feasible. -/
theorem wyndor_rhs_region (b₁ b₂ b₃ : ℝ) :
    feasible b₁ b₂ b₃ (rhsOptimizer b₂ b₃).1 (rhsOptimizer b₂ b₃).2 ↔
      0 ≤ b₂ ∧ b₂ ≤ b₃ ∧ b₃ - b₂ ≤ 3 * b₁ := by
  unfold feasible rhsOptimizer
  dsimp
  constructor
  · rintro ⟨h₁, h₂, h₃, _, _⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The original Wyndor shadow prices (0, 3/2, 1) price every RHS in that region. -/
theorem wyndor_rhs_exact (b₁ b₂ b₃ : ℝ) (h : 0 ≤ b₂ ∧ b₂ ≤ b₃ ∧ b₃ - b₂ ≤ 3 * b₁) :
    feasible b₁ b₂ b₃ (rhsOptimizer b₂ b₃).1 (rhsOptimizer b₂ b₃).2 ∧
      3 * (rhsOptimizer b₂ b₃).1 + 5 * (rhsOptimizer b₂ b₃).2 = (3 / 2) * b₂ + b₃ ∧
      ∀ x z, feasible b₁ b₂ b₃ x z → 3 * x + 5 * z ≤ (3 / 2) * b₂ + b₃ := by
  refine ⟨(wyndor_rhs_region b₁ b₂ b₃).mpr h, by unfold rhsOptimizer; ring, ?_⟩
  intro x z hz
  linarith only [hz.2.2.2.1, hz.2.2.2.2]

theorem wyndor_plant_one_range (b : ℝ) :
    feasible b 12 18 2 6 ↔ 2 ≤ b := by
  norm_num [feasible]

theorem wyndor_plant_two_range (b : ℝ) :
    feasible 4 b 18 (rhsOptimizer b 18).1 (rhsOptimizer b 18).2 ↔ 6 ≤ b ∧ b ≤ 18 := by
  rw [wyndor_rhs_region]
  constructor
  · rintro ⟨_, h, h'⟩
    exact ⟨by linarith, h⟩
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, h', by linarith⟩

theorem wyndor_plant_three_range (b : ℝ) :
    feasible 4 12 b (rhsOptimizer 12 b).1 (rhsOptimizer 12 b).2 ↔ 12 ≤ b ∧ b ≤ 24 := by
  rw [wyndor_rhs_region]
  constructor
  · rintro ⟨_, h, h'⟩
    exact ⟨h, by linarith⟩
  · rintro ⟨h, h'⟩
    exact ⟨by norm_num, h, by linarith⟩

/-- Exact simultaneous objective-coefficient region for the original Wyndor vertex. -/
theorem wyndor_cost_region (c₁ c₂ : ℝ) :
    (∀ x z, feasible 4 12 18 x z → c₁ * x + c₂ * z ≤ c₁ * 2 + c₂ * 6) ↔
      (0 ≤ c₁ ∧ 2 * c₁ ≤ 3 * c₂) := by
  constructor
  · intro h
    have h₁ := h 0 6 (by norm_num [feasible])
    have h₂ := h 4 3 (by norm_num [feasible])
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  · rintro ⟨h₁, h₂⟩ x z hx
    have ha := mul_le_mul_of_nonneg_left hx.2.2.2.2 (show 0 ≤ c₁ / 3 by linarith)
    have hb := mul_le_mul_of_nonneg_left hx.2.2.2.1 (show 0 ≤ c₂ / 2 - c₁ / 3 by linarith)
    linarith only [ha, hb]

/-- The Wyndor coefficient matrix in Table 6.1. -/
def wyndorA : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2], ![3, 2]]

/-- The original primal and shadow-price vectors attain the same value. -/
theorem wyndor_primal_dual_certificate :
    PrimalFeasible wyndorA ![4, 12, 18] ![2, 6] ∧
    DualFeasible wyndorA ![3, 5] ![0, 3 / 2, 1] ∧
    (![3, 5] : Fin 2 → ℝ) ⬝ᵥ ![2, 6] = 36 ∧
    (![0, 3 / 2, 1] : Fin 3 → ℝ) ⬝ᵥ ![4, 12, 18] = 36 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · intro i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, wyndorA, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num
  · intro j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, wyndorA, Fin.sum_univ_succ]
  · norm_num [dotProduct, Fin.sum_univ_succ]
  · norm_num [dotProduct, Fin.sum_univ_succ]

end Wyndor

end HillierLieberman.Chapter06
