import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace HillierLieberman.Chapter12

def wyndorFeasible (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ 4 ∧ 2 * y ≤ 12 ∧ 3 * x + 2 * y ≤ 18

def boundaryObjective (x y : ℝ) : ℝ := 126 * x - 9 * x ^ 2 + 182 * y - 13 * y ^ 2

def interiorObjective (x y : ℝ) : ℝ := 54 * x - 9 * x ^ 2 + 78 * y - 13 * y ^ 2

/-- Figure 12.5, where the ellipse is an active nonlinear constraint. -/
theorem wyndor_ellipse_optimum :
    (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 6 ∧ (2 : ℝ) ≤ 4 ∧
    9 * (2 : ℝ) ^ 2 + 5 * (6 : ℝ) ^ 2 ≤ 216 ∧
    3 * (2 : ℝ) + 5 * 6 = 36 ∧
    ∀ x y : ℝ, 9 * x ^ 2 + 5 * y ^ 2 ≤ 216 → 3 * x + 5 * y ≤ 36 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x y h
  nlinarith [sq_nonneg (x - 2), sq_nonneg (y - 6)]

/-- Figure 12.6, with the active constraint supporting the quadratic at its maximizer. -/
theorem wyndor_boundary_optimum :
    wyndorFeasible (8 / 3) 5 ∧ boundaryObjective (8 / 3) 5 = 857 ∧
    ∀ x y, wyndorFeasible x y → boundaryObjective x y ≤ 857 := by
  refine ⟨by norm_num [wyndorFeasible], by norm_num [boundaryObjective], ?_⟩
  intro x y h
  unfold boundaryObjective
  nlinarith [h.2.2.2.2, sq_nonneg (3 * x - 8), sq_nonneg (y - 5)]

/-- Figure 12.7, with the unconstrained maximizer in the feasible region. -/
theorem wyndor_interior_optimum :
    wyndorFeasible 3 3 ∧ interiorObjective 3 3 = 198 ∧
    ∀ x y : ℝ, interiorObjective x y ≤ 198 := by
  refine ⟨by norm_num [wyndorFeasible], by norm_num [interiorObjective], ?_⟩
  intro x y
  unfold interiorObjective
  nlinarith [sq_nonneg (x - 3), sq_nonneg (y - 3)]

def lagrangian {X I : Type*} [Fintype I]
    (f : X → ℝ) (g : I → X → ℝ) (u : I → ℝ) (x : X) : ℝ :=
  f x - ∑ i, u i * g i x

/-- The sufficiency step for a Lagrangian certificate.
Each constraint is normalized to `g i x ≤ 0`. The domain `D` can encode
nonnegative variables. In a concave problem a first-order condition can
supply the assumed Lagrangian upper bound over that domain. -/
theorem lagrangian_certificate {X I : Type*} [Fintype I]
    (D : Set X) (f : X → ℝ) (g : I → X → ℝ) (u : I → ℝ) (a : X)
    (hu : ∀ i, 0 ≤ u i) (hcomp : ∀ i, u i * g i a = 0)
    (hmax : ∀ x ∈ D, lagrangian f g u x ≤ lagrangian f g u a)
    {x : X} (hx : x ∈ D) (hfeas : ∀ i, g i x ≤ 0) :
    f x ≤ f a := by
  have hsum : (∑ i, u i * g i x) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hu i) (hfeas i)
  have h := hmax x hx
  unfold lagrangian at h
  simp [hcomp] at h
  linarith

/-- Section 12.6's logarithmic objective is bounded by its value at (0,3). -/
theorem logarithmic_optimum :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 3 ∧ 2 * (0 : ℝ) + 3 ≤ 3 ∧
    Real.log (0 + 1) + 3 = 3 ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 2 * x + y ≤ 3 → Real.log (x + 1) + y ≤ 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by simp, ?_⟩
  intro x y hx _ h
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x + 1 by linarith)
  linarith

def quadraticObjective (x y : ℝ) : ℝ :=
  15 * x + 30 * y + 4 * x * y - 2 * x ^ 2 - 4 * y ^ 2

/-- Section 12.7's quadratic program, with a square decomposition and multiplier 3. -/
theorem quadratic_optimum :
    (0 : ℝ) ≤ 12 ∧ (0 : ℝ) ≤ 9 ∧ (12 : ℝ) + 2 * 9 ≤ 30 ∧
    quadraticObjective 12 9 = 270 ∧
    ∀ x y : ℝ, x + 2 * y ≤ 30 → quadraticObjective x y ≤ 270 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [quadraticObjective], ?_⟩
  intro x y h
  unfold quadraticObjective
  nlinarith [sq_nonneg (x - y - 3), sq_nonneg (y - 9)]

end HillierLieberman.Chapter12
