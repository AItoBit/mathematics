import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §8.2 — The Simplex Method
Fourth edition. Reduced costs, the ratio test, Phase I, and selected pivots.
-/
namespace Strang.Section08_02
open Matrix

/-- After substituting basic variables, nonnegative reduced costs certify optimality. -/
theorem reduced_cost_certificate {n : Type*} [Fintype n] (r x : n → ℝ) (z : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, 0 ≤ x i) :
    z ≤ z + r ⬝ᵥ x := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hr i) (hx i))

/-- A basic variable with positive direction coefficient puts an upper bound
on the entering variable; coefficients of the other sign impose no bound. -/
theorem ratio_test {n : Type*} (b d : n → ℝ) (t : ℝ)
    (hb : ∀ i, 0 ≤ b i) (ht : 0 ≤ t) :
    (∀ i, 0 ≤ b i - t*d i) ↔ ∀ i, 0 < d i → t ≤ b i/d i := by
  constructor
  · intro h i hi
    exact (le_div_iff₀ hi).2 (sub_nonneg.mp (h i))
  · intro h i
    apply sub_nonneg.mpr
    by_cases hi : 0 < d i
    · exact (le_div_iff₀ hi).1 (h i hi)
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hi)).trans (hb i)

/-- A negative reduced cost on an unlimited positive ray implies unboundedness. -/
theorem descending_ray (z r bound : ℝ) (hr : r < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ z + r*t < bound := by
  let t := (|z-bound|+1)/(-r)
  have hd : 0 < -r := neg_pos.mpr hr
  have ht : t*(-r) = |z-bound|+1 := div_mul_cancel₀ _ hd.ne'
  refine ⟨t, div_nonneg (by linarith [abs_nonneg (z-bound)]) hd.le, ?_⟩
  nlinarith only [ht,le_abs_self (z-bound)]

/-- Exercise 1. The smaller ratio is 2, so the fifth variable leaves.
Both equality constraints hold at the new basic feasible point. -/
theorem exercise01_pivot :
    (2 : ℝ)/1 < 4/1 ∧ (2:ℝ)*0 - 4*0 + 2 + 2 = 4 ∧
    (3:ℝ)*0 + 5*0 + 2 + 0 = 2 := by
  norm_num

/-- Exercises 1–2. The pivot sends x₃ to 2 and x₅ to 0.
The new corner (0,0,2,2,0) has cost -2, a global lower bound. -/
theorem exercise01_02 (x₁ x₂ x₃ x₅ : ℝ) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hx₅ : 0 ≤ x₅) (h : 3*x₁+5*x₂+x₃+x₅ = 2) :
    -2 ≤ x₁+x₂-x₃ ∧
    (x₁+x₂-x₃ = -2 ↔ x₁=0 ∧ x₂=0 ∧ x₃=2 ∧ x₅=0) := by
  refine ⟨by linarith,?_⟩
  constructor
  · intro he
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num

/-- Exercise 6(a). The auxiliary feasible point x=0, w=b. -/
theorem phase_one_start {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (hb : ∀ i, 0 ≤ b i) :
    ∃ x : n → ℝ, ∃ w : m → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ i, 0 ≤ w i) ∧ A *ᵥ x + w = b :=
  ⟨0,b,by simp,hb,by simp⟩

/-- Zero Phase I objective is equivalent to feasibility of the original problem. -/
theorem phase_one_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ x : n → ℝ, ∃ w : m → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ i, 0 ≤ w i) ∧
      A *ᵥ x + w = b ∧ (∑ i, w i) = 0) ↔
    (∃ x : n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) := by
  constructor
  · rintro ⟨x,w,hx,hw,hb,hs⟩
    have hz : w = 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hw k)).mp hs i (Finset.mem_univ i)
    exact ⟨x,hx,by simpa [hz] using hb⟩
  · rintro ⟨x,hx,hb⟩
    exact ⟨x,0,hx,by simp,by simpa using hb,by simp⟩

/-- Exercise 8. The unique optimal point is (3,3), with attained cost 9. -/
theorem exercise08 (x y : ℝ) (h : 12 ≤ x+3*y) (hxy : y ≤ x) :
    9 ≤ 2*x+y ∧ (2*x+y = 9 ↔ x = 3 ∧ y = 3) := by
  refine ⟨by linarith,?_⟩
  constructor
  · intro he
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

end Strang.Section08_02
