import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace BurdenFaires.Chapter08

/-- Squared residual for a finite linear regression problem. -/
def leastSquaresError {I : Type*} [Fintype I] (x y : I → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, (y i - (a + b * x i)) ^ 2

/-- The two normal equations certify global optimality of an affine fit. -/
theorem normal_equations_minimize {I : Type*} [Fintype I]
    (x y : I → ℝ) (a b c d : ℝ)
    (h₀ : (∑ i, (y i - (a + b * x i))) = 0)
    (h₁ : (∑ i, x i * (y i - (a + b * x i))) = 0) :
    leastSquaresError x y a b ≤ leastSquaresError x y c d := by
  have hsum :
      (∑ i, (y i - (c + d * x i)) ^ 2) =
        (∑ i, (y i - (a + b * x i)) ^ 2) + (∑ i, ((c - a) + (d - b) * x i) ^ 2) := by
    calc
      _ = ∑ i, ((y i - (a + b * x i)) ^ 2 + ((c - a) + (d - b) * x i) ^ 2 -
          2 * (c - a) * (y i - (a + b * x i)) -
          2 * (d - b) * (x i * (y i - (a + b * x i)))) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          h₀, h₁, mul_zero, sub_zero]
  unfold leastSquaresError
  rw [hsum]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The first nonconstant Gram–Schmidt polynomial on [0,1] is orthogonal to 1. -/
theorem shifted_linear_orthogonal :
    (∫ t in (0 : ℝ)..1, t - 1 / 2) = 0 := by
  have hi : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi hc, integral_id, intervalIntegral.integral_const]
  norm_num

def chebyshevT₃ (x : ℝ) : ℝ := 4 * x ^ 3 - 3 * x

theorem chebyshev_three_cos (t : ℝ) : chebyshevT₃ (Real.cos t) = Real.cos (3 * t) := by
  rw [show 3 * t = 2 * t + t by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  unfold chebyshevT₃
  linear_combination (2 * Real.cos t) * Real.sin_sq_add_cos_sq t

theorem chebyshev_three_nodes :
    chebyshevT₃ 0 = 0 ∧ chebyshevT₃ (Real.sqrt 3 / 2) = 0 ∧
      chebyshevT₃ (-(Real.sqrt 3 / 2)) = 0 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by norm_num [chebyshevT₃], ?_, ?_⟩ <;>
    unfold chebyshevT₃ <;> nlinarith [congrArg (fun x : ℝ => x * Real.sqrt 3) hs]

/-- Exercise 8.4.1, the exact coefficient matching for the [1/1] approximant to exp(2x). -/
theorem pade_exp_two_degree_two (x : ℚ) :
    (1 - x) * (1 + 2 * x + 2 * x ^ 2) - (1 + x) = -2 * x ^ 3 := by
  ring

/-- Exercise 8.4.3, cross-multiplied matching through degree five for exp(x). -/
theorem pade_exp_degree_five (x : ℚ) :
    (1 - 3*x/5 + 3*x^2/20 - x^3/60) *
      (1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120) -
      (1 + 2*x/5 + x^2/20) = x^6 * (-11/7200 + x/1800 - x^2/7200) := by
  ring

/-- Odd functions have zero interval integral on a symmetric interval. -/
theorem odd_symmetric_integral (f : ℝ → ℝ) (a : ℝ) (h : ∀ x, f (-x) = -f x) :
    (∫ x in -a..a, f x) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  simp_rw [h, intervalIntegral.integral_neg, neg_neg] at hcomp
  linarith

/-- The mixed sine–cosine product integrates to zero on a symmetric interval. -/
theorem sine_cosine_orthogonal (a m n : ℝ) :
    (∫ x in -a..a, Real.sin (m * x) * Real.cos (n * x)) = 0 := by
  apply odd_symmetric_integral
  intro x
  simp [Real.sin_neg, Real.cos_neg]

/-- Exercise 8.6.1(d), the exact quarter-period samples of the printed interpolant. -/
theorem trigonometric_sample_values :
    let f := fun x : ℝ => -1 / 2 - Real.cos (2*x) / 2 + Real.sin x
    f 0 = -1 ∧ f (Real.pi/2) = 1 ∧ f Real.pi = -1 ∧ f (-Real.pi/2) = -1 := by
  dsimp only
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, show 2 * (-Real.pi / 2) = -Real.pi by ring]
  simp [Real.cos_two_mul, show -Real.pi / 2 = -(Real.pi / 2) by ring]
  norm_num

/-- The cubic Chebyshev polynomial is bounded by one on its defining interval. -/
theorem chebyshev_three_bound {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    |chebyshevT₃ x| ≤ 1 := by
  rw [abs_le]
  unfold chebyshevT₃
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + x) (sq_nonneg (2*x - 1))]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - x) (sq_nonneg (2*x + 1))]

/-- The DFT sum is evaluation of the data polynomial at a power of its base. -/
theorem dft_polynomial_evaluation {K : Type*} [CommSemiring K]
    (indices : Finset ℕ) (y : ℕ → K) (z : K) (k : ℕ) :
    (∑ j ∈ indices, y j * z ^ (j * k)) = ∑ j ∈ indices, y j * (z ^ k) ^ j := by
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, Nat.mul_comm k j]

end BurdenFaires.Chapter08
