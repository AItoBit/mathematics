import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BurdenFaires.Chapter04

def forwardDifference {K : Type*} [Field K] (f : K → K) (x h : K) : K :=
  (f (x + h) - f x) / h

def centeredDifference {K : Type*} [Field K] (f : K → K) (x h : K) : K :=
  (f (x + h) - f (x - h)) / (2 * h)

/-- Exercise 4.1.2(a), using the printed table entries as exact decimals. -/
theorem forward_table_example :
    forwardDifference (fun t : ℚ => if t = -3 / 10 then 19507 / 10000 else 20421 / 10000)
      (-3 / 10) (1 / 10) = 914 / 1000 := by
  norm_num [forwardDifference]

theorem centered_cubic_error (x h : ℝ) (hh : h ≠ 0) :
    centeredDifference (fun t => t ^ 3) x h = 3 * x ^ 2 + h ^ 2 := by
  unfold centeredDifference
  field_simp
  ring

def fivePoint {K : Type*} [Field K] (f : K → K) (x h : K) : K :=
  (f (x - 2 * h) - 8 * f (x - h) + 8 * f (x + h) - f (x + 2 * h)) / (12 * h)

/-- The centered five-point stencil differentiates every quartic exactly. -/
theorem fivePoint_quartic (a b c d e x h : ℝ) (hh : h ≠ 0) :
    fivePoint (fun t => a + b*t + c*t^2 + d*t^3 + e*t^4) x h =
      b + 2*c*x + 3*d*x^2 + 4*e*x^3 := by
  unfold fivePoint
  field_simp
  ring

def richardson {K : Type*} [Field K] (factor coarse fine : K) : K :=
  (factor * fine - coarse) / (factor - 1)

/-- The order-four Richardson step removes the fourth-order term. -/
theorem richardson_fourth_order (target c d h : ℝ) :
    richardson 16 (target + c*h^4 + d*h^6)
      (target + c*(h/2)^4 + d*(h/2)^6) = target - d*h^6/20 := by
  unfold richardson
  ring

def trapezoid {K : Type*} [Field K] (f : K → K) (a b : K) : K :=
  (b - a) * (f a + f b) / 2

def simpson {K : Type*} [Field K] (f : K → K) (a b : K) : K :=
  (b - a) * (f a + 4 * f ((a + b) / 2) + f b) / 6

/-- The monomial moment checks for Simpson's degree of precision. -/
theorem simpson_monomials (a b : ℝ) :
    (∀ n : Fin 4, simpson (fun x => x ^ n.val) a b = ∫ x in a..b, x ^ n.val) := by
  intro n
  fin_cases n <;> rw [integral_pow] <;> unfold simpson <;> norm_num <;> ring

theorem simpson_quartic_error (a b : ℝ) :
    simpson (fun x => x ^ 4) a b - (∫ x in a..b, x ^ 4) = (b - a) ^ 5 / 120 := by
  rw [integral_pow]
  unfold simpson
  norm_num
  ring

/-- The one-panel case of the second-column Romberg/Simpson identity. -/
theorem romberg_one_panel (f : ℝ → ℝ) (a b : ℝ) :
    richardson 4 (trapezoid f a b)
      (trapezoid f a ((a + b) / 2) + trapezoid f ((a + b) / 2) b) = simpson f a b := by
  unfold richardson trapezoid simpson
  ring

/-- Halving a panel divides the quartic Simpson error by 16 after adding both halves. -/
theorem split_simpson_quartic_error (a b : ℝ) :
    let m := (a + b) / 2
    (simpson (fun x => x ^ 4) a m - (∫ x in a..m, x ^ 4)) +
      (simpson (fun x => x ^ 4) m b - (∫ x in m..b, x ^ 4)) = (b - a) ^ 5 / 1920 := by
  dsimp only
  rw [simpson_quartic_error, simpson_quartic_error]
  ring

noncomputable def gaussTwo (f : ℝ → ℝ) : ℝ :=
  let r := Real.sqrt (1 / 3 : ℝ)
  f (-r) + f r

theorem gauss_two_monomials (n : Fin 4) :
    gaussTwo (fun x => x ^ n.val) = ∫ x in (-1 : ℝ)..1, x ^ n.val := by
  let r := Real.sqrt (1 / 3 : ℝ)
  have hr : r ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  unfold gaussTwo
  change (-r) ^ n.val + r ^ n.val = _
  fin_cases n <;> rw [integral_pow] <;> norm_num <;> nlinarith

theorem gauss_two_quartic_error :
    gaussTwo (fun x => x ^ 4) - (∫ x in (-1 : ℝ)..1, x ^ 4) = -8 / 45 := by
  let r := Real.sqrt (1 / 3 : ℝ)
  have hr : r ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hr4 : r ^ 4 = 1 / 9 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hr]
    norm_num
  rw [integral_pow]
  change (-r) ^ 4 + r ^ 4 - _ = _
  rw [show (-r) ^ 4 = r ^ 4 by ring, hr4]
  norm_num

/-- The adaptive Simpson correction integrates a quartic monomial exactly. -/
theorem adaptive_simpson_quartic (a b : ℝ) :
    let f := fun x : ℝ => x ^ 4
    let m := (a + b) / 2
    let fine := simpson f a m + simpson f m b
    fine + (fine - simpson f a b) / 15 = ∫ x in a..b, x ^ 4 := by
  dsimp only
  rw [integral_pow]
  unfold simpson
  norm_num
  ring

noncomputable def gaussThree (f : ℝ → ℝ) : ℝ :=
  let r := Real.sqrt (3 / 5 : ℝ)
  (5 / 9) * f (-r) + (8 / 9) * f 0 + (5 / 9) * f r

theorem gauss_three_monomials (n : Fin 6) :
    gaussThree (fun x => x ^ n.val) = ∫ x in (-1 : ℝ)..1, x ^ n.val := by
  let r := Real.sqrt (3 / 5 : ℝ)
  have hr : r ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hr4 : r ^ 4 = 9 / 25 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hr]
    norm_num
  unfold gaussThree
  change (5 / 9) * (-r) ^ n.val + (8 / 9) * (0 : ℝ) ^ n.val +
    (5 / 9) * r ^ n.val = _
  fin_cases n <;> rw [integral_pow] <;> norm_num <;> nlinarith

end BurdenFaires.Chapter04
