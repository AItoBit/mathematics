import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Selected results from Chapter 5 of Boyce, DiPrima, and Meade. -/

open PowerSeries
open scoped PowerSeries BigOperators

namespace Boyce.Chapter05

theorem geometric_power_series {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ :=
  hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs])

theorem formal_derivative_coeff (a : ℕ → ℝ) (n : ℕ) :
    coeff n (derivative (mk a)) = (n + 1 : ℝ) * a (n + 1) := by
  rw [coeff_derivative, coeff_mk, mul_comm]

theorem formal_second_derivative_coeff (a : ℕ → ℝ) (n : ℕ) :
    coeff n (derivative (derivative (mk a))) =
      (n + 2 : ℝ) * (n + 1 : ℝ) * a (n + 2) := by
  rw [coeff_derivative, formal_derivative_coeff]
  push_cast
  ring

theorem harmonic_series_iff (a : ℕ → ℝ) :
    derivative (derivative (mk a)) + mk a = 0 ↔
      ∀ n : ℕ, (n + 2 : ℝ) * (n + 1 : ℝ) * a (n + 2) + a n = 0 := by
  constructor
  · intro h n
    simpa only [map_add, map_zero, formal_second_derivative_coeff, coeff_mk] using
      congrArg (coeff n) h
  · intro h
    ext n
    simpa only [map_add, map_zero, formal_second_derivative_coeff, coeff_mk] using h n

theorem airy_constant_coefficient (a : ℕ → ℝ) :
    coeff 0 (derivative (derivative (mk a)) - X * mk a) = 2 * a 2 := by
  rw [map_sub, formal_second_derivative_coeff]
  simp

theorem airy_recurrence_coefficient (a : ℕ → ℝ) (n : ℕ) :
    coeff (n + 1) (derivative (derivative (mk a)) - X * mk a) =
      (n + 3 : ℝ) * (n + 2 : ℝ) * a (n + 3) - a n := by
  rw [map_sub, coeff_succ_X_mul, coeff_mk, formal_second_derivative_coeff]
  push_cast
  ring

theorem airy_series_iff (a : ℕ → ℝ) :
    derivative (derivative (mk a)) - X * mk a = 0 ↔
      a 2 = 0 ∧ ∀ n : ℕ, (n + 3 : ℝ) * (n + 2 : ℝ) * a (n + 3) = a n := by
  constructor
  · intro h
    constructor
    · have h0 := congrArg (coeff 0) h
      rw [airy_constant_coefficient, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    · intro n
      have h1 := congrArg (coeff (n+1)) h
      rw [airy_recurrence_coefficient, map_zero, sub_eq_zero] at h1
      exact h1
  · rintro ⟨h0, h1⟩
    ext n
    cases n with
    | zero => simp [airy_constant_coefficient, h0]
    | succ n => simp [airy_recurrence_coefficient, h1 n]

/-- The coefficient equation for the formal normalized ordinary-point ODE. -/
theorem ordinary_point_coefficient (p q a : ℕ → ℝ) (n : ℕ) :
    coeff n (derivative (derivative (mk a)) + mk p * derivative (mk a) + mk q * mk a) =
      (n+2 : ℝ) * (n+1 : ℝ) * a (n+2) +
        (∑ ij ∈ Finset.antidiagonal n, p ij.1 * ((ij.2+1 : ℝ) * a (ij.2+1))) +
        ∑ ij ∈ Finset.antidiagonal n, q ij.1 * a ij.2 := by
  simp only [map_add, formal_second_derivative_coeff, coeff_mul, coeff_mk,
    formal_derivative_coeff]

/-- The indicial polynomial for the normalized regular-singular equation. -/
def indicial (p₀ q₀ r : ℝ) : ℝ := r * (r - 1) + p₀ * r + q₀

theorem euler_power_derivatives {x : ℝ} (hx : 0 < x) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ r) (r * x ^ (r-1)) x ∧
      HasDerivAt (fun t : ℝ ↦ r * t ^ (r-1))
        (r * ((r-1) * x ^ (r-1-1))) x := by
  refine ⟨?_, ?_⟩
  · simpa [mul_comm] using (Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne'))
  · convert (Real.hasDerivAt_rpow_const (p := r-1) (Or.inl hx.ne')).const_mul r using 1

theorem euler_power_characteristic {x : ℝ} (hx : 0 < x) (p q r : ℝ) :
    x^2 * (r * ((r-1) * x ^ (r-1-1))) + p*x*(r*x^(r-1)) + q*x^r =
      indicial p q r * x^r := by
  rw [Real.rpow_sub hx r 1, show r-1-1 = r-2 by ring, Real.rpow_sub hx r 2,
    Real.rpow_one, Real.rpow_two]
  unfold indicial
  field_simp [hx.ne']

theorem euler_power_root {x : ℝ} (hx : 0 < x) {p q r : ℝ} (hr : indicial p q r = 0) :
    x^2 * (r * ((r-1) * x ^ (r-1-1))) + p*x*(r*x^(r-1)) + q*x^r = 0 := by
  rw [euler_power_characteristic hx, hr, zero_mul]

/-- The coefficient of x^(r+n) after the Frobenius substitution. -/
def frobeniusCoeff (p q a : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  (r + n) * (r + n - 1) * a n +
    ∑ k ∈ Finset.range (n + 1), (p (n - k) * (r + k) + q (n - k)) * a k

theorem frobenius_coefficient_split (p q a : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    frobeniusCoeff p q a r n =
      indicial (p 0) (q 0) (r+n) * a n +
        ∑ k ∈ Finset.range n, (p (n-k) * (r+k) + q (n-k)) * a k := by
  unfold frobeniusCoeff indicial
  rw [Finset.sum_range_succ, Nat.sub_self]
  ring

theorem frobenius_indicial_necessary (p q a : ℕ → ℝ) (r : ℝ)
    (ha : a 0 ≠ 0) (h₀ : frobeniusCoeff p q a r 0 = 0) :
    indicial (p 0) (q 0) r = 0 := by
  rw [frobenius_coefficient_split] at h₀
  simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty] at h₀
  exact (mul_eq_zero.mp h₀).resolve_right ha

theorem frobenius_recurrence (p q a : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (hn : indicial (p 0) (q 0) (r+n) ≠ 0) (h : frobeniusCoeff p q a r n = 0) :
    a n = -(∑ k ∈ Finset.range n, (p (n-k) * (r+k) + q (n-k)) * a k) /
      indicial (p 0) (q 0) (r+n) := by
  apply (eq_div_iff hn).mpr
  rw [frobenius_coefficient_split] at h
  linear_combination h

theorem larger_indicial_root_no_obstruction {p₀ q₀ r₁ r₂ : ℝ}
    (h₁ : indicial p₀ q₀ r₁ = 0) (h₂ : indicial p₀ q₀ r₂ = 0)
    (hlt : r₂ < r₁) {n : ℕ} (hn : 0 < n) :
    indicial p₀ q₀ (r₁+n) ≠ 0 := by
  have hd : (r₁-r₂) * (r₁+r₂+p₀-1) = 0 := by
    unfold indicial at h₁ h₂
    linear_combination h₁ - h₂
  have hp := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hlt.ne')
  have he : indicial p₀ q₀ (r₁+n) = (n : ℝ) * (r₁-r₂+n) := by
    unfold indicial at h₁ ⊢
    linear_combination h₁ + (n : ℝ) * hp
  rw [he]
  exact mul_ne_zero (by exact_mod_cast hn.ne') (by positivity)

theorem bessel_indicial (ν r : ℝ) : indicial 1 (-ν^2) r = r^2 - ν^2 := by
  unfold indicial
  ring

/-- The formal Bessel operator of order zero. -/
noncomputable def besselZero (f : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  X^2 * derivative (derivative f) + X * derivative f + X^2 * f

theorem bessel_zero_coefficient (a : ℕ → ℝ) (n : ℕ) :
    coeff (n+2) (besselZero (mk a)) = (n+2 : ℝ)^2 * a (n+2) + a n := by
  unfold besselZero
  rw [map_add, map_add, coeff_X_pow_mul, coeff_X_pow_mul, coeff_succ_X_mul,
    formal_derivative_coeff, formal_second_derivative_coeff, coeff_mk]
  push_cast
  ring

theorem bessel_zero_recurrence (a : ℕ → ℝ) (h : besselZero (mk a) = 0) (n : ℕ) :
    a (n+2) = -a n / (n+2 : ℝ)^2 := by
  have he := congrArg (coeff (n+2)) h
  rw [bessel_zero_coefficient, map_zero] at he
  apply (eq_div_iff (by positivity : (n+2 : ℝ)^2 ≠ 0)).mpr
  linear_combination he

theorem bessel_zero_series_iff (a : ℕ → ℝ) :
    besselZero (mk a) = 0 ↔
      a 1 = 0 ∧ ∀ n : ℕ, a (n+2) = -a n / (n+2 : ℝ)^2 := by
  have h₀ : coeff 0 (besselZero (mk a)) = 0 := by
    unfold besselZero
    rw [map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul']
    simp
  have h₁ : coeff 1 (besselZero (mk a)) = a 1 := by
    unfold besselZero
    rw [map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul',
      show (1 : ℕ) = 0 + 1 by rfl, coeff_succ_X_mul, formal_derivative_coeff, coeff_mk]
    norm_num
  constructor
  · intro h
    exact ⟨h₁.symm.trans (by rw [h, map_zero]), bessel_zero_recurrence a h⟩
  · rintro ⟨ha, h⟩
    ext n
    rw [map_zero]
    obtain _ | _ | n := n
    · exact h₀
    · exact h₁.trans ha
    · rw [bessel_zero_coefficient]
      have he := (eq_div_iff (by positivity : (n+2 : ℝ)^2 ≠ 0)).mp (h n)
      linear_combination he

/-- The terms of the analytic J₀ series after collecting the even powers. -/
noncomputable def besselJ0Term (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ)^n * (x^2/4)^n / (n.factorial : ℝ)^2

theorem bessel_j0_series_summable (x : ℝ) : Summable (besselJ0Term x) := by
  refine (Real.summable_pow_div_factorial (x^2/4)).of_norm_bounded ?_
  intro n
  have ha : 0 ≤ (x^2/4 : ℝ)^n := by positivity
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have ho : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [besselJ0Term, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)^2)]
  apply div_le_div_of_nonneg_left ha hn
  nlinarith

end Boyce.Chapter05
