import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# Stein and Shakarchi, Complex Analysis, Chapter 7

Mathlib's proof of the unconditional prime number theorem uses Wiener–Ikehara.
The real-variable counting function below counts primes up to the natural floor of its argument.
-/

open Asymptotics Complex Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace SteinShakarchi.Chapter07

theorem zeta_euler_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
  riemannZeta_eulerProduct_hasProd hs

theorem zeta_zeros_closed_left_half_plane {s : ℂ} (hs : s.re ≤ 0) :
    riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) :=
  riemannZeta_eq_zero_iff_of_re_nonpos hs

theorem zeta_zeros_outside_closed_strip {s : ℂ} (hs : s.re < 0 ∨ 1 < s.re) :
    riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
  rcases hs with h | h
  · exact zeta_zeros_closed_left_half_plane h.le
  · refine ⟨fun hz ↦ (riemannZeta_ne_zero_of_one_lt_re h hz).elim, ?_⟩
    rintro ⟨n, rfl⟩
    exact riemannZeta_neg_two_mul_nat_add_one n

/-- The geometric line with the pole removed. -/
theorem zeta_nonzero_on_one_line {s : ℂ} (hs : s.re = 1) (hpole : s ≠ 1) :
    riemannZeta s ≠ 0 :=
  DirichletCharacter.LFunction_modOne_eq (χ := 1) ▸
    DirichletCharacter.LFunction_ne_zero_of_re_eq_one (1 : DirichletCharacter ℂ 1) hs
      (.inr hpole)

theorem nontrivial_zeta_zero_in_open_strip {s : ℂ} (hz : riemannZeta s = 0)
    (ht : ∀ n : ℕ, s ≠ -2 * ((n : ℂ) + 1)) :
    0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra! h
    obtain ⟨n, hn⟩ := (zeta_zeros_closed_left_half_plane h).mp hz
    exact ht n hn
  · exact lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz

theorem zeta_trigonometric_inequality (t : ℝ) :
    0 ≤ 3 + 4 * Real.cos t + Real.cos (2 * t) := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (1 + Real.cos t)]

theorem zeta_three_point_norm_bound {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖riemannZeta σ ^ 3 * riemannZeta (σ + I * t) ^ 4 *
      riemannZeta (σ + 2 * I * t)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one
    (χ := (1 : DirichletCharacter ℂ 1)) (x := σ - 1) (sub_pos.mpr hσ) t
  simpa [DirichletCharacter.LFunctionTrivChar, ← ofReal_add, ← ofReal_one] using h

/-- The Dirichlet-series logarithm on the half-plane of absolute convergence. -/
theorem zeta_exp_log_series {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) / Real.log n) /
      (n : ℂ) ^ s) = riemannZeta s := by
  rw [← LSeries_def₀ (f := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) / Real.log n)
    (by simp)]
  exact riemannZeta_eq_exp_LSeries hs

theorem zeta_log_coefficient_nonneg (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n / Real.log n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg _)

theorem zeta_three_point_log_bound {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ Real.log ‖riemannZeta σ ^ 3 * riemannZeta (σ + I * t) ^ 4 *
      riemannZeta (σ + 2 * I * t)‖ :=
  Real.log_nonneg (zeta_three_point_norm_bound hσ t)

theorem zeta_negative_log_derivative {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s) =
      -deriv riemannZeta s / riemannZeta s := by
  rw [← LSeries_def₀ (f := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (by simp)]
  exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

theorem chebyshev_psi_sum (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n :=
  Chebyshev.psi_eq_sum_Icc x

theorem von_mangoldt_prime_power {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]

noncomputable def psiOne (x : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..x, Chebyshev.psi u

theorem psi_integral_secant {a b : ℝ} (hab : a ≤ b) :
    (b - a) * Chebyshev.psi a ≤ (∫ u in a..b, Chebyshev.psi u) ∧
      (∫ u in a..b, Chebyshev.psi u) ≤ (b - a) * Chebyshev.psi b := by
  have hi := Chebyshev.psi_mono.intervalIntegrable (μ := volume) (a := a) (b := b)
  constructor
  · simpa using intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
      (fun x hx ↦ Chebyshev.psi_mono hx.1)
  · simpa using intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
      (fun x hx ↦ Chebyshev.psi_mono hx.2)

theorem psi_one_sub {a b : ℝ} :
    psiOne b - psiOne a = ∫ u in a..b, Chebyshev.psi u := by
  unfold psiOne
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Chebyshev.psi_mono.intervalIntegrable (a := (1 : ℝ)) (b := a))
    (Chebyshev.psi_mono.intervalIntegrable (a := a) (b := b)), add_sub_cancel_left]

theorem prime_number_theorem_of_psi
    (hpsi : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1)) :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
      (fun x ↦ x / Real.log x) := by
  have htheta : Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
    simpa using (hpsi.sub Chebyshev.isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero).congr
      fun x ↦ by grind [Pi.sub_apply]
  have h := htheta.add Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero
  rw [add_zero] at h
  rw [isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1]; grind [Real.log_pos])]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1]
  grind [Pi.div_apply, Real.log_pos]

/-- The book's second reduction, using secants of the integral of the monotone function ψ. -/
theorem psi_asymptotic_of_psi_one
    (h : Tendsto (fun x : ℝ ↦ psiOne x / (x ^ 2 / 2)) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  have hsec {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      Tendsto (fun x : ℝ ↦ (psiOne (b * x) - psiOne (a * x)) / ((b - a) * x ^ 2))
        atTop (𝓝 ((a + b) / 2)) := by
    have hb : 0 < b := ha.trans hab
    have hscale (c : ℝ) (hc : 0 < c) :
        Tendsto (fun x : ℝ ↦ psiOne (c * x) / x ^ 2) atTop (𝓝 (c ^ 2 / 2)) := by
      have hs := (h.comp ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)).mul_const (c ^ 2 / 2)
      rw [one_mul] at hs
      refine hs.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Function.comp_def, id_eq]
      have hc0 := hc.ne'
      have hx0 := hx.ne'
      field_simp
    have hs := ((hscale b hb).sub (hscale a ha)).div_const (b - a)
    have hd := (sub_pos.mpr hab).ne'
    rw [show (b ^ 2 / 2 - a ^ 2 / 2) / (b - a) = (a + b) / 2 by field_simp; ring] at hs
    refine hs.congr fun x ↦ ?_
    simp only [← sub_div, div_div, mul_comm (x ^ 2) (b - a)]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨a, ha, ha1⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) (by linarith : 2*l-1 < 1))
    have ha0 := (le_max_left (0 : ℝ) (2*l-1)).trans_lt ha
    have hal : l < (a + 1) / 2 := by linarith [(le_max_right (0 : ℝ) (2*l-1)).trans_lt ha]
    filter_upwards [(tendsto_order.1 (hsec ha0 ha1)).1 l hal, eventually_gt_atTop (0 : ℝ)]
      with x hxlt hx
    have hab : a * x ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1.le) hx.le]
    have hb := (psi_integral_secant hab).2
    rw [← psi_one_sub] at hb
    rw [one_mul] at hxlt
    apply hxlt.trans_le
    have hd : 0 < (1 - a) * x ^ 2 := by positivity
    apply (div_le_iff₀ hd).2
    calc
      psiOne x - psiOne (a * x) ≤ (x - a * x) * Chebyshev.psi x := hb
      _ = Chebyshev.psi x / x * ((1 - a) * x ^ 2) := by field_simp
  · intro u hu
    obtain ⟨b, hb, hbu⟩ := exists_between (by linarith : (1 : ℝ) < 2*u-1)
    have hub : (1 + b) / 2 < u := by linarith
    filter_upwards [(tendsto_order.1 (hsec zero_lt_one hb)).2 u hub, eventually_gt_atTop (0 : ℝ)]
      with x hxlt hx
    have hab : x ≤ b * x := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) hx.le]
    have ha := (psi_integral_secant hab).1
    rw [← psi_one_sub] at ha
    rw [one_mul] at hxlt
    refine lt_of_le_of_lt ?_ hxlt
    have hd : 0 < (b - 1) * x ^ 2 := by positivity
    apply (le_div_iff₀ hd).2
    calc
      Chebyshev.psi x / x * ((b - 1) * x ^ 2) = (b * x - x) * Chebyshev.psi x := by
        field_simp
      _ ≤ psiOne (b * x) - psiOne x := ha

theorem prime_number_theorem_psi :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) :=
  Chebyshev.tendsto_psi_div_atTop

theorem prime_number_theorem :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
      (fun x ↦ x / Real.log x) :=
  prime_number_theorem_of_psi prime_number_theorem_psi

/-- Exercise 3(a), the reciprocal zeta series. -/
theorem reciprocal_zeta_moebius_series {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = ∑' n : ℕ, (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ s := by
  rw [← LSeries_def₀ (f := fun n ↦ (ArithmeticFunction.moebius n : ℂ)) (by simp)]
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  exact (eq_inv_of_mul_eq_one_right h).symm

end SteinShakarchi.Chapter07
