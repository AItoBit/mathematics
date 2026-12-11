import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Filter
open scoped BigOperators Topology ComplexConjugate

namespace SteinShakarchi.Chapter04

/-- The coefficient estimate used in the isoperimetric proof. -/
theorem skew_coefficient_bound (a b : ℂ) :
    ‖conj a * b - conj b * a‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  calc
    _ ≤ ‖conj a * b‖ + ‖conj b * a‖ := norm_sub_le _ _
    _ = 2 * ‖a‖ * ‖b‖ := by simp only [norm_mul, Complex.norm_conj]; ring
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The same estimate after weighting each Fourier coefficient by its frequency. -/
theorem weighted_skew_bound (n : ℤ) (a b : ℂ) :
    ‖(n : ℂ) * (conj a * b - conj b * a)‖ ≤
      (n : ℝ) ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hi : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n.natAbs with h | h
    · simp [h]
    · have hh : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast h
      simpa [pow_two] using mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n.natAbs : ℝ))
  rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_natAbs]
  calc
    _ ≤ (n.natAbs : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (skew_coefficient_bound a b) (by positivity)
    _ ≤ _ := by
      have he : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by rw [Int.cast_natAbs, Int.cast_abs, sq_abs]
      rw [he] at hi
      exact mul_le_mul_of_nonneg_right hi (by positivity)

noncomputable def phase (k : ℤ) (γ : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * (γ : ℂ) * (2 * Real.pi * Complex.I))

theorem phase_ne_one {k : ℤ} (hk : k ≠ 0) {γ : ℝ} (hγ : Irrational γ) :
    phase k γ ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hπ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have he : (k : ℂ) * (γ : ℂ) = (m : ℂ) := mul_right_cancel₀ hπ hm
  have hr : (k : ℝ) * γ = (m : ℝ) := by exact_mod_cast he
  apply (irrational_iff_ne_rational γ).mp hγ m k
  exact (eq_div_iff (by exact_mod_cast hk : (k : ℝ) ≠ 0)).mpr ((mul_comm _ _).trans hr)

theorem norm_phase (k : ℤ) (γ : ℝ) : ‖phase k γ‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- Nonconstant unit phases have vanishing Cesàro averages. -/
theorem geometric_average_tendsto_zero {z : ℂ} (hz : z ≠ 1) (hn : ‖z‖ = 1) :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, z ^ j) / (N : ℂ)) atTop (𝓝 0) := by
  have hb (N : ℕ) : ‖(∑ j ∈ Finset.range N, z ^ j) / (N : ℂ)‖ ≤
      (2 / ‖z - 1‖ : ℝ) / (N : ℝ) := by
    rw [geom_sum_eq hz, norm_div, norm_div, Complex.norm_natCast]
    gcongr
    simpa [norm_pow, hn, one_add_one_eq_two] using norm_sub_le (z ^ N) (1 : ℂ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hb
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

theorem irrational_rotation_mode_average {k : ℤ} (hk : k ≠ 0) {γ : ℝ}
    (hγ : Irrational γ) :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, phase k γ ^ j) / (N : ℂ)) atTop (𝓝 0) :=
  geometric_average_tendsto_zero (phase_ne_one hk hγ) (norm_phase k γ)

/-- Continuity of a lacunary series with a geometric envelope.
For the chapter's series, q is 2 to the power −α. -/
theorem continuous_lacunary_series {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Continuous (fun x : ℝ =>
      ∑' n : ℕ, (q : ℂ) ^ n * Complex.exp (((2 : ℂ) ^ n) * (x : ℂ) * Complex.I)) := by
  apply continuous_tsum (fun n => by fun_prop) (summable_geometric_of_lt_one hq hq')
  intro n x
  have h : (((2 : ℂ) ^ n) * (x : ℂ) * Complex.I).re = 0 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self]
  simp [norm_mul, norm_pow, Complex.norm_exp, h, abs_of_nonneg hq]

/-- The continuity assertion of Theorem 3.1, with the original coefficients. -/
theorem continuous_weierstrass_fourier {α : ℝ} (hα : 0 < α) :
    Continuous (fun x : ℝ =>
      ∑' n : ℕ, Complex.ofReal ((2 : ℝ) ^ (-(n : ℝ) * α)) *
        Complex.exp (((2 : ℂ) ^ n) * (x : ℂ) * Complex.I)) := by
  have h := continuous_lacunary_series
    (q := (2 : ℝ) ^ (-α)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα))
  have hcoeff (n : ℕ) : Complex.ofReal ((2 : ℝ) ^ (-(n : ℝ) * α)) =
      (Complex.ofReal ((2 : ℝ) ^ (-α))) ^ n := by
    rw [show -(n : ℝ) * α = (-α) * (n : ℝ) by ring,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_pow]
  simpa only [hcoeff] using h

end SteinShakarchi.Chapter04
