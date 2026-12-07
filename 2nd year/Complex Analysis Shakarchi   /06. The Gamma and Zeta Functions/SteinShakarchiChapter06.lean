import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Stein and Shakarchi, Complex Analysis, Chapter 6

The book's completed zeta function ξ is Mathlib's `completedRiemannZeta`.
-/

open Complex Filter Set MeasureTheory
open scoped Topology

namespace SteinShakarchi.Chapter06

section Gamma

theorem gamma_euler_integral {s : ℂ} (hs : 0 < s.re) :
    Gamma s = ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) :=
  Gamma_eq_integral hs

theorem gamma_holomorphic {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    DifferentiableAt ℂ Gamma s :=
  differentiableAt_Gamma s hs

theorem gamma_recurrence {s : ℂ} (hs : s ≠ 0) :
    Gamma (s + 1) = s * Gamma s :=
  Gamma_add_one s hs

theorem gamma_factorial (n : ℕ) : Gamma ((n : ℂ) + 1) = (n.factorial : ℂ) :=
  Gamma_nat_eq_factorial n

theorem gamma_meromorphic : Meromorphic Gamma := Meromorphic.Gamma

/-- The residue at `-n`, expressed in the local coordinate `z = s + n`. -/
theorem gamma_residue_neg_nat (n : ℕ) :
    Tendsto (fun z : ℂ ↦ z * Gamma (z - n)) (𝓝[≠] 0)
      (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  induction n with
  | zero => simpa using tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
    have hc : (↑(n + 1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hden : Tendsto (fun z : ℂ ↦ z - (↑(n + 1) : ℂ)) (𝓝[≠] 0)
        (𝓝 (-(↑(n + 1) : ℂ))) := by
      have h : Continuous (fun z : ℂ ↦ z - (↑(n + 1) : ℂ)) := by fun_prop
      simpa using (h.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    have heq : (fun z : ℂ ↦ z * Gamma (z - n) / (z - (↑(n + 1) : ℂ))) =ᶠ[𝓝[≠] 0]
        (fun z : ℂ ↦ z * Gamma (z - (↑(n + 1) : ℂ))) := by
      have hne : (0 : ℂ) ≠ ↑(n + 1) := Ne.symm hc
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)] with z hz
      have hd : z - (↑(n + 1) : ℂ) ≠ 0 := sub_ne_zero.mpr hz
      have ha : z - (↑(n + 1) : ℂ) + 1 = z - (n : ℂ) := by push_cast; ring
      rw [← ha, Gamma_add_one _ hd]
      field_simp
    have hvalue : ((-1 : ℂ) ^ n / (n.factorial : ℂ)) / -(↑(n + 1) : ℂ) =
        (-1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      simp only [div_div, mul_neg, div_neg]
      rw [mul_comm (n.factorial : ℂ), mul_one, neg_div]
    rw [← hvalue]
    exact (ih.div hden (neg_ne_zero.mpr hc)).congr' heq

theorem gamma_reflection (s : ℂ) :
    Gamma s * Gamma (1 - s) = (Real.pi : ℂ) / sin ((Real.pi : ℂ) * s) :=
  Complex.Gamma_mul_Gamma_one_sub s

theorem beta_integral_gamma {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    (∫ x : ℝ in 0..1, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (t - 1)) =
      Gamma s * Gamma t / Gamma (s + t) :=
  betaIntegral_eq_Gamma_mul_div s t hs ht

theorem reciprocal_gamma_entire : Differentiable ℂ (fun s : ℂ ↦ (Gamma s)⁻¹) :=
  differentiable_one_div_Gamma

theorem reciprocal_gamma_zero_iff (s : ℂ) :
    (Gamma s)⁻¹ = 0 ↔ ∃ n : ℕ, s = -(n : ℂ) := by
  rw [inv_eq_zero, Gamma_eq_zero_iff]

theorem reciprocal_gamma_simple_zero (n : ℕ) :
    HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹) ((-1 : ℂ) ^ n / (n.factorial : ℂ))⁻¹
      (-(n : ℂ)) ∧ ((-1 : ℂ) ^ n / (n.factorial : ℂ))⁻¹ ≠ 0 := by
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc : (-1 : ℂ) ^ n / (n.factorial : ℂ) ≠ 0 := div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hfac
  refine ⟨hasDerivAt_iff_tendsto_slope_zero.mpr ?_, inv_ne_zero hc⟩
  simpa [Gamma_neg_nat_eq_zero, smul_eq_mul, sub_eq_add_neg, add_comm, mul_comm] using
    (gamma_residue_neg_nat n).inv₀ hc

theorem gamma_euler_limit (s : ℂ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) ^ s * (n.factorial : ℂ) /
      ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) atTop (𝓝 (Gamma s)) :=
  Complex.GammaSeq_tendsto_Gamma s

end Gamma

section Zeta

theorem zeta_dirichlet_summable_iff (s : ℂ) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) ↔ 1 < s.re := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ s) 1).trans
      Complex.summable_one_div_nat_cpow)

theorem zeta_dirichlet_series {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s :=
  zeta_eq_tsum_one_div_nat_add_one_cpow hs

theorem completed_zeta_gamma_factor {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s =
      (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s := by
  rw [completedZeta_eq_tsum_of_one_lt_re hs, zeta_eq_tsum_one_div_nat_cpow hs]

theorem completed_zeta_theta_mellin {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s =
      mellin (fun t : ℝ ↦ (jacobiTheta₂ 0 (I * (t : ℂ)) - 1) / 2) (s / 2) := by
  have hre : 1 / 2 < (s / 2).re := by
    rw [div_ofNat_re]
    linarith
  have htheta (t : ℝ) :
      (HurwitzZeta.evenKernel 0 t : ℂ) = jacobiTheta₂ 0 (I * (t : ℂ)) := by
    simpa using HurwitzZeta.evenKernel_def 0 t
  simp_rw [mellin_div_const, completedRiemannZeta, HurwitzZeta.completedHurwitzZetaEven]
  congr 1
  simpa [HurwitzZeta.hurwitzEvenFEPair, Function.comp_def, htheta] using
    ((HurwitzZeta.hurwitzEvenFEPair 0).hasMellin hre).2.symm

theorem completed_zeta_continuation (s : ℂ) :
    completedRiemannZeta s = completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) :=
  completedRiemannZeta_eq s

theorem completed_zeta_regular_part_entire : Differentiable ℂ completedRiemannZeta₀ :=
  differentiable_completedZeta₀

theorem completed_zeta_holomorphic {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    DifferentiableAt ℂ completedRiemannZeta s :=
  differentiableAt_completedZeta h0 h1

theorem completed_zeta_functional_equation (s : ℂ) :
    completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

theorem completed_zeta_residue_one :
    Tendsto (fun s ↦ (s - 1) * completedRiemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
  completedRiemannZeta_residue_one

theorem completed_zeta_residue_zero :
    Tendsto (fun s ↦ s * completedRiemannZeta s) (𝓝[≠] 0) (𝓝 (-1)) := by
  have h : Tendsto (fun s : ℂ ↦ 1 - s) (𝓝[≠] 0) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous (fun s : ℂ ↦ 1 - s) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp_all
  simpa [Function.comp_def, completed_zeta_functional_equation, neg_mul] using
    (completed_zeta_residue_one.comp h).neg

theorem zeta_holomorphic {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta hs

theorem zeta_residue_one :
    Tendsto (fun s ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
  riemannZeta_residue_one

theorem zeta_regular_part {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ + riemannZeta₀ s :=
  riemannZeta_eq_inv_sub_add hs

theorem zeta_regular_part_entire : Differentiable ℂ riemannZeta₀ :=
  differentiable_riemannZeta₀

theorem zeta_functional_equation {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) (h1 : s ≠ 1) :
    riemannZeta (1 - s) =
      2 * (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s * cos ((Real.pi : ℂ) * s / 2) *
        riemannZeta s :=
  riemannZeta_one_sub hs h1

theorem zeta_trivial_zeros (n : ℕ) : riemannZeta (-2 * ((n : ℂ) + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one n

theorem zeta_euler_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
  riemannZeta_eulerProduct_hasProd hs

end Zeta

end SteinShakarchi.Chapter06
