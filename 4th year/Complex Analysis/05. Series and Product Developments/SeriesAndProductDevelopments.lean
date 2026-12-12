import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Ring

/-! # Ahlfors, Complex Analysis, Chapter 5

Locally uniform limits, infinite products, and the Dirichlet series for zeta.
-/

open Filter Set
open scoped BigOperators Topology

namespace Ahlfors.Chapter05

/-- The Weierstrass theorem for locally uniform limits of holomorphic functions. -/
theorem analytic_locally_uniform_limit {U : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) : AnalyticOnNhd ℂ f U :=
  (h.differentiableOn (Eventually.of_forall hF) hU).analyticOnNhd hU

/-- The finite telescoping identity underlying Section 2.2, Exercise 2. -/
theorem binary_product (z : ℂ) (n : ℕ) :
    (1 - z) * (∏ k ∈ Finset.range n, (1 + z ^ (2 ^ k))) = 1 - z ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ 2 n, pow_mul]
    ring

/-- Section 2.2, Exercise 2, expressed as a limit of ordered partial products. -/
theorem binary_product_limit {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 + z ^ (2 ^ k))) atTop
      (𝓝 (1 - z)⁻¹) := by
  have hne : 1 - z ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [← he, norm_one] at hz
    exact (lt_irrefl (1 : ℝ)) hz
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℕ) ^ n) atTop atTop := by
    exact Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  have hzero := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).comp hpow
  have heq (n : ℕ) :
      (∏ k ∈ Finset.range n, (1 + z ^ (2 ^ k))) =
        (1 - z)⁻¹ * (1 - z ^ (2 ^ n)) := by
    calc
      _ = (1 - z)⁻¹ * ((1 - z) * ∏ k ∈ Finset.range n, (1 + z ^ (2 ^ k))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = _ := by rw [binary_product]
  simp only [heq]
  simpa using (tendsto_const_nhds (x := (1 - z)⁻¹)).mul
    ((tendsto_const_nhds (x := (1 : ℂ))).sub hzero)

/-- Section 2.2, Exercise 4. Reindexing preserves a convergent product. -/
theorem product_reindex {f : ℕ → ℂ} {p : ℂ} (e : ℕ ≃ ℕ) (h : HasProd f p) :
    HasProd (fun n ↦ f (e n)) p :=
  e.hasProd_iff.mpr h

/-- The pointwise limit of powers on the interior unit disc, from Section 5,
Exercise 2. -/
theorem powers_converge_inside_unit_disc {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ ↦ z ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz

/-- Section 4. The Dirichlet series for the zeta function. -/
theorem zeta_dirichlet_series {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_add_one_cpow hs

/-- The simple pole of zeta at 1 has residue 1. -/
theorem zeta_residue :
    Tendsto (fun s ↦ (s - 1) * riemannZeta s) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
  riemannZeta_residue_one

end Ahlfors.Chapter05
