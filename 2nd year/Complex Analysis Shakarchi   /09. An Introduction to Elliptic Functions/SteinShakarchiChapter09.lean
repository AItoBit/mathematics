import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.MDifferentiable

/-!
# Stein and Shakarchi, Complex Analysis, Chapter 9

The lattice functions use Mathlib's `PeriodPair`. The normalized pair is `(1, τ)`.
Values at poles in the Lean functions are totalized. Pole statements refer to
meromorphic germs, and the cubic identity is stated off the lattice.
-/

open Complex Filter Function Set
open scoped Topology Nat

namespace SteinShakarchi.Chapter09

noncomputable def bookPeriods (τ : UpperHalfPlane) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    rw [linearIndependent_fin2]
    refine ⟨by simpa using τ.ne_zero, ?_⟩
    intro a h
    have h' : a • (τ : ℂ) = (1 : ℂ) := by simpa using h
    have hi := congrArg Complex.im h'
    simp [Algebra.smul_def, mul_im] at hi
    rcases hi with ha | ht
    · simp [ha] at h'
    · exact τ.im_pos.ne' ht

theorem lattice_membership (L : PeriodPair) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ m n : ℤ, (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = z :=
  PeriodPair.mem_lattice

theorem fundamental_parallelogram_translate (L : PeriodPair) (z : ℂ) :
    ∃! w : L.lattice, (w : ℂ) + z ∈ ZSpan.fundamentalDomain L.basis := by
  rw [L.lattice_eq_span_range_basis]
  exact ZSpan.exist_unique_vadd_mem_fundamentalDomain L.basis z

theorem lattice_periodic_of_two_periods (L : PeriodPair) {f : ℂ → ℂ}
    (h₁ : Periodic f L.ω₁) (h₂ : Periodic f L.ω₂) (w : L.lattice) :
    Periodic f (w : ℂ) := by
  obtain ⟨m, n, hw⟩ := PeriodPair.mem_lattice.mp w.property
  rw [← hw, ← zsmul_eq_mul, ← zsmul_eq_mul]
  exact (h₁.zsmul m).add_period (h₂.zsmul n)

theorem entire_doubly_periodic_constant (L : PeriodPair) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h₁ : Periodic f L.ω₁) (h₂ : Periodic f L.ω₂) :
    ∀ z : ℂ, f z = f 0 := by
  have hc := IsZLattice.isCompact_range_of_periodic L.lattice f hf.continuous
    (fun z w hw ↦ lattice_periodic_of_two_periods L h₁ h₂ ⟨w, hw⟩ z)
  exact fun z ↦ hf.apply_eq_apply_of_bounded hc.isBounded z 0

theorem inverse_power_lattice_sum (L : PeriodPair) (x : ℂ) {k : ℕ} (hk : 2 < k) :
    HasSum (fun w : L.lattice ↦ (((w : ℂ) - x) ^ k)⁻¹) (L.sumInvPow x k) :=
  L.hasSum_sumInvPow x hk

theorem weierstrass_p_series (L : PeriodPair) (z : ℂ) :
    HasSum (fun w : L.lattice ↦ 1 / (z - (w : ℂ)) ^ 2 - 1 / (w : ℂ) ^ 2)
      (L.weierstrassP z) :=
  L.hasSum_weierstrassP z

theorem weierstrass_p_locally_uniform (L : PeriodPair) :
    HasSumLocallyUniformly
      (fun (w : L.lattice) (z : ℂ) ↦ 1 / (z - (w : ℂ)) ^ 2 - 1 / (w : ℂ) ^ 2)
      L.weierstrassP :=
  L.hasSumLocallyUniformly_weierstrassP

theorem weierstrass_p_derivative_series (L : PeriodPair) (z : ℂ) :
    HasSum (fun w : L.lattice ↦ -2 / (z - (w : ℂ)) ^ 3) (deriv L.weierstrassP z) := by
  rw [L.deriv_weierstrassP]
  exact L.hasSum_derivWeierstrassP z

theorem weierstrass_p_meromorphic (L : PeriodPair) : Meromorphic L.weierstrassP :=
  L.meromorphic_weierstrassP

theorem weierstrass_p_analytic_off_lattice (L : PeriodPair) :
    AnalyticOnNhd ℂ L.weierstrassP (L.lattice : Set ℂ)ᶜ :=
  L.analyticOnNhd_weierstrassP

theorem weierstrass_p_double_pole (L : PeriodPair) {w : ℂ} (hw : w ∈ L.lattice) :
    meromorphicOrderAt L.weierstrassP w = -2 :=
  L.order_weierstrassP w hw

theorem weierstrass_p_even (L : PeriodPair) : Function.Even L.weierstrassP :=
  L.weierstrassP_neg

theorem weierstrass_p_lattice_periodic (L : PeriodPair) (w : L.lattice) :
    Periodic L.weierstrassP (w : ℂ) :=
  L.periodic_weierstrassP w

theorem weierstrass_p_derivative_odd (L : PeriodPair) : Function.Odd (deriv L.weierstrassP) := by
  rw [L.deriv_weierstrassP]
  exact L.derivWeierstrassP_neg

theorem weierstrass_p_derivative_periodic (L : PeriodPair) (w : L.lattice) :
    Periodic (deriv L.weierstrassP) (w : ℂ) := by
  rw [L.deriv_weierstrassP]
  exact L.periodic_derivWeierstrassP w

theorem weierstrass_p_derivative_at_half_period (L : PeriodPair) (w : L.lattice) :
    deriv L.weierstrassP ((w : ℂ) / 2) = 0 := by
  have h := weierstrass_p_derivative_periodic L w (-(w : ℂ) / 2)
  rw [show -(w : ℂ) / 2 + (w : ℂ) = (w : ℂ) / 2 by ring, neg_div,
    weierstrass_p_derivative_odd L ((w : ℂ) / 2)] at h
  exact (CharZero.eq_neg_self_iff).mp h

theorem weierstrass_p_cubic (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    (deriv L.weierstrassP z) ^ 2 =
      4 * L.weierstrassP z ^ 3 - (60 * L.G 4) * L.weierstrassP z - 140 * L.G 6 := by
  rw [L.deriv_weierstrassP]
  exact L.derivWeierstrassP_sq z hz

private theorem weierstrass_regular_coeff (L : PeriodPair) (i : ℕ) :
    (L.weierstrassPExceptSeries 0 0).coeff i =
      if i = 0 then 0 else ((i : ℂ) + 1) * L.G (i + 2) := by
  simp [PeriodPair.weierstrassPExceptSeries, L.sumInvPow_zero, PeriodPair.weierstrassPExcept]

theorem weierstrass_p_laurent (L : PeriodPair) {z : ℂ}
    (hz : ∀ w : L.lattice, (w : ℂ) ≠ 0 → ‖z‖ < ‖(w : ℂ)‖) :
    L.weierstrassP z = 1 / z ^ 2 +
      ∑' i : ℕ, (if i = 0 then 0 else ((i : ℂ) + 1) * L.G (i + 2)) * z ^ i := by
  have h := L.weierstrassPExcept_eq_tsum 0 z 0 (by simpa using hz)
  have h0 : L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
    simpa [sub_eq_add_neg] using L.weierstrassPExcept_def (0 : L.lattice) z
  rw [h0] at h
  simp only [sub_zero] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, add_comm]
  congr 1
  apply tsum_congr
  intro i
  rw [weierstrass_regular_coeff]

theorem lattice_eisenstein_odd (L : PeriodPair) {k : ℕ} (hk : Odd k) : L.G k = 0 :=
  L.G_eq_zero_of_odd k hk


theorem weierstrass_p_even_laurent (L : PeriodPair) {z : ℂ}
    (hz : ∀ w : L.lattice, (w : ℂ) ≠ 0 → ‖z‖ < ‖(w : ℂ)‖) :
    L.weierstrassP z = 1 / z ^ 2 +
      ∑' k : ℕ+, (2 * (k : ℂ) + 1) * L.G (2 * (k : ℕ) + 2) * z ^ (2 * (k : ℕ)) := by
  let a (i : ℕ) : ℂ := (if i = 0 then 0 else ((i : ℂ) + 1) * L.G (i + 2)) * z ^ i
  have ha : Summable a := by
    simpa only [a, sub_zero, weierstrass_regular_coeff] using
      (L.weierstrassPExceptSeries_hasSum 0 z 0 (by simpa using hz)).summable
  have he : Summable (fun k : ℕ ↦ a (2 * k)) := ha.comp_injective (by
    intro x y h
    omega)
  have ho : Summable (fun k : ℕ ↦ a (2 * k + 1)) := ha.comp_injective (by
    intro x y h
    change 2 * x + 1 = 2 * y + 1 at h
    omega)
  have h0 (k : ℕ) : a (2 * k + 1) = 0 := by
    have hod : Odd (2 * k + 1 + 2) := ⟨k + 1, by omega⟩
    simp [a, L.G_eq_zero_of_odd _ hod]
  change L.weierstrassP z = 1 / z ^ 2 + _
  rw [weierstrass_p_laurent L hz]
  change 1 / z ^ 2 + ∑' i, a i = _
  rw [← tsum_even_add_odd he ho]
  simp_rw [h0]
  rw [tsum_zero, add_zero, ← tsum_zero_pnat_eq_tsum_nat he]
  congr 1
  simp only [show a (2 * 0) = 0 by simp [a], zero_add]
  apply tsum_congr
  intro k
  have hk : (k : ℕ) ≠ 0 := k.pos.ne'
  simp [a, hk, Nat.cast_mul]

theorem weierstrass_p_laurent_radius (L : PeriodPair) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      ∀ w : L.lattice, (w : ℂ) ≠ 0 → ‖z‖ < ‖(w : ℂ)‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  refine ⟨r, hr, fun z hz w hw ↦ hz.trans_le ?_⟩
  by_contra! h
  exact (hball (mem_ball_zero_iff.mpr h)) ⟨w.property, by simpa using hw⟩

theorem weierstrass_p_absolutely_convergent (L : PeriodPair) (z : ℂ) :
    Summable (fun w : L.lattice ↦ ‖1 / (z - (w : ℂ)) ^ 2 - 1 / (w : ℂ) ^ 2‖) :=
  (L.hasSum_weierstrassP z).summable.norm

theorem lattice_inter_bounded_finite (L : PeriodPair) {K : Set ℂ}
    (hK : Bornology.IsBounded K) : (K ∩ (L.lattice : Set ℂ)).Finite := by
  change (K ∩ L.lattice.toAddSubgroup).Finite
  have : DiscreteTopology L.lattice.toAddSubgroup := (inferInstance : DiscreteTopology L.lattice)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hK L.isClosed_lattice

theorem weierstrass_p_derivative_meromorphic (L : PeriodPair) :
    Meromorphic (deriv L.weierstrassP) := by
  rw [L.deriv_weierstrassP]
  exact L.meromorphic_derivWeierstrassP

theorem weierstrass_p_derivative_triple_pole (L : PeriodPair) {w : ℂ} (hw : w ∈ L.lattice) :
    meromorphicOrderAt (deriv L.weierstrassP) w = -3 := by
  rw [L.deriv_weierstrassP]
  change meromorphicOrderAt L.derivWeierstrassP w = ((-3 : ℤ) : WithTop ℤ)
  rw [meromorphicOrderAt_eq_int_iff (L.meromorphic_derivWeierstrassP w)]
  let H : ℂ → ℂ := fun z ↦ (z - w) ^ 3 * L.derivWeierstrassPExcept w z - 2
  have ha := L.analyticAt_derivWeierstrassPExcept w
  refine ⟨H, by unfold H; fun_prop, by simp [H], ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ w)
  have hn := pow_ne_zero 3 (sub_ne_zero.mpr hz)
  have he := L.derivWeierstrassPExcept_sub ⟨w, hw⟩ z
  change L.derivWeierstrassPExcept w z - 2 / (z - w) ^ 3 = L.derivWeierstrassP z at he
  rw [← he]
  simp only [H, smul_eq_mul, zpow_neg, zpow_ofNat]
  field_simp

theorem weierstrass_p_three_half_period_zeros (L : PeriodPair) :
    deriv L.weierstrassP (L.ω₁ / 2) = 0 ∧
      deriv L.weierstrassP (L.ω₂ / 2) = 0 ∧
      deriv L.weierstrassP ((L.ω₁ + L.ω₂) / 2) = 0 :=
  ⟨weierstrass_p_derivative_at_half_period L ⟨_, L.ω₁_mem_lattice⟩,
    weierstrass_p_derivative_at_half_period L ⟨_, L.ω₂_mem_lattice⟩,
    weierstrass_p_derivative_at_half_period L ⟨_, add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice⟩⟩

theorem weierstrass_p_half_period_cubic_root (L : PeriodPair) (w : L.lattice)
    (hw : (w : ℂ) / 2 ∉ L.lattice) :
    4 * L.weierstrassP ((w : ℂ) / 2) ^ 3 -
      (60 * L.G 4) * L.weierstrassP ((w : ℂ) / 2) - 140 * L.G 6 = 0 := by
  simpa [weierstrass_p_derivative_at_half_period L w] using (weierstrass_p_cubic L hw).symm

section Eisenstein

open EisensteinSeries UpperHalfPlane ModularForm SummationFilter
open scoped MatrixGroups ModularForm Manifold ArithmeticFunction.sigma Real

/-- The sum over all pairs, in the book's normalization. -/
noncomputable def bookEisenstein (k : ℕ) (τ : ℍ) : ℂ :=
  ∑' v : Fin 2 → ℤ, eisSummand k v τ

theorem eisenstein_lattice_eq_raw (k : ℕ) (τ : ℍ) :
    (bookPeriods τ).G k = bookEisenstein k τ := by
  let L := bookPeriods τ
  let e : (Fin 2 → ℤ) ≃ L.lattice :=
    (finTwoArrowEquiv ℤ).trans ((Equiv.prodComm ℤ ℤ).trans L.latticeEquivProd.symm.toEquiv)
  change (∑' l : L.lattice, ((l : ℂ) ^ k)⁻¹) = _
  rw [← e.tsum_eq]
  apply tsum_congr
  intro v
  have hv : (e v : ℂ) = (v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ) := by
    change (L.latticeEquivProd.symm ((v 1), (v 0)) : ℂ) = _
    rw [L.latticeEquiv_symm_apply]
    simp [L, bookPeriods, add_comm]
  rw [hv]
  simp [eisSummand, zpow_neg]

theorem eisenstein_absolutely_convergent {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    Summable (fun v : Fin 2 → ℤ ↦ ‖eisSummand k v τ‖) :=
  summable_norm_eisSummand (by exact_mod_cast hk) τ

theorem eisenstein_odd_weight {k : ℕ} (hk : Odd k) (τ : ℍ) :
    bookEisenstein k τ = 0 :=
  eisenstein_lattice_eq_raw k τ ▸ lattice_eisenstein_odd (bookPeriods τ) hk

theorem eisenstein_primitive_sum_relation {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    bookEisenstein k τ = riemannZeta k * eisensteinSeries (N := 1) 0 k τ :=
  tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ

theorem eisenstein_holomorphic {k : ℕ} (hk : 3 ≤ k) : MDiff (bookEisenstein k) := by
  have he : bookEisenstein k =
      fun τ ↦ riemannZeta k * eisensteinSeries (N := 1) 0 k τ :=
    funext (eisenstein_primitive_sum_relation hk)
  rw [he]
  exact mdifferentiable_const.mul
    (eisensteinSeriesSIF_mdifferentiable (N := 1) (k := k) (by exact_mod_cast hk) 0)

theorem eisenstein_modular_transform {k : ℕ} (hk : 3 ≤ k) (A : SL(2, ℤ)) (τ : ℍ) :
    bookEisenstein k (A • τ) = (UpperHalfPlane.denom A τ) ^ k * bookEisenstein k τ := by
  have h := congrFun
    (eisensteinSeries_slash_apply (N := 1) (a := 0) (k : ℤ) A) τ
  simp only [SL_slash_apply, Matrix.zero_vecMul, zpow_neg, zpow_natCast] at h
  have hd : UpperHalfPlane.denom A τ ^ k ≠ 0 := pow_ne_zero _ (UpperHalfPlane.denom_ne_zero A τ)
  have he := (mul_inv_eq_iff_eq_mul₀ hd).mp h
  rw [eisenstein_primitive_sum_relation hk, eisenstein_primitive_sum_relation hk, he]
  ring

theorem eisenstein_translation {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    bookEisenstein k ((1 : ℝ) +ᵥ τ) = bookEisenstein k τ := by
  have h := eisenstein_modular_transform hk ModularGroup.T τ
  rw [modular_T_smul] at h
  simpa [ModularGroup.denom_apply, ModularGroup.T] using h

theorem eisenstein_inversion {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    bookEisenstein k ⟨(- (τ : ℂ))⁻¹, τ.im_inv_neg_coe_pos⟩ =
      (τ : ℂ) ^ k * bookEisenstein k τ := by
  have h := eisenstein_modular_transform hk ModularGroup.S τ
  rw [modular_S_smul] at h
  simpa only [ModularGroup.denom_S] using h

theorem lipschitz_summation {k : ℕ} (hk : 2 ≤ k) (τ : ℍ) :
    ∑' n : ℤ, 1 / ((τ : ℂ) + n) ^ k =
      ((-2 * (Real.pi : ℂ) * I) ^ k / ((k - 1).factorial : ℂ)) *
        ∑' n : ℕ+, (n : ℂ) ^ (k - 1) * Complex.exp (2 * Real.pi * I * τ) ^ (n : ℕ) := by
  have he : k - 1 + 1 = k := by omega
  simpa only [he] using EisensteinSeries.qExpansion_identity_pnat
    (k := k - 1) (by omega) τ

theorem eisenstein_fourier_expansion {k : ℕ} (hk : 3 ≤ k) (he : Even k) (τ : ℍ) :
    bookEisenstein k τ = 2 * riemannZeta k +
      2 * ((-2 * (Real.pi : ℂ) * I) ^ k / ((k - 1).factorial : ℂ)) *
        ∑' n : ℕ+, (ArithmeticFunction.sigma (k - 1) n : ℂ) *
          Complex.exp (2 * Real.pi * I * τ) ^ (n : ℕ) :=
  tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow hk he τ

theorem weight_two_ordered_fourier_series (τ : ℍ) :
    HasSum (fun m : ℤ ↦ e2Summand m τ)
      (2 * riemannZeta 2 - 8 * (Real.pi : ℂ) ^ 2 *
        ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
          Complex.exp (2 * Real.pi * I * τ) ^ (n : ℕ)) (symmetricIcc ℤ) :=
  hasSum_e2Summand_symmetricIcc τ

theorem weight_two_inversion_defect (τ : ℍ) :
    G2 τ = ((τ : ℂ) ^ 2)⁻¹ * G2 (ModularGroup.S • τ) -
      (-2 * (Real.pi : ℂ) * I / τ) :=
  G2_S_transform τ

theorem weight_two_inner_sum_converges (m : ℤ) (τ : UpperHalfPlane) :
    Summable (fun n : ℤ ↦ (1 : ℂ) / ((m : ℂ) * (τ : ℂ) + n) ^ 2) := by
  simpa [EisensteinSeries.eisSummand, zpow_neg, one_div] using
    EisensteinSeries.e2Summand_summable m τ
theorem weight_two_reversed_order (τ : ℍ) :
    (∑'[symmetricIco ℤ] n : ℤ, ∑' m : ℤ, 1 / ((m : ℂ) * τ + n) ^ 2) =
      G2 τ - 2 * (Real.pi : ℂ) * I / τ := by
  rw [tsum_symmetricIco_tsum_eq_S_act]
  have h := weight_two_inversion_defect τ
  linear_combination -h

theorem weight_two_orders_differ (τ : ℍ) :
    (∑'[symmetricIco ℤ] n : ℤ, ∑' m : ℤ, 1 / ((m : ℂ) * τ + n) ^ 2) ≠ G2 τ := by
  rw [weight_two_reversed_order]
  have hn : 2 * (Real.pi : ℂ) * I / (τ : ℂ) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
      τ.ne_zero
  intro h
  apply hn
  linear_combination -h

end Eisenstein

end SteinShakarchi.Chapter09
