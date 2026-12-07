import AnalyticTripleProduct
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Stein and Shakarchi, Complex Analysis, Chapter 10

The book's two-variable Θ and one-variable θ are Mathlib's `jacobiTheta₂`
and `jacobiTheta`. The nome in the theta series is exp(π i τ).
-/

open Complex Filter Function Set
open scoped Topology Real BigOperators

namespace SteinShakarchi.Chapter10

theorem theta_series (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ exp (2 * (Real.pi : ℂ) * I * n * z +
      (Real.pi : ℂ) * I * (n : ℂ) ^ 2 * τ)) (jacobiTheta₂ z τ) :=
  hasSum_jacobiTheta₂_term z hτ

theorem theta_entire_in_z {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ jacobiTheta₂ z τ) :=
  fun z ↦ differentiableAt_jacobiTheta₂_fst z hτ

theorem theta_holomorphic_in_tau (z : ℂ) :
    DifferentiableOn ℂ (jacobiTheta₂ z) {τ : ℂ | 0 < τ.im} :=
  fun _ hτ ↦ (differentiableAt_jacobiTheta₂_snd z hτ).differentiableWithinAt

theorem theta_period_one (τ : ℂ) : Periodic (fun z ↦ jacobiTheta₂ z τ) 1 :=
  fun z ↦ jacobiTheta₂_add_left z τ

theorem theta_quasiperiod (z τ : ℂ) :
    jacobiTheta₂ (z + τ) τ =
      exp (-(Real.pi : ℂ) * I * (τ + 2 * z)) * jacobiTheta₂ z τ :=
  jacobiTheta₂_add_left' z τ

theorem theta_central_zero (τ : ℂ) : jacobiTheta₂ ((1 + τ) / 2) τ = 0 := by
  let a : ℂ := (1 + τ) / 2
  have h₁ : -a + 1 + τ = a := by dsimp [a]; ring
  have h₂ : τ + 2 * (-a + 1) = 1 := by dsimp [a]; ring
  have h := theta_quasiperiod (-a + 1) τ
  rw [h₁, h₂, mul_one, jacobiTheta₂_add_left, jacobiTheta₂_neg_left, neg_mul,
    Complex.exp_neg, Complex.exp_pi_mul_I] at h
  have h' : jacobiTheta₂ a τ = -jacobiTheta₂ a τ := by simpa using h
  exact CharZero.eq_neg_self_iff.mp h'

theorem theta_zero_at_lattice_translate (τ : ℂ) (m n : ℤ) :
    jacobiTheta₂ ((1 + τ) / 2 + (m : ℂ) + (n : ℂ) * τ) τ = 0 := by
  let p : ℂ → Prop := fun z ↦ jacobiTheta₂ z τ = 0
  have h₁ : Periodic p 1 := fun z ↦ by simp [p, jacobiTheta₂_add_left]
  have hτ : Periodic p τ := by
    intro z
    change (jacobiTheta₂ (z + τ) τ = 0) = (jacobiTheta₂ z τ = 0)
    simp [theta_quasiperiod, Complex.exp_ne_zero]
  have h := ((h₁.zsmul m).add_period (hτ.zsmul n)) ((1 + τ) / 2)
  rw [show (1 + τ) / 2 + (m : ℂ) + (n : ℂ) * τ =
    (1 + τ) / 2 + (m • (1 : ℂ) + n • τ) by simp [zsmul_eq_mul, add_assoc]]
  exact h.mpr (theta_central_zero τ)

theorem theta_modular_inversion (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ z (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * exp ((Real.pi : ℂ) * I * τ * z ^ 2) *
        jacobiTheta₂ (z * τ) τ := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hn : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0))
  have h := jacobiTheta₂_functional_equation (z * τ) τ
  rw [mul_div_cancel_right₀ _ hτ0] at h
  have he : -(Real.pi : ℂ) * I * (z * τ) ^ 2 / τ = -((Real.pi : ℂ) * I * τ * z ^ 2) := by
    field_simp
  rw [he, Complex.exp_neg, one_div] at h
  rw [h]
  field_simp [hn, Complex.exp_ne_zero]

theorem theta_constant_inversion (τ : UpperHalfPlane) :
    jacobiTheta (↑(ModularGroup.S • τ) : ℂ) =
      (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta τ :=
  jacobiTheta_S_smul τ

theorem theta_constant_period_two (τ : ℂ) : jacobiTheta (τ + 2) = jacobiTheta τ := by
  rw [add_comm, jacobiTheta_two_add]

set_option maxHeartbeats 1000000 in
theorem theta_fourth_inversion (τ : UpperHalfPlane) :
    jacobiTheta (↑(ModularGroup.S • τ) : ℂ) ^ 4 =
      -(τ : ℂ) ^ 2 * jacobiTheta τ ^ 4 := by
  rw [theta_constant_inversion, mul_pow]
  have h : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -I * (τ : ℂ) := by
    simpa only [one_div, Nat.cast_ofNat] using cpow_nat_inv_pow (-I * (τ : ℂ)) (n := 2) (by decide)
  have h4 : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 4 = -(τ : ℂ) ^ 2 := by
    let x : ℂ := (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
    change x ^ 4 = -(τ : ℂ) ^ 2
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = _ := by rw [show x ^ 2 = -I * (τ : ℂ) from h, mul_pow]; simp [I_sq]
  rw [h4]

section TripleProduct

open QseriesFormalization.PartI.Ch02

theorem theta_triple_product (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ z τ =
      ∏' n : ℕ+, (1 - exp (π * I * τ) ^ (2 * (n : ℕ))) *
        (1 + exp (2 * π * I * z) * exp (π * I * τ) ^ (2 * (n : ℕ) - 1)) *
        (1 + exp (-(2 * π * I * z)) * exp (π * I * τ) ^ (2 * (n : ℕ) - 1)) := by
  have hq : ‖exp ((Real.pi : ℂ) * I * τ)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa [mul_re, mul_im, neg_mul] using (mul_pos Real.pi_pos hτ)
  have h := (jacobiTripleProduct
    (exp (π * I * τ)) (exp (2 * π * I * z)) hq (Complex.exp_ne_zero _)).symm
  rw [jacobiInfiniteSeries, jacobiInfiniteProduct] at h
  simp only [← Complex.exp_neg] at h
  rw [← h]
  unfold jacobiTheta₂
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul,
    ← Complex.exp_add]
  push_cast
  ring_nf

theorem theta_constant_product {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ =
      ∏' n : ℕ+, (1 - exp (π * I * τ) ^ (2 * (n : ℕ))) *
        (1 + exp (π * I * τ) ^ (2 * (n : ℕ) - 1)) ^ 2 := by
  rw [jacobiTheta_eq_jacobiTheta₂, theta_triple_product 0 hτ]
  simp [pow_two, mul_assoc]

theorem theta_constant_nonzero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta τ ≠ 0 := by
  let q := exp ((Real.pi : ℂ) * I * τ)
  have hq : ‖q‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa [mul_re, mul_im, neg_mul] using (mul_pos Real.pi_pos hτ)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hn (c : ℂ) (hc : ‖c‖ = 1) {d : ℕ} (hd : 0 < d) :
      (∏' n : ℕ, (1 + c * q ^ (2 * n + d))) ≠ 0 := by
    apply tprod_one_add_ne_zero_of_summable
    · intro n h
      have he : c * q ^ (2 * n + d) = -1 := eq_neg_of_add_eq_zero_right h
      have hlt : ‖c * q ^ (2 * n + d)‖ < 1 := by
        rw [norm_mul, hc, one_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      simp [he] at hlt
    · convert summable_norm_mul_geometric_complex (c * q ^ d) (q ^ 2) hq2 using 1
      ext n
      rw [pow_add, pow_mul]
      congr 1
      ring
  rw [jacobiTheta_eq_jacobiTheta₂]
  have h : jacobiTheta₂ 0 τ = jacobiInfiniteProduct q 1 := by
    simpa [q, jacobiInfiniteProduct] using theta_triple_product 0 hτ
  rw [h, jacobiInfiniteProduct_eq_tprod_components q 1 hq]
  simp only [jacobiProductEvenFactor, jacobiProductOddFactor, inv_one, one_mul]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · simpa [neg_mul, sub_eq_add_neg, Nat.mul_add] using hn (-1) (by simp) (d := 2) (by decide)
  · simpa [show ∀ n : ℕ, 2 * (n + 1) - 1 = 2 * n + 1 by omega] using
      hn 1 (by simp) (d := 1) (by decide)
  · simpa [show ∀ n : ℕ, 2 * (n + 1) - 1 = 2 * n + 1 by omega] using
      hn 1 (by simp) (d := 1) (by decide)

theorem theta_product_entire_in_z {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z ↦ jacobiInfiniteProduct
      (exp ((Real.pi : ℂ) * I * τ)) (exp (2 * (Real.pi : ℂ) * I * z))) := by
  have h : (fun z ↦ jacobiInfiniteProduct
      (exp ((Real.pi : ℂ) * I * τ)) (exp (2 * (Real.pi : ℂ) * I * z))) =
      fun z ↦ jacobiTheta₂ z τ := by
    funext z
    simpa [jacobiInfiniteProduct, ← Complex.exp_neg] using (theta_triple_product z hτ).symm
  rw [h]
  exact theta_entire_in_z hτ

end TripleProduct

section Eta

open ModularForm UpperHalfPlane
local notation "dedekindEta" => ModularForm.eta
open scoped ModularForm

theorem eta_product (τ : ℂ) :
    dedekindEta τ = Periodic.qParam 24 τ *
      ∏' n : ℕ, (1 - exp (2 * (Real.pi : ℂ) * I * τ) ^ (n + 1)) := by
  simp [ModularForm.eta, eta_q_eq_pow]

theorem eta_holomorphic {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℂ dedekindEta τ :=
  differentiableAt_eta_of_mem_upperHalfPlaneSet hτ

theorem eta_nonvanishing {τ : ℂ} (hτ : 0 < τ.im) : dedekindEta τ ≠ 0 :=
  eta_ne_zero hτ

theorem eta_modular_inversion {τ : ℂ} (hτ : 0 < τ.im) :
    dedekindEta (-1 / τ) = (Complex.sqrt I)⁻¹ * Complex.sqrt τ * dedekindEta τ := by
  simpa [Function.comp_def, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_assoc]
    using eta_comp_eq_csqrt_I_inv hτ

theorem eta_logarithmic_derivative (τ : UpperHalfPlane) :
    logDeriv dedekindEta τ = ((Real.pi : ℂ) * I / 12) * EisensteinSeries.E2 τ :=
  logDeriv_eta_eq_E2 τ

/-- The branch in the chapter is the principal square root of `-I * τ`. -/
theorem eta_modular_inversion_principal {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * ModularForm.eta τ := by
  have hs (z : ℂ) : Complex.sqrt z = z ^ (1 / 2 : ℂ) := by
    simp only [Complex.sqrt, one_div]
  have harg : (-I : ℂ).arg + τ.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_neg_I]
    exact ⟨by linarith [arg_nonneg_iff.mpr hτ.le, Real.pi_pos],
      by linarith [arg_le_pi τ, Real.pi_pos]⟩
  have hargI : (-I : ℂ).arg + I.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_neg_I, arg_I, neg_add_cancel]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hp : (-I : ℂ) ^ (1 / 2 : ℂ) * I ^ (1 / 2 : ℂ) = 1 := by
    rw [← Complex.mul_cpow hargI, neg_mul, ← pow_two, I_sq, neg_neg, one_cpow]
  have hi : (-I : ℂ) ^ (1 / 2 : ℂ) = (I ^ (1 / 2 : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_left hp
  rw [eta_modular_inversion hτ, hs I, hs τ, Complex.mul_cpow harg, hi]

end Eta

theorem euler_pentagonal {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℤ ↦ (k.negOnePow : ℂ) * q ^ pentagonal k)
      (∏' n : ℕ, (1 - q ^ (n + 1))) := by
  rw [← eulerFunction_eq_tprod hq]
  exact hasSum_eulerFunction_pentagonal hq

open scoped PowerSeries.WithPiTopology in
theorem partition_generating_product :
    HasProd (fun i : ℕ ↦ (1 : PowerSeries ℂ) +
      ∑' j : ℕ, PowerSeries.X ^ ((i + 1) * (j + 1)))
      (PowerSeries.mk fun n ↦ (Fintype.card (n.Partition) : ℂ)) := by
  convert Nat.Partition.hasProd_genFun (R := ℂ) (fun _ _ ↦ 1) using 1
  · simp
  · ext n
    simp

theorem two_squares_criterion (n : ℕ) :
    (∃ a b : ℕ, n = a ^ 2 + b ^ 2) ↔
      ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n) :=
  Nat.eq_sq_add_sq_iff

theorem four_squares_exists (n : ℕ) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n :=
  Nat.sum_four_squares n


section Representations

noncomputable def thetaNome (τ : ℂ) : ℂ := exp ((Real.pi : ℂ) * I * τ)

def squareWeight {k : ℕ} (v : Fin k → ℤ) : ℕ := ∑ i, (v i).natAbs ^ 2

/-- Signed and ordered representations, including the all-zero tuple at n = 0. -/
def SquareRepresentations (k n : ℕ) := {v : Fin k → ℤ // squareWeight v = n}

theorem square_representations_finite (k n : ℕ) : Finite (SquareRepresentations k n) := by
  classical
  let R := Set.Icc (-(n : ℤ)) (n : ℤ)
  have hR : Finite R := Set.finite_Icc _ _
  have hb (v : SquareRepresentations k n) (i : Fin k) : v.1 i ∈ R := by
    have hsq : (v.1 i).natAbs ^ 2 ≤ n := by
      have hx : (v.1 i).natAbs ^ 2 ≤ squareWeight v.1 :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((v.1 j).natAbs ^ 2)) (Finset.mem_univ i)
      exact hx.trans_eq v.2
    have hl₀ : (v.1 i).natAbs ≤ (v.1 i).natAbs ^ 2 := by
      simpa [pow_two] using Nat.le_mul_self (v.1 i).natAbs
    have hl := hl₀.trans hsq
    have hi : |v.1 i| ≤ (n : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hl
    exact abs_le.mp hi
  exact Finite.of_injective (fun v : SquareRepresentations k n ↦
    fun i : Fin k ↦ (⟨v.1 i, hb v i⟩ : R)) fun v w h ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

theorem square_weight_int {k : ℕ} (v : Fin k → ℤ) :
    (squareWeight v : ℤ) = ∑ i, v i ^ 2 := by
  simp only [squareWeight, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]

theorem theta_nome_series {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ thetaNome τ ^ (n.natAbs ^ 2)) (jacobiTheta τ) := by
  have h := hasSum_jacobiTheta₂_term 0 hτ
  rw [← jacobiTheta_eq_jacobiTheta₂] at h
  refine h.congr_fun fun n ↦ ?_
  rw [thetaNome, ← Complex.exp_natCast_mul]
  unfold jacobiTheta₂_term
  have hn : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    calc
      _ = (((n.natAbs ^ 2 : ℕ) : ℤ) : ℂ) := by norm_cast
      _ = ((n ^ 2 : ℤ) : ℂ) := congrArg (fun x : ℤ ↦ (x : ℂ)) (by
        simpa only [Nat.cast_pow] using Int.natAbs_sq n)
      _ = _ := Int.cast_pow _ _
  rw [hn]
  congr 1
  ring

set_option maxHeartbeats 1000000 in
theorem theta_power_tuple_series {τ : ℂ} (hτ : 0 < τ.im) (k : ℕ) :
    HasSum (fun v : Fin k → ℤ ↦ thetaNome τ ^ squareWeight v) (jacobiTheta τ ^ k) := by
  induction k with
  | zero =>
    have h : (fun v : Fin 0 → ℤ ↦ thetaNome τ ^ squareWeight v) = fun _ ↦ (1 : ℂ) := by
      funext v
      simp [squareWeight]
    rw [h, pow_zero]
    simp
  | succ k ih =>
    let e : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) :=
      ⟨fun v ↦ (v 0, Fin.tail v), fun p ↦ Fin.cons p.1 p.2,
        Fin.cons_self_tail, fun p ↦ by simp⟩
    have hb := theta_nome_series hτ
    have hs : Summable (fun p : ℤ × (Fin k → ℤ) ↦
        thetaNome τ ^ (p.1.natAbs ^ 2) * thetaNome τ ^ squareWeight p.2) :=
      summable_mul_of_summable_norm
        (f := fun n : ℤ ↦ thetaNome τ ^ (n.natAbs ^ 2))
        (g := fun v : Fin k → ℤ ↦ thetaNome τ ^ squareWeight v)
        hb.summable.norm ih.summable.norm
    have hp := hb.mul ih hs
    rw [pow_succ']
    apply e.symm.hasSum_iff.mp
    refine hp.congr_fun fun p ↦ ?_
    have hpw : squareWeight (e.symm p) = p.1.natAbs ^ 2 + squareWeight p.2 := by
      simp [e, squareWeight, Fin.sum_univ_succ]
    simp only [Function.comp_apply, hpw, pow_add]

theorem theta_power_generating_series {τ : ℂ} (hτ : 0 < τ.im) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (Nat.card (SquareRepresentations k n) : ℂ) * thetaNome τ ^ n)
      (jacobiTheta τ ^ k) := by
  let e := Equiv.sigmaFiberEquiv (squareWeight (k := k))
  have h := e.hasSum_iff.mpr (theta_power_tuple_series hτ k)
  refine h.sigma fun n ↦ ?_
  change HasSum (fun v : SquareRepresentations k n ↦ thetaNome τ ^ squareWeight v.1)
    ((Nat.card (SquareRepresentations k n) : ℂ) * thetaNome τ ^ n)
  have := square_representations_finite k n
  have := Fintype.ofFinite (SquareRepresentations k n)
  have hsum : HasSum (fun _ : SquareRepresentations k n ↦ thetaNome τ ^ n)
      ((Nat.card (SquareRepresentations k n) : ℂ) * thetaNome τ ^ n) := by
    simpa [Nat.card_eq_fintype_card, nsmul_eq_mul] using
      hasSum_fintype (fun _ : SquareRepresentations k n ↦ thetaNome τ ^ n)
  exact hsum.congr_fun fun v ↦ by simp [v.2]

theorem four_square_representation_count_positive (n : ℕ) :
    0 < Nat.card (SquareRepresentations 4 n) := by
  have := square_representations_finite 4 n
  obtain ⟨a, b, c, d, h⟩ := four_squares_exists n
  have : Nonempty (SquareRepresentations 4 n) :=
    ⟨⟨![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)], by
      simpa [squareWeight, Fin.sum_univ_succ, add_assoc] using (show
        a ^ 2 + (b ^ 2 + (c ^ 2 + d ^ 2)) = n by simpa [add_assoc] using h)⟩⟩
  exact Nat.card_pos

end Representations

section WeightTwo

open EisensteinSeries ModularForm UpperHalfPlane SummationFilter
open scoped MatrixGroups ModularForm

theorem weight_two_reversed_series (τ : ℍ) :
    (∑'[symmetricIco ℤ] n : ℤ, ∑' m : ℤ, 1 / ((m : ℂ) * τ + n) ^ 2) =
      ((τ : ℂ) ^ 2)⁻¹ * G2 (ModularGroup.S • τ) :=
  tsum_symmetricIco_tsum_eq_S_act τ

theorem weight_two_reversal_difference (τ : ℍ) :
    G2 τ - (∑'[symmetricIco ℤ] n : ℤ, ∑' m : ℤ, 1 / ((m : ℂ) * τ + n) ^ 2) =
      2 * (Real.pi : ℂ) * I / τ := by
  rw [weight_two_reversed_series]
  have h := G2_S_transform τ
  linear_combination h

theorem weight_two_inversion (τ : ℍ) :
    G2 (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * G2 τ - 2 * (Real.pi : ℂ) * I * τ := by
  have h := G2_S_transform τ
  have hn := τ.ne_zero
  field_simp [hn] at h
  linear_combination -h

/-- Equation (10) in the chapter, using Mathlib's ordered weight-two series. -/
noncomputable def bookEisensteinStar (τ : ℍ) : ℂ :=
  G2 ⟨(τ : ℂ) / 2, by rw [div_ofNat_im]; exact div_pos τ.im_pos two_pos⟩ -
    4 * G2 ⟨2 * (τ : ℂ), by simp [mul_im]; positivity⟩

theorem eisenstein_star_inversion (τ : ℍ) :
    bookEisensteinStar (ModularGroup.S • τ) = -(τ : ℂ) ^ 2 * bookEisensteinStar τ := by
  let a : ℍ := ⟨(τ : ℂ) / 2, by rw [div_ofNat_im]; exact div_pos τ.im_pos two_pos⟩
  let b : ℍ := ⟨2 * (τ : ℂ), by simp [mul_im]; positivity⟩
  have ha : (↑(ModularGroup.S • a) : ℂ) = 2 * (↑(ModularGroup.S • τ) : ℂ) := by
    rw [modular_S_smul, modular_S_smul]
    change (-((τ : ℂ) / 2))⁻¹ = 2 * (-(τ : ℂ))⁻¹
    field_simp [τ.ne_zero]
  have hb : (↑(ModularGroup.S • b) : ℂ) = (↑(ModularGroup.S • τ) : ℂ) / 2 := by
    rw [modular_S_smul, modular_S_smul]
    change (-(2 * (τ : ℂ)))⁻¹ = (-(τ : ℂ))⁻¹ / 2
    field_simp [τ.ne_zero]
  unfold bookEisensteinStar
  rw [show (⟨_, _⟩ : ℍ) = ModularGroup.S • b from UpperHalfPlane.ext (by exact hb.symm),
    show (⟨_, _⟩ : ℍ) = ModularGroup.S • a from UpperHalfPlane.ext (by exact ha.symm),
    weight_two_inversion, weight_two_inversion]
  change (2 * (τ : ℂ)) ^ 2 * G2 b - 2 * (Real.pi : ℂ) * I * (2 * (τ : ℂ)) -
    4 * (((τ : ℂ) / 2) ^ 2 * G2 a - 2 * (Real.pi : ℂ) * I * ((τ : ℂ) / 2)) =
    -(τ : ℂ) ^ 2 * (G2 a - 4 * G2 b)
  ring

end WeightTwo

end SteinShakarchi.Chapter10
