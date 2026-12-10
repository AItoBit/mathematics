import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Tactic.Ring

/-! Selected results from Casella and Berger, *Statistical Inference*, Chapter 5. -/

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology

namespace CasellaBerger.Chapter05

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The joint law of a finite i.i.d. sample is a product of copies of its common law. -/
theorem sample_joint_law {E : Type*} [MeasurableSpace E] {n : ℕ}
    {X : Fin n → Ω → E} {law : Measure E}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) law P) :
    P.map (fun w i ↦ X i w) = Measure.pi (fun _ : Fin n ↦ law) := by
  rw [hind.map_fun_eq_pi_map (fun i ↦ (hlaw i).aemeasurable)]
  simp_rw [fun i ↦ (hlaw i).map_eq]

/-- The sample mean for the first `n` observations, indexed starting at zero. -/
noncomputable def sampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) : ℝ :=
  (∑ i ∈ range n, X i w) / (n : ℝ)

theorem sum_squares_decomposition (x : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    let m := (∑ i ∈ range n, x i) / (n : ℝ)
    (∑ i ∈ range n, (x i - a)^2) =
      (∑ i ∈ range n, (x i - m)^2) + (n : ℝ) * (m - a)^2 := by
  dsimp
  set m : ℝ := (∑ i ∈ range n, x i) / (n : ℝ) with hm
  have hz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hs : (∑ i ∈ range n, x i) = (n : ℝ) * m := by
    rw [hm, mul_comm, div_mul_cancel₀ _ hz]
  have expand (c : ℝ) :
      (∑ i ∈ range n, (x i - c)^2) =
        (∑ i ∈ range n, (x i)^2) - 2 * c * (∑ i ∈ range n, x i) + (n : ℝ) * c^2 := by
    calc
      _ = ∑ i ∈ range n, ((x i)^2 - (2 * c) * x i + c^2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
        nsmul_eq_mul]
  rw [expand a, expand m, hs]
  ring

theorem sample_mean_minimizes_squares (x : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    let m := (∑ i ∈ range n, x i) / (n : ℝ)
    (∑ i ∈ range n, (x i - m)^2) ≤ ∑ i ∈ range n, (x i - a)^2 := by
  dsimp
  rw [sum_squares_decomposition x hn a]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem sample_mean_expectation {X : ℕ → Ω → ℝ} {n : ℕ} (hn : n ≠ 0)
    (hint : Integrable (X 0) P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    (∫ w, sampleMean X n w ∂P) = P[X 0] := by
  simp_rw [sampleMean, div_eq_mul_inv]
  rw [integral_mul_const, integral_finsetSum _ (fun i _ ↦ (hid i).integrable_iff.mpr hint)]
  simp_rw [(fun i ↦ (hid i).integral_eq), sum_const, card_range, nsmul_eq_mul]
  rw [mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

theorem sample_mean_variance {X : ℕ → Ω → ℝ} (n : ℕ)
    (hX : MemLp (X 0) 2 P) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    Var[sampleMean X n; P] = Var[X 0; P] / (n : ℝ) := by
  have hv : Var[∑ i ∈ range n, X i; P] = (n : ℝ) * Var[X 0; P] := by
    rw [IndepFun.variance_sum (fun i _ ↦ (hid i).memLp_iff.mpr hX)
      (fun _ _ _ _ hij ↦ hind.indepFun hij)]
    simp_rw [(fun i ↦ (hid i).variance_eq), sum_const, card_range, nsmul_eq_mul]
  have he : sampleMean X n = fun w ↦ (n : ℝ)⁻¹ * (∑ i ∈ range n, X i) w := by
    ext w
    simp [sampleMean, div_eq_mul_inv, mul_comm]
  rw [he, variance_const_mul, hv]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp [Nat.cast_ne_zero.mpr hn]

/-- The sample variance uses Bessel's correction. -/
noncomputable def sampleVariance (X : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) : ℝ :=
  (∑ i ∈ range n, (X i w - sampleMean X n w)^2) / ((n : ℝ) - 1)

theorem sample_variance_unbiased [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {n : ℕ} (hn : 1 < n) (hX : MemLp (X 0) 2 P)
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    (∫ w, sampleVariance X n w ∂P) = Var[X 0; P] := by
  have hn₀ : n ≠ 0 := by omega
  have hn₁ : (n : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hn))
  have hxi (i : ℕ) : MemLp (X i) 2 P := (hid i).memLp_iff.mpr hX
  have hmean : MemLp (sampleMean X n) 2 P := by
    have heq : sampleMean X n = fun w ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, X i w := by
      ext w
      exact div_eq_inv_mul _ _
    rw [heq]
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum' (range n) (fun i _ ↦ hxi i)).const_mul (n : ℝ)⁻¹
  let m := P[X 0]
  have hm : P[sampleMean X n] = m :=
    sample_mean_expectation hn₀ (hX.integrable (by norm_num)) hid
  have hsq (i : ℕ) : Integrable (fun w ↦ (X i w - m)^2) P :=
    ((hxi i).sub (memLp_const m)).integrable_sq
  have hmsq : Integrable (fun w ↦ (sampleMean X n w - m)^2) P :=
    (hmean.sub (memLp_const m)).integrable_sq
  have hxv (i : ℕ) : (∫ w, (X i w - m)^2 ∂P) = Var[X 0; P] := by
    dsimp [m]
    rw [← (hid i).integral_eq, ← variance_eq_integral (hxi i).aemeasurable,
      (hid i).variance_eq]
  have hmv : (∫ w, (sampleMean X n w - m)^2 ∂P) = Var[X 0; P] / (n : ℝ) := by
    rw [← hm, ← variance_eq_integral hmean.aemeasurable, sample_mean_variance n hX hind hid]
  have he (w : Ω) :
      (∑ i ∈ range n, (X i w - sampleMean X n w)^2) =
        (∑ i ∈ range n, (X i w - m)^2) - (n : ℝ) * (sampleMean X n w - m)^2 := by
    have h := sum_squares_decomposition (fun i ↦ X i w) hn₀ m
    dsimp at h
    unfold sampleMean
    rw [h]
    ring
  simp_rw [sampleVariance, he]
  have hsum : Integrable (fun w ↦ ∑ i ∈ range n, (X i w - m)^2) P := by
    exact integrable_finsetSum (range n) (fun i _ ↦ hsq i)
  rw [integral_div, integral_sub hsum (hmsq.const_mul _),
    integral_finsetSum _ (fun i _ ↦ hsq i), integral_const_mul, hmv]
  simp_rw [hxv, sum_const, card_range, nsmul_eq_mul]
  field_simp [hn₁, Nat.cast_ne_zero.mpr hn₀]

theorem normal_sample_mean [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {n : ℕ} (hn : n ≠ 0) {m : ℝ} {v : ℝ≥0} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal m v) P) :
    HasLaw (sampleMean X n) (gaussianReal m (v / n)) P := by
  have hid (i : ℕ) := (hX i).identDistrib (hX 0)
  have href := (hX 0).identDistrib (HasLaw.id (μ := gaussianReal m v))
  have hLp : MemLp (X 0) 2 P := href.memLp_iff.mpr (memLp_id_gaussianReal 2)
  have hg : HasGaussianLaw (sampleMean X n) P := by
    have hi : iIndepFun (fun i : Fin n ↦ X i.val) P := hind.precomp Fin.val_injective
    have hs := hi.hasGaussianLaw_fun_sum (fun i : Fin n ↦ (hX i.val).hasGaussianLaw)
    have heq : sampleMean X n = fun w ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X i.val w := by
      ext w
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ X i w)]
      exact div_eq_inv_mul _ _
    rw [heq]
    exact hs.fun_smul (n : ℝ)⁻¹
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, sample_mean_expectation hn (hLp.integrable (by norm_num)) hid,
    sample_mean_variance n hLp hind hid, href.integral_eq, href.variance_eq, variance_id_gaussianReal]
  change gaussianReal (∫ x, x ∂gaussianReal m v) ((v : ℝ) / n).toNNReal = _
  rw [integral_id_gaussianReal]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (div_nonneg v.coe_nonneg (Nat.cast_nonneg n)))

theorem sample_sum_mgf {X : ℕ → Ω → ℝ} (n : ℕ) (t : ℝ)
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (_ht : Integrable (fun w ↦ Real.exp (t * X 0 w)) P) :
    mgf (∑ i ∈ range n, X i) P t = mgf (X 0) P t ^ n := by
  rw [hind.mgf_sum₀ (fun i ↦ (hid i).aemeasurable_fst)]
  simpa only [card_range] using
    (prod_eq_pow_card (s := range n) fun i _ ↦ mgf_congr_of_identDistrib _ _ (hid i) t)

/-- Probability that all observations of a sample are at most `a`.
For a nonempty sample this is the CDF event of the sample maximum. -/
theorem sample_max_event {X : ℕ → Ω → ℝ} (n : ℕ) (a : ℝ)
    (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    P (⋂ i ∈ range n, X i ⁻¹' Iic a) = P (X 0 ⁻¹' Iic a) ^ n := by
  rw [hind.measure_inter_preimage_eq_mul (range n) (sets := fun _ ↦ Iic a)
    (fun _ _ ↦ measurableSet_Iic)]
  have he (i : ℕ) : P (X i ⁻¹' Iic a) = P (X 0 ⁻¹' Iic a) := by
    rw [← Measure.map_apply (hm i) measurableSet_Iic, (hid i).map_eq,
      Measure.map_apply (hm 0) measurableSet_Iic]
  simp_rw [he, prod_const, card_range]

/-- Probability that all observations exceed `a`, the survival event of the sample minimum. -/
theorem sample_min_event {X : ℕ → Ω → ℝ} (n : ℕ) (a : ℝ)
    (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    P (⋂ i ∈ range n, X i ⁻¹' Ioi a) = P (X 0 ⁻¹' Ioi a) ^ n := by
  rw [hind.measure_inter_preimage_eq_mul (range n) (sets := fun _ ↦ Ioi a)
    (fun _ _ ↦ measurableSet_Ioi)]
  have he (i : ℕ) : P (X i ⁻¹' Ioi a) = P (X 0 ⁻¹' Ioi a) := by
    rw [← Measure.map_apply (hm i) measurableSet_Ioi, (hid i).map_eq,
      Measure.map_apply (hm 0) measurableSet_Ioi]
  simp_rw [he, prod_const, card_range]

theorem strong_law [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hint : Integrable (X 0) P) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ w ∂P, Tendsto (fun n ↦ sampleMean X n w) atTop (𝓝 P[X 0]) :=
  strong_law_ae_real X hint (fun _ _ hij ↦ hind.indepFun hij) hid

theorem weak_law [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hint : Integrable (X 0) P) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInMeasure P (sampleMean X) atTop (fun _ ↦ P[X 0]) := by
  have hX (i : ℕ) := (hid i).aemeasurable_fst
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) (strong_law hint hind hid)
  unfold sampleMean
  fun_prop

theorem central_limit [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 Var[X 0; P].toNNReal) Q)
    (hX : MemLp (X 0) 2 P) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) w ↦ (Real.sqrt n)⁻¹ * ((∑ i ∈ range n, X i w) - n * P[X 0]))
      atTop Z (fun _ ↦ P) Q :=
  tendstoInDistribution_inv_sqrt_mul_sum_sub hZ hX hind hid

theorem probability_implies_distribution [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (h : TendstoInMeasure P X atTop Y)
    (hm : ∀ n, AEMeasurable (X n) P) :
    TendstoInDistribution X atTop Y (fun _ ↦ P) P :=
  h.tendstoInDistribution hm

theorem slutsky_add [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) Q)
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ c)) (hm : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution (fun n ↦ X n + Y n) atTop (fun w ↦ Z w + c) (fun _ ↦ P) Q :=
  hX.add_of_tendstoInMeasure_const hY hm

/-- Applying a measurable simulator to each observation preserves independence
and gives the target law when the reference law pushes forward to it. -/
theorem simulate_sample {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {U : ι → Ω → A} {reference : Measure A} {target : Measure B}
    {g : A → B} (hg : Measurable g) (hlaw : reference.map g = target)
    (hind : iIndepFun U P) (hU : ∀ i, HasLaw (U i) reference P) :
    iIndepFun (fun i ↦ g ∘ U i) P ∧ ∀ i, HasLaw (g ∘ U i) target P :=
  ⟨hind.comp (fun _ ↦ g) (fun _ ↦ hg), fun i ↦
    HasLaw.comp ⟨hg.aemeasurable, hlaw⟩ (hU i)⟩

end CasellaBerger.Chapter05
