import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.StrongLaw

/-! # Blitzstein and Hwang, Chapter 10: Inequalities and Limit Theorems -/

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace BlitzsteinHwang.Chapter10

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X Y : Ω → ℝ}

/-- Theorem 10.1.1. -/
theorem cauchySchwarz (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |∫ ω, X ω * Y ω ∂P| ≤ Real.sqrt ((∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P)) := by
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    constructor <;> norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq hconj
    (show MemLp X (ENNReal.ofReal 2) P by simpa using hX)
    (show MemLp Y (ENNReal.ofReal 2) P by simpa using hY)
  rw [Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  simp only [Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.rpow_two, sq_abs] at h ⊢
  calc
    _ ≤ ∫ ω, |X ω| * |Y ω| ∂P := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        (norm_integral_le_integral_norm (μ := P) (f := fun ω => X ω * Y ω))
    _ ≤ _ := h

/-- Theorem 10.1.5. -/
theorem jensen [IsProbabilityMeasure P] {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (hc : Continuous g)
    (hX : Integrable X P) (hgX : Integrable (g ∘ X) P) :
    g (∫ ω, X ω ∂P) ≤ ∫ ω, g (X ω) ∂P :=
  hg.map_integral_le hc.continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hX hgX

/-- Theorem 10.1.10. -/
theorem markov (hX : Integrable X P) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ |X ω|} ≤ (∫ ω, |X ω| ∂P) / a := by
  apply (le_div_iff₀ ha).2
  simpa only [mul_comm a, Real.norm_eq_abs] using
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => norm_nonneg (X ω)) hX.norm a)

/-- Theorem 10.1.11. -/
theorem chebyshev [IsFiniteMeasure P] (hX : MemLp X 2 P) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ |X ω - ∫ u, X u ∂P|} ≤ Var[X; P] / a ^ 2 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hX ha)
  simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg a))] using h

/-- Theorem 10.1.12. -/
theorem chernoff [IsFiniteMeasure P] {a t : ℝ} (ht : 0 < t)
    (hX : Integrable (fun ω => Real.exp (t * X ω)) P) :
    P.real {ω | a ≤ X ω} ≤ (∫ ω, Real.exp (t * X ω) ∂P) / Real.exp (t * a) := by
  simpa [mgf, div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm] using
    (measure_ge_le_exp_mul_mgf (μ := P) a ht.le hX)

noncomputable def sampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, X i ω) / n

/-- The expectation of the sample mean for a nonempty identically distributed sample. -/
theorem sampleMean_expectation (X : ℕ → Ω → ℝ) (hX : Integrable (X 0) P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) {n : ℕ} (hn : n ≠ 0) :
    (∫ ω, sampleMean X n ω ∂P) = ∫ ω, X 0 ω ∂P := by
  rw [show sampleMean X n = fun ω => (∑ i ∈ range n, X i ω) / n from rfl,
    integral_div, integral_finsetSum _ (fun i _ => (hid i).integrable_iff.2 hX)]
  simp only [(hid _).integral_eq, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- The variance of the sample mean for a nonempty pairwise independent sample. -/
theorem sampleMean_variance (X : ℕ → Ω → ℝ) (hX : MemLp (X 0) 2 P)
    (hind : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) {n : ℕ} (hn : n ≠ 0) :
    Var[sampleMean X n; P] = Var[X 0; P] / n := by
  have heq : sampleMean X n = (n : ℝ)⁻¹ • (∑ i ∈ range n, X i) := by
    funext ω
    simp [sampleMean, div_eq_inv_mul]
  rw [heq, variance_smul, IndepFun.variance_sum (fun i _ => (hid i).memLp_iff.2 hX)
    (fun _ _ _ _ hij => hind hij)]
  simp only [(hid _).variance_eq, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- Theorem 10.2.1, with pairwise independence. -/
theorem strongLaw (X : ℕ → Ω → ℝ) (hX : Integrable (X 0) P)
    (hind : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean X n ω) atTop (𝓝 (∫ u, X 0 u ∂P)) :=
  strong_law_ae_real X hX hind hid

/-- Theorem 10.2.2, obtained from the strong law and finite-measure convergence. -/
theorem weakLaw [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hX : Integrable (X 0) P)
    (hind : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P.real {ω | ε < |sampleMean X n ω - ∫ u, X 0 u ∂P|})
      atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (sampleMean X n) P :=
    ((Finset.aemeasurable_fun_sum _ fun i _ => (hid i).aemeasurable_fst).div_const _).aestronglyMeasurable
  have h := tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_of_tendsto_ae hmeas (strongLaw X hX hind hid)) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => by positivity) ?_
  intro n
  exact measureReal_mono fun ω hω => by simpa [Real.norm_eq_abs] using le_of_lt hω

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- Theorem 10.3.1 in centered-sum form, standardized by the population standard deviation. -/
theorem centralLimit [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) Q)
    (hX : MemLp (X 0) 2 P) (hv : Var[X 0; P] ≠ 0)
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt (n * Var[X 0; P]))⁻¹ *
        (∑ i ∈ range n, X i ω - n * (∫ u, X 0 u ∂P)))
      atTop Z (fun _ => P) Q := by
  let m := ∫ u, X 0 u ∂P
  let standardize : ℝ → ℝ := fun x => (x - m) / Real.sqrt Var[X 0; P]
  have hm : Measurable standardize := by dsimp [standardize]; fun_prop
  have hsum (n : ℕ) (ω : Ω) :
      (Real.sqrt (n * Var[X 0; P]))⁻¹ * (∑ i ∈ range n, X i ω - n * m) =
        (Real.sqrt n)⁻¹ * ∑ i ∈ range n, standardize (X i ω) := by
    simp only [standardize]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp [field]
  change TendstoInDistribution (fun (n : ℕ) ω =>
    (Real.sqrt (n * Var[X 0; P]))⁻¹ * (∑ i ∈ range n, X i ω - n * m))
    atTop Z (fun _ => P) Q
  simp_rw [hsum]
  refine tendstoInDistribution_inv_sqrt_mul_sum hZ ?_ ?_
    (hind.comp (fun _ => standardize) fun _ => hm) (fun i => (hid i).comp hm)
  · simp only [standardize]
    rw [integral_div, integral_sub (hX.integrable (by norm_num)) (integrable_const _)]
    simp [m]
  · simp only [Pi.pow_apply, standardize, div_pow]
    rw [integral_div, ← variance_eq_integral hX.aemeasurable, Real.sq_sqrt (variance_nonneg _ _),
      div_self hv]

/-- Definition 10.4.1, realized on the finite product of standard normal laws. -/
noncomputable def chiSquareLaw (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fun z => ∑ i, z i ^ 2)

/-- Definition 10.4.4, using an independent normal numerator and chi-square denominator. -/
noncomputable def studentTLaw (n : ℕ+) : Measure ℝ :=
  ((gaussianReal 0 1).prod (chiSquareLaw n)).map
    (fun zv : ℝ × ℝ => zv.1 / Real.sqrt (zv.2 / (n : ℕ)))

theorem chiSquareLaw_isProbability (n : ℕ) : IsProbabilityMeasure (chiSquareLaw n) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance

theorem studentTLaw_isProbability (n : ℕ+) : IsProbabilityMeasure (studentTLaw n) := by
  let := chiSquareLaw_isProbability (n : ℕ)
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance

/-- The symmetry assertion in Theorem 10.4.5. -/
theorem studentTLaw_symmetric (n : ℕ+) :
    (studentTLaw n).map (fun x : ℝ => -x) = studentTLaw n := by
  let := chiSquareLaw_isProbability (n : ℕ)
  let f : ℝ × ℝ → ℝ := fun zv => zv.1 / Real.sqrt (zv.2 / (n : ℕ))
  let reflect : ℝ → ℝ := fun x => -x
  let M := (gaussianReal 0 1).prod (chiSquareLaw n)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hr : Measurable reflect := by dsimp [reflect]; fun_prop
  have hM : M.map (Prod.map reflect id) = M := by
    change ((gaussianReal 0 1).prod (chiSquareLaw n)).map (Prod.map reflect id) = _
    rw [← Measure.map_prod_map _ _ hr measurable_id, Measure.map_id]
    simp [M, reflect, gaussianReal_map_neg]
  change (M.map f).map reflect = M.map f
  rw [Measure.map_map hr hf]
  have heq : reflect ∘ f = f ∘ Prod.map reflect id := by
    funext x
    simp [reflect, f, neg_div]
  rw [heq, ← Measure.map_map hf (hr.prodMap measurable_id), hM]

end BlitzsteinHwang.Chapter10
