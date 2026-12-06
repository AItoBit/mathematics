module
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Blitzstein and Hwang, Introduction to Probability, Chapter 7 -/

@[expose] public section

namespace BlitzsteinHwang.Chapter07

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

section JointLaws

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

noncomputable def jointLaw (P : Measure Ω) (X : Ω → α) (Y : Ω → β) : Measure (α × β) :=
  P.map (fun ω => (X ω, Y ω))

noncomputable def jointCDF (P : Measure Ω) (X Y : Ω → ℝ) (x y : ℝ) : ℝ :=
  (jointLaw P X Y).real (Iic x ×ˢ Iic y)

theorem joint_rectangle (P : Measure Ω) {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) {A : Set α} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    jointLaw P X Y (A ×ˢ B) = P (X ⁻¹' A ∩ Y ⁻¹' B) :=
  Measure.map_apply (hX.prodMk hY) (hA.prod hB)

theorem joint_cdf_event (P : Measure Ω) {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (x y : ℝ) :
    jointCDF P X Y x y = P.real {ω | X ω ≤ x ∧ Y ω ≤ y} :=
  congrArg ENNReal.toReal (joint_rectangle P hX hY measurableSet_Iic measurableSet_Iic)

theorem first_marginal (P : Measure Ω) {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) :
    (jointLaw P X Y).map Prod.fst = P.map X :=
  Measure.map_map measurable_fst (hX.prodMk hY)

theorem second_marginal (P : Measure Ω) {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) :
    (jointLaw P X Y).map Prod.snd = P.map Y :=
  Measure.map_map measurable_snd (hX.prodMk hY)

theorem independence_iff_joint_product (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    IndepFun X Y P ↔ jointLaw P X Y = (P.map X).prod (P.map Y) :=
  indepFun_iff_map_prod_eq_prod_map_map hX hY

theorem conditional_joint_mass (P : Measure Ω) {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) {A : Set α} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (P[|Y ⁻¹' B]) (X ⁻¹' A) = jointLaw P X Y (A ×ˢ B) / P (Y ⁻¹' B) := by
  rw [cond_apply (hY hB), joint_rectangle P hX hY hA hB, Set.inter_comm,
    ENNReal.div_eq_inv_mul]

theorem joint_lotus (P : Measure Ω) {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (g : α × β → ℝ)
    (hg : AEStronglyMeasurable g (jointLaw P X Y)) :
    (∫ ω, g (X ω, Y ω) ∂P) = ∫ z, g z ∂jointLaw P X Y :=
  (integral_map (hX.prodMk hY).aemeasurable hg).symm

theorem discrete_joint_lotus [Countable α] [Countable β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : Measure Ω) {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) (g : α × β → ℝ) (hg : Integrable g (jointLaw P X Y)) :
    (∫ ω, g (X ω, Y ω) ∂P) = ∑' z, (jointLaw P X Y).real {z} * g z := by
  rw [joint_lotus P hX hY g hg.aestronglyMeasurable]
  simpa only [smul_eq_mul] using integral_countable hg

end JointLaws

section DiscreteMarginals

variable {α β : Type*}

theorem marginal_pmf_first (p : PMF (α × β)) (x : α) :
    (p.map Prod.fst) x = ∑' y, p (x, y) := by
  classical
  rw [PMF.map_apply, ENNReal.tsum_prod']
  have h (a : α) :
      (∑' b : β, if x = a then p (a, b) else 0) =
        if x = a then ∑' b : β, p (a, b) else 0 := by
    by_cases ha : x = a <;> simp [ha]
  simp_rw [h]
  simp

theorem marginal_pmf_second (p : PMF (α × β)) (y : β) :
    (p.map Prod.snd) y = ∑' x, p (x, y) := by
  classical
  rw [PMF.map_apply, ENNReal.tsum_prod']
  simp

end DiscreteMarginals

section ContinuousMarginals

theorem continuous_marginal_first (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (((volume : Measure ℝ).prod volume).withDensity f).map Prod.fst =
      (volume : Measure ℝ).withDensity (fun x => ∫⁻ y, f (x, y)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply f (measurable_fst hs),
    withDensity_apply _ hs]
  rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) by ext z; simp,
    ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hf.aemeasurable]

theorem continuous_marginal_second (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (((volume : Measure ℝ).prod volume).withDensity f).map Prod.snd =
      (volume : Measure ℝ).withDensity (fun y => ∫⁻ x, f (x, y)) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply f (measurable_snd hs),
    withDensity_apply _ hs]
  rw [show Prod.snd ⁻¹' s = (Set.univ : Set ℝ) ×ˢ s by ext z; simp,
    ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hf.aemeasurable]

theorem continuous_joint_lotus {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    (hfinite : ∀ᵐ z ∂((volume : Measure ℝ).prod volume), f z < ∞)
    (hLaw : jointLaw P X Y = ((volume : Measure ℝ).prod volume).withDensity f)
    (g : ℝ × ℝ → ℝ) (hg : AEStronglyMeasurable g (jointLaw P X Y)) :
    (∫ ω, g (X ω, Y ω) ∂P) =
      ∫ z, (f z).toReal * g z ∂((volume : Measure ℝ).prod volume) := by
  rw [joint_lotus P hX hY g hg, hLaw]
  exact integral_withDensity_eq_integral_toReal_smul hf hfinite g

/-- Normalize a joint density slice at a positive, finite marginal. -/
theorem conditional_density_normalized (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (x : ℝ)
    (h0 : (∫⁻ y, f (x, y)) ≠ 0) (hfin : (∫⁻ y, f (x, y)) ≠ ∞) :
    (∫⁻ y, f (x, y) / (∫⁻ z, f (x, z))) = 1 := by
  simp_rw [ENNReal.div_eq_inv_mul]
  have hm : Measurable (fun y : ℝ => f (x, y)) := hf.comp (by fun_prop)
  rw [lintegral_const_mul _ hm, ENNReal.inv_mul_cancel h0 hfin]

theorem continuous_bayes_cross_product (f : ℝ × ℝ → ℝ≥0∞) (x y : ℝ)
    (hx : (∫⁻ z, f (x, z)) ≠ 0) (hx' : (∫⁻ z, f (x, z)) ≠ ∞)
    (hy : (∫⁻ z, f (z, y)) ≠ 0) (hy' : (∫⁻ z, f (z, y)) ≠ ∞) :
    (f (x, y) / (∫⁻ z, f (x, z))) * (∫⁻ z, f (x, z)) =
      (f (x, y) / (∫⁻ z, f (z, y))) * (∫⁻ z, f (z, y)) := by
  simp only [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hx hx',
    ENNReal.inv_mul_cancel hy hy', mul_one]

end ContinuousMarginals

section Covariance

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

theorem covariance_product_moment [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    covariance X Y P = (∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) :=
  covariance_eq_sub hX hY

theorem covariance_symmetric (X Y : Ω → ℝ) : covariance X Y P = covariance Y X P :=
  covariance_comm X Y

theorem independent_uncorrelated {X Y : Ω → ℝ} (hi : IndepFun X Y P)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    covariance X Y P = 0 :=
  hi.covariance_eq_zero hX hY

theorem variance_of_sum [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    variance (X + Y) P = variance X P + 2 * covariance X Y P + variance Y P :=
  variance_add hX hY

theorem covariance_of_sums [IsFiniteMeasure P] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 P)
    (hY : ∀ j, MemLp (Y j) 2 P) :
    covariance (∑ i, X i) (∑ j, Y j) P = ∑ i, ∑ j, covariance (X i) (Y j) P :=
  covariance_sum_sum hX hY

theorem correlation_abs_le_one [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hVX : 0 < variance X P) (hVY : 0 < variance Y P) :
    |covariance X Y P / (Real.sqrt (variance X P) * Real.sqrt (variance Y P))| ≤ 1 := by
  let a := Real.sqrt (variance X P)
  let b := Real.sqrt (variance Y P)
  let A : Ω → ℝ := fun ω => a⁻¹ * X ω
  let B : Ω → ℝ := fun ω => b⁻¹ * Y ω
  have ha : a ≠ 0 := (Real.sqrt_pos.2 hVX).ne'
  have hb : b ≠ 0 := (Real.sqrt_pos.2 hVY).ne'
  have hA : MemLp A 2 P := hX.const_mul a⁻¹
  have hB : MemLp B 2 P := hY.const_mul b⁻¹
  have hvA : variance A P = 1 := by
    rw [show variance A P = _ from variance_const_mul a⁻¹ X P, ← show a ^ 2 = _ from Real.sq_sqrt hVX.le]
    field_simp
  have hvB : variance B P = 1 := by
    rw [show variance B P = _ from variance_const_mul b⁻¹ Y P, ← show b ^ 2 = _ from Real.sq_sqrt hVY.le]
    field_simp
  have hc : covariance A B P = covariance X Y P / (a * b) := by
    change covariance (fun ω => a⁻¹ * X ω) (fun ω => b⁻¹ * Y ω) P = _
    rw [covariance_const_mul_left, covariance_const_mul_right]
    field_simp
  have hplus := variance_nonneg (X := A + B) (μ := P)
  have hminus := variance_nonneg (X := A - B) (μ := P)
  rw [variance_add hA hB, hvA, hvB] at hplus
  rw [variance_sub hA hB, hvA, hvB] at hminus
  change |covariance X Y P / (a * b)| ≤ 1
  rw [← hc, abs_le]
  constructor <;> linarith

end Covariance

section Multinomial

variable {ι : Type*} [DecidableEq ι]

/-- Multinomial weights sum to one over count vectors of total count `n`. -/
theorem multinomial_normalization (s : Finset ι) (p : ι → ℝ) (n : ℕ)
    (hp : ∑ i ∈ s, p i = 1) :
    (∑ k ∈ Finset.piAntidiag s n, (Nat.multinomial s k : ℝ) * ∏ i ∈ s, p i ^ k i) = 1 := by
  rw [← Finset.sum_pow_eq_sum_piAntidiag, hp, one_pow]

/-- A PMF on count vectors with total count `n` and zero outside the category set. -/
noncomputable def multinomialPMF (s : Finset ι) (p : ι → ℝ≥0∞) (n : ℕ)
    (hp : ∑ i ∈ s, p i = 1) : PMF (ι → ℕ) := by
  classical
  refine PMF.ofFinset
    (fun k => if k ∈ Finset.piAntidiag s n then
      (Nat.multinomial s k : ℝ≥0∞) * ∏ i ∈ s, p i ^ k i else 0)
    (Finset.piAntidiag s n) ?_ ?_
  · rw [Finset.sum_congr rfl (fun k hk => ite_eq_left hk), ← Finset.sum_pow_eq_sum_piAntidiag, hp, one_pow]
  · intro k hk
    simp [hk]

theorem multinomial_pmf_on_support (s : Finset ι) (p : ι → ℝ≥0∞) (n : ℕ)
    (hp : ∑ i ∈ s, p i = 1) {k : ι → ℕ} (hk : k ∈ Finset.piAntidiag s n) :
    multinomialPMF s p n hp k = (Nat.multinomial s k : ℝ≥0∞) * ∏ i ∈ s, p i ^ k i := by
  classical
  change (if k ∈ Finset.piAntidiag s n then
      (Nat.multinomial s k : ℝ≥0∞) * ∏ i ∈ s, p i ^ k i else 0) = _
  exact ite_eq_left hk

end Multinomial

section Gaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem multivariate_normal_mean (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    (∫ x, x ∂multivariateGaussian m S) = m :=
  integral_id_multivariateGaussian

theorem multivariate_normal_covariance (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i j : ι) :
    covariance (fun x : EuclideanSpace ℝ ι => x i) (fun x => x j) (multivariateGaussian m S) = S i j :=
  covariance_eval_multivariateGaussian hS i j

theorem multivariate_normal_marginal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i : ι) :
    (multivariateGaussian m S).map (fun x => x i) = gaussianReal (m i) (S i i).toNNReal :=
  (measurePreserving_eval_multivariateGaussian hS).map_eq

omit [Fintype ι] in
theorem multivariate_normal_subvector {u v : Finset ι}
    {m : EuclideanSpace ℝ u} {S : Matrix u u ℝ} (hS : S.PosSemidef) (hJI : v ⊆ u) :
    MeasurePreserving (EuclideanSpace.restrict₂ hJI) (multivariateGaussian m S)
      (multivariateGaussian (m.restrict₂ hJI)
        (S.submatrix (fun i : v => ⟨i.1, hJI i.2⟩) (fun i : v => ⟨i.1, hJI i.2⟩))) :=
  measurePreserving_restrict₂_multivariateGaussian hS hJI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem jointly_normal_uncorrelated_independent {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (h : covariance X Y P = 0) :
    IndepFun X Y P :=
  hXY.indepFun_of_covariance_eq_zero h

omit [DecidableEq ι] in
theorem jointly_normal_blocks_independent {κ : Type*} [Finite κ]
    {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P)
    (h : ∀ i j, covariance (X i) (Y j) P = 0) :
    IndepFun (fun ω i => X i ω) (fun ω j => Y j ω) P :=
  hXY.indepFun_of_covariance_eval h

theorem independent_normals_jointly_normal {X Y : Ω → ℝ}
    (hi : IndepFun X Y P) (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) :
    HasGaussianLaw (fun ω => (X ω, Y ω)) P :=
  hi.hasGaussianLaw hX hY

end Gaussian
section PoissonSplitting

/-- Joint point-mass identity for Poisson splitting. -/
theorem poisson_split_mass (r : ℝ≥0) (p : I) (x y : ℕ) :
    (poissonMeasure (r * unitInterval.toNNReal p)).real {x} *
      (poissonMeasure (r * unitInterval.toNNReal (unitInterval.symm p))).real {y} =
    (poissonMeasure r).real {x + y} * (binomial (x + y) p).real {x} := by
  simp_rw [poissonMeasure_real_singleton, binomial_real_singleton]
  rw [Nat.add_sub_cancel_left]
  change Real.exp (-((r : ℝ) * (p : ℝ))) * ((r : ℝ) * (p : ℝ)) ^ x / x.factorial *
      (Real.exp (-((r : ℝ) * (1 - (p : ℝ)))) * ((r : ℝ) * (1 - (p : ℝ))) ^ y / y.factorial) =
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (x + y) / (x + y).factorial) *
        (((x+y).choose x : ℝ) * (p : ℝ) ^ x * (1 - (p : ℝ)) ^ y)
  have hc : (((x+y).choose x : ℝ) * x.factorial * y.factorial) = (x+y).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x y)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  rw [show -(r : ℝ) = -((r : ℝ) * (p : ℝ)) + -((r : ℝ) * (1 - (p : ℝ))) by ring,
      Real.exp_add, pow_add, mul_pow, mul_pow, ← hc]
  have hx : (x.factorial : ℝ) ≠ 0 := by positivity
  have hy : (y.factorial : ℝ) ≠ 0 := by positivity
  have hxy : ((x+y).choose x : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right x y)).ne'
  field_simp

theorem poisson_split_mass_ratio (r : ℝ≥0) (p : I) (x y : ℕ)
    (h : (poissonMeasure r).real {x + y} ≠ 0) :
    ((poissonMeasure (r * unitInterval.toNNReal p)).real {x} *
      (poissonMeasure (r * unitInterval.toNNReal (unitInterval.symm p))).real {y}) /
        (poissonMeasure r).real {x + y} = (binomial (x + y) p).real {x} := by
  rw [poisson_split_mass]
  field_simp

end PoissonSplitting
end BlitzsteinHwang.Chapter07
