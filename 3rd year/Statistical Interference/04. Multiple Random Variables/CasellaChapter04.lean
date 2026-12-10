import Mathlib.Analysis.Convex.Integral
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Probability.CondVar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Selected results from Casella and Berger, *Statistical Inference*, Chapter 4. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace CasellaBerger.Chapter04

section JointLaw

variable {Ω A B C D : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable [MeasurableSpace A] [MeasurableSpace B]
variable {X : Ω → A} {Y : Ω → B}

/-- The two marginals of a joint law are its coordinate projections. -/
theorem marginal_laws (hX : Measurable X) (hY : Measurable Y) :
    let joint := P.map (fun w ↦ (X w, Y w))
    joint.map Prod.fst = P.map X ∧ joint.map Prod.snd = P.map Y := by
  exact ⟨Measure.map_map measurable_fst (hX.prodMk hY),
    Measure.map_map measurable_snd (hX.prodMk hY)⟩

/-- Integrating out the second coordinate gives the first marginal density. -/
theorem marginal_density_fst (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    {f : A × B → ℝ≥0∞} (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.fst =
      μ.withDensity (fun a ↦ ∫⁻ b, f (a, b) ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (univ : Set B) := by ext z; simp
  rw [hpre]
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  exact lintegral_prod f hf.aemeasurable

/-- Integrating out the first coordinate gives the second marginal density. -/
theorem marginal_density_snd (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    {f : A × B → ℝ≥0∞} (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.snd =
      ν.withDensity (fun b ↦ ∫⁻ a, f (a, b) ∂μ) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs),
    withDensity_apply _ hs]
  have hpre : Prod.snd ⁻¹' s = (univ : Set A) ×ˢ s := by ext z; simp
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ]
  exact lintegral_prod_symm f hf.aemeasurable

/-- Independence is equivalent to factorization of the joint law. -/
theorem independent_iff_joint_product [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) :
    IndepFun X Y P ↔ P.map (fun w ↦ (X w, Y w)) = (P.map X).prod (P.map Y) :=
  indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

/-- Separate measurable transformations preserve independence (Theorem 4.3.5). -/
theorem independent_transforms [MeasurableSpace C] [MeasurableSpace D]
    {g : A → C} {h : B → D} (hXY : IndepFun X Y P)
    (hg : Measurable g) (hh : Measurable h) : IndepFun (g ∘ X) (h ∘ Y) P :=
  hXY.comp hg hh

end JointLaw

section DiscreteLaws

variable {A B C : Type*}

/-- Discrete transformation by summing the mass on each fiber. -/
theorem transformed_mass (p : PMF A) (g : A → C) (z : C) [DecidableEq C] :
    p.map g z = ∑' a, if z = g a then p a else 0 := by
  rw [PMF.map_apply]
  apply tsum_congr
  intro a
  split <;> simp [*]

/-- The first marginal sums the joint mass over the second coordinate. -/
theorem marginal_mass_fst (p : PMF (A × B)) (a : A) :
    p.map Prod.fst a = ∑' b, p (a, b) := by
  classical
  rw [transformed_mass, tsum_prod']
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [Ne.symm hx]

/-- The second marginal sums the joint mass over the first coordinate. -/
theorem marginal_mass_snd (p : PMF (A × B)) (b : B) :
    p.map Prod.snd b = ∑' a, p (a, b) := by
  classical
  rw [transformed_mass, tsum_prod']
  apply tsum_congr
  intro a
  rw [tsum_eq_single b]
  · simp
  · intro y hy
    simp [Ne.symm hy]

/-- The conditional mass of the second coordinate, at a positive-mass first coordinate. -/
theorem conditional_mass_normalizes (p : PMF (A × B)) (a : A)
    (ha : p.map Prod.fst a ≠ 0) :
    (∑' b, p (a, b) / p.map Prod.fst a) = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← marginal_mass_fst, ENNReal.mul_inv_cancel ha (PMF.apply_ne_top _ _)]

end DiscreteLaws

section RealVariables

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {X Y : Ω → ℝ}

/-- Product expectation for separately transformed independent variables. -/
theorem expectation_product (hXY : IndepFun X Y P) {g h : ℝ → ℝ}
    (hg : Measurable g) (hh : Measurable h)
    (hX : Integrable (g ∘ X) P) (hY : Integrable (h ∘ Y) P) :
    (∫ w, g (X w) * h (Y w) ∂P) = (∫ w, g (X w) ∂P) * (∫ w, h (Y w) ∂P) :=
  (hXY.comp hg hh).integral_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable

theorem mgf_independent_sum (hXY : IndepFun X Y P) (t : ℝ)
    (hX : Integrable (fun w ↦ Real.exp (t * X w)) P)
    (hY : Integrable (fun w ↦ Real.exp (t * Y w)) P) :
    mgf (X + Y) P t = mgf X P t * mgf Y P t :=
  hXY.mgf_add hX.aestronglyMeasurable hY.aestronglyMeasurable

theorem independent_gaussian_sum {a b : ℝ} {v w : ℝ≥0}
    (hXY : IndepFun X Y P) (hX : HasLaw X (gaussianReal a v) P)
    (hY : HasLaw Y (gaussianReal b w) P) :
    P.map (X + Y) = gaussianReal (a + b) (v + w) :=
  gaussianReal_add_gaussianReal_of_indepFun hXY hX hY

theorem total_expectation [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (_hX : Integrable X P) :
    (∫ w, (P[X | m]) w ∂P) = ∫ w, X w ∂P :=
  integral_condExp hm

theorem total_variance [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (hX : MemLp X 2 P) :
    Var[X; P] = (∫ w, Var[X; P | m] w ∂P) + Var[P[X | m]; P] :=
  (integral_condVar_add_variance_condExp hm hX).symm

theorem independent_covariance_zero (hXY : IndepFun X Y P)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] = 0 :=
  hXY.covariance_eq_zero hX hY

theorem variance_linear_combination [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (a b : ℝ) :
    Var[(fun w ↦ a * X w) + (fun w ↦ b * Y w); P] =
      a ^ 2 * Var[X; P] + 2 * a * b * cov[X, Y; P] + b ^ 2 * Var[Y; P] := by
  rw [variance_add (hX.const_mul a) (hY.const_mul b), variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

theorem mgf_mutually_independent_sum {ι : Type*} {Z : ι → Ω → ℝ}
    (hZ : iIndepFun Z P) (hm : ∀ i, Measurable (Z i)) (s : Finset ι) (t : ℝ)
    (_ht : ∀ i ∈ s, Integrable (fun w ↦ Real.exp (t * Z i w)) P) :
    mgf (∑ i ∈ s, Z i) P t = ∏ i ∈ s, mgf (Z i) P t :=
  hZ.mgf_sum hm s

theorem holder {p q : ℝ} (hpq : p.HolderConjugate q)
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal q) P) :
    |∫ w, X w * Y w ∂P| ≤ (∫ w, |X w * Y w| ∂P) ∧
    (∫ w, |X w * Y w| ∂P) ≤
      (∫ w, |X w| ^ p ∂P) ^ (1 / p) * (∫ w, |Y w| ^ q ∂P) ^ (1 / q) := by
  constructor
  · simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := P) (fun w ↦ X w * Y w)
  · simpa only [abs_mul, Real.norm_eq_abs] using integral_mul_norm_le_Lp_mul_Lq hpq hX hY

theorem jensen [IsProbabilityMeasure P] {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) (hc : Continuous g)
    (hX : Integrable X P) (hgX : Integrable (g ∘ X) P) :
    g (∫ w, X w ∂P) ≤ ∫ w, g (X w) ∂P :=
  hg.map_integral_le hc.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hX hgX

theorem independent_poisson_sum {U V : Ω → ℕ} {a b : ℝ≥0}
    (hUV : IndepFun U V P) (hU : HasLaw U (poissonMeasure a) P)
    (hV : HasLaw V (poissonMeasure b) P) :
    HasLaw (U + V) (poissonMeasure (a + b)) P :=
  hUV.hasLaw_add_poissonMeasure hU hV

end RealVariables

/-- Change of variables for integrating a density over a transformed event. Use the
inverse transformation as `f` to obtain the density of the transformed vector. -/
theorem density_change_of_variables {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {s : Set E} (hs : MeasurableSet s)
    {f : E → E} {df : E → E →L[ℝ] E}
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (df x) s x) (hf : InjOn f s) (g : E → ℝ) :
    (∫ x in f '' s, g x ∂μ) = ∫ x in s, |(df x).det| * g (f x) ∂μ :=
  integral_image_eq_integral_abs_det_fderiv_smul μ hs hd hf g

theorem mutually_independent_transforms {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : ι → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] {X : ∀ i, Ω → A i}
    (hX : iIndepFun X P) (g : ∀ i, A i → B i) (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i ↦ g i ∘ X i) P :=
  hX.comp g hg


/-- The multinomial expansion, indexed by count vectors of total size `n`. -/
theorem multinomial_expansion {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ) (n : ℕ) :
    (∑ i ∈ s, p i) ^ n =
      ∑ k ∈ s.piAntidiag n, (Nat.multinomial s k : ℝ) * ∏ i ∈ s, p i ^ k i :=
  Finset.sum_pow_eq_sum_piAntidiag s p n

end CasellaBerger.Chapter04
