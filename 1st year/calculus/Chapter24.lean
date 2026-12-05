import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.BoxIntegral.Basic
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Spivak, Calculus, Chapter 24: Uniform Convergence and Power Series

The numbered theorems and selected exercises. Interval integrals are
Mathlib's oriented Lebesgue interval integrals unless tagged Riemann
integration is specified.
-/

section

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval

namespace Spivak.Calculus.Chapter24

/-- Uniform convergence of a series means uniform convergence of its ordered partial sums. -/
def UniformSeriesHasSumOn {X : Type*} (u : ℕ → X → ℝ) (f : X → ℝ) (s : Set X) : Prop :=
  TendstoUniformlyOn (fun n x => ∑ k ∈ Finset.range n, u k x) f atTop s

/-- The chapter's epsilon definition of uniform convergence, with the source's
strict convention for the index threshold. -/
theorem uniform_convergence_iff_epsilon {X : Type*} {u : ℕ → X → ℝ} {f : X → ℝ} {s : Set X} :
    TendstoUniformlyOn u f atTop s ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n > N, ∀ x ∈ s, |u n x - f x| < ε := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
    exact ⟨N, fun n hn x hx => by simpa [Real.dist_eq, abs_sub_comm] using hN n hn.le x hx⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact eventually_atTop.mpr ⟨N + 1, fun n hn x hx => by
      simpa [Real.dist_eq, abs_sub_comm] using hN n (Nat.lt_of_succ_le hn) x hx⟩

/-- The primitive functions converge uniformly when the integrands do. -/
theorem integral_primitives_uniform_convergence {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : ∀ n, IntervalIntegrable (u n) volume a b)
    (hf : IntervalIntegrable f volume a b) (h : TendstoUniformlyOn u f atTop (Icc a b)) :
    TendstoUniformlyOn (fun n c => ∫ x in a..c, u n x)
      (fun c => ∫ x in a..c, f x) atTop (Icc a b) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let C := ε / (b - a + 1)
  have hC : 0 < C := div_pos hε (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h C hC] with n hn c hc
  have hsub : [[a, c]] ⊆ [[a, b]] := by
    rw [uIcc_of_le hab, uIcc_of_le hc.1]
    exact Icc_subset_Icc_right hc.2
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hf.mono_set hsub) ((hu n).mono_set hsub)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := c) (f := fun x => f x - u n x) (C := C) (by
      intro x hx
      rw [← dist_eq_norm]
      apply (hn x _).le
      rw [uIoc_of_le hc.1] at hx
      exact (Icc_subset_Icc_right hc.2) (Ioc_subset_Icc_self hx))
  rw [abs_of_nonneg (sub_nonneg.mpr hc.1)] at hb
  have hle := mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2 a) hC.le
  exact hb.trans_lt (hle.trans_lt (by
    have he : C * (b - a + 1) = ε := by dsimp [C]; field_simp [show b - a + 1 ≠ 0 by linarith]
    linarith))

/-- Theorem 1: a uniform limit commutes with the interval integral when
the approximating functions and the limit are interval-integrable. -/
theorem integral_limit_of_uniform_convergence {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : ∀ n, IntervalIntegrable (u n) volume a b)
    (hf : IntervalIntegrable f volume a b) (h : TendstoUniformlyOn u f atTop (Icc a b)) :
    Tendsto (fun n => ∫ x in a..b, u n x) atTop (𝓝 (∫ x in a..b, f x)) :=
  (integral_primitives_uniform_convergence hab hu hf h).tendsto_at ⟨hab, le_rfl⟩

/-- Exercise 26, in a form allowing any sequence of upper endpoints in the interval. -/
theorem integral_limit_with_moving_endpoint {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {a b c : ℝ} {v : ℕ → ℝ} (hab : a ≤ b) (hc : c ∈ Icc a b)
    (hu : ∀ n, IntervalIntegrable (u n) volume a b) (hf : IntervalIntegrable f volume a b)
    (h : TendstoUniformlyOn u f atTop (Icc a b))
    (hv : Tendsto v atTop (𝓝 c)) (hv' : ∀ n, v n ∈ Icc a b) :
    Tendsto (fun n => ∫ x in a..v n, u n x) atTop (𝓝 (∫ x in a..c, f x)) := by
  have hp : ContinuousOn (fun y => ∫ x in a..y, f x) (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have ht := (hp c hc).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hv, Eventually.of_forall hv'⟩)
  have he : Tendsto (fun n => dist (∫ x in a..v n, f x) (∫ x in a..v n, u n x)) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun d hd => Eventually.of_forall (fun _ => hd.trans_le dist_nonneg), fun d hd => ?_⟩
    exact (Metric.tendstoUniformlyOn_iff.mp
      (integral_primitives_uniform_convergence hab hu hf h) d hd).mono
      fun n hn => hn (v n) (hv' n)
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε
  have he' := he.eventually_lt_const (half_pos hε)
  filter_upwards [ht (ε / 2) (half_pos hε), he'] with n hn hdist
  change dist (∫ x in a..v n, f x) (∫ x in a..c, f x) < ε / 2 at hn
  exact (dist_triangle _ (∫ x in a..v n, f x) _).trans_lt
    (by rw [dist_comm (∫ x in a..v n, u n x)]; linarith)

/-- Theorem 2: continuity on an interval is preserved by uniform limits. -/
theorem continuousOn_of_uniform_convergence {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ n, ContinuousOn (u n) (Icc a b))
    (h : TendstoUniformlyOn u f atTop (Icc a b)) : ContinuousOn f (Icc a b) :=
  h.continuousOn (Frequently.of_forall hu)

/-- The continuity corollary for uniformly convergent series. -/
theorem continuousOn_of_uniform_series {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ n, ContinuousOn (u n) (Icc a b)) (h : UniformSeriesHasSumOn u f (Icc a b)) :
    ContinuousOn f (Icc a b) :=
  continuousOn_of_uniform_convergence (fun _ => continuousOn_finset_sum _ fun k _ => hu k) h

/-- The integral corollary, with the resulting scalar series in its given order. -/
theorem termwise_integral_of_uniform_series {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : ∀ n, IntervalIntegrable (u n) volume a b)
    (hf : IntervalIntegrable f volume a b) (h : UniformSeriesHasSumOn u f (Icc a b)) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, ∫ x in a..b, u k x) atTop
      (𝓝 (∫ x in a..b, f x)) := by
  have hi (n : ℕ) : IntervalIntegrable (fun x => ∑ k ∈ Finset.range n, u k x) volume a b :=
    by simpa only [← Finset.sum_apply] using (IntervalIntegrable.sum (Finset.range n) fun k _ => hu k)
  apply (integral_limit_of_uniform_convergence hab hi hf h).congr
  intro n
  exact intervalIntegral.integral_finset_sum (fun k _ => hu k)

/-- Theorem 4: the Weierstrass M-test gives absolute convergence at every
point of the domain and uniform convergence to the pointwise sum. -/
theorem weierstrass_m_test {X : Type*} {u : ℕ → X → ℝ} {M : ℕ → ℝ} {s : Set X}
    (hM : Summable M) (hb : ∀ n x, x ∈ s → |u n x| ≤ M n) :
    (∀ x ∈ s, Summable (fun n => |u n x|)) ∧
      UniformSeriesHasSumOn u (fun x => ∑' n, u n x) s := by
  constructor
  · exact fun x hx => Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => hb n x hx) hM
  · exact tendstoUniformlyOn_tsum_nat hM (by simpa only [Real.norm_eq_abs] using hb)

end Spivak.Calculus.Chapter24

end

section

open Filter Set MeasureTheory BoxIntegral
open scoped Topology

namespace Spivak.Calculus.Chapter24

/-- The interval `[a,b]` as a box for tagged Riemann sums. -/
def riemannIntervalBox (a b : ℝ) (hab : a < b) : Box (Fin 1) :=
  ⟨fun _ => a, fun _ => b, fun _ => hab⟩

/-- Theorem 1 stated directly for the tagged Riemann integral. -/
theorem riemann_integral_limit_of_uniform_convergence
    {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ n, BoxIntegral.Integrable (riemannIntervalBox a b hab) IntegrationParams.Riemann
      (fun x => u n (x 0)) BoxAdditiveMap.volume)
    (hf : BoxIntegral.Integrable (riemannIntervalBox a b hab) IntegrationParams.Riemann
      (fun x => f (x 0)) BoxAdditiveMap.volume)
    (h : TendstoUniformlyOn u f atTop (Icc a b)) :
    Tendsto (fun n => BoxIntegral.integral (riemannIntervalBox a b hab) IntegrationParams.Riemann
        (fun x => u n (x 0)) BoxAdditiveMap.volume) atTop
      (𝓝 (BoxIntegral.integral (riemannIntervalBox a b hab) IntegrationParams.Riemann
        (fun x => f (x 0)) BoxAdditiveMap.volume)) := by
  let I := riemannIntervalBox a b hab
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C := ε / (b - a + 1)
  have hC : 0 < C := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h C hC)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm, dist_eq_norm, ← BoxIntegral.integral_sub hf (hu n)]
  have hdiff : ∀ x ∈ Box.Icc I, ‖f (x 0) - u n (x 0)‖ ≤ C := by
    intro x hx
    rw [← dist_eq_norm]
    exact (hN n hn (x 0) ⟨hx.1 0, hx.2 0⟩).le
  have hb := BoxIntegral.norm_integral_le_of_le_const
    (I := I) (l := IntegrationParams.Riemann)
    (f := (fun x => f (x 0)) - (fun x => u n (x 0))) hdiff (volume : Measure (Fin 1 → ℝ))
  have hvol : (volume : Measure (Fin 1 → ℝ)).real I = b - a := by
    simp [Measure.real, BoxIntegral.Box.coe_eq_pi, Real.volume_pi_Ioc, I, riemannIntervalBox,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  rw [hvol] at hb
  exact hb.trans_lt (by
    have he : C * (b - a + 1) = ε := by dsimp [C]; field_simp [show b - a + 1 ≠ 0 by linarith]
    linarith)


/-- Exercise 25(a) for the tagged Riemann integral. Uniform convergence controls
the difference between the sums for the limit and any sufficiently late approximant. -/
theorem riemann_integrable_of_uniform_limit
    {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ n, BoxIntegral.Integrable (riemannIntervalBox a b hab) IntegrationParams.Riemann
      (fun x => u n (x 0)) BoxAdditiveMap.volume)
    (h : TendstoUniformlyOn u f atTop (Icc a b)) :
    BoxIntegral.Integrable (riemannIntervalBox a b hab) IntegrationParams.Riemann
      (fun x => f (x 0)) BoxAdditiveMap.volume := by
  let I := riemannIntervalBox a b hab
  let T (g : ℝ → ℝ) (π : TaggedPrepartition I) :=
    integralSum (fun x => g (x 0)) BoxAdditiveMap.volume π
  apply integrable_iff_cauchy_basis.mpr
  intro ε hε
  let δ := ε / (4 * (b - a))
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h δ hδ).exists
  obtain ⟨r, hr, hmesh⟩ := integrable_iff_cauchy_basis.mp (hu n) (ε / 2) (half_pos hε)
  refine ⟨r, hr, fun c₁ c₂ π₁ π₂ h₁ hp₁ h₂ hp₂ => ?_⟩
  have hbound (π : TaggedPrepartition I) (hp : π.IsPartition) :
      dist (T f π) (T (u n) π) ≤ ε / 4 := by
    have hv : ∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) = b - a := by
      have he := ((volume : Measure (Fin 1 → ℝ)).toBoxAdditive).sum_partition_boxes
        (π := π.toPrepartition) le_top hp
      simpa only [BoxIntegral.Box.volume_apply, Fin.prod_univ_one, I, riemannIntervalBox] using he
    have he :
        T f π - T (u n) π = ∑ J ∈ π.boxes,
          (J.upper 0 - J.lower 0) * (f (π.tag J 0) - u n (π.tag J 0)) := by
      simp only [T, integralSum, BoxAdditiveMap.volume_apply, Fin.prod_univ_one, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib]
    rw [dist_eq_norm, he]
    refine (norm_sum_le_of_le (n := fun J : Box (Fin 1) => (J.upper 0 - J.lower 0) * δ)
      _ (fun J _ => ?_)).trans ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (J.lower_le_upper 0)),
        ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hn _ ⟨(π.tag_mem_Icc J).1 0, (π.tag_mem_Icc J).2 0⟩).le
        (sub_nonneg.mpr (J.lower_le_upper 0))
    · rw [← Finset.sum_mul, hv]
      dsimp [δ]
      field_simp [show b - a ≠ 0 by linarith]
      norm_num
  change dist (T f π₁) (T f π₂) ≤ ε
  have hh : dist (T (u n) π₁) (T (u n) π₂) ≤ ε / 2 := hmesh c₁ c₂ π₁ π₂ h₁ hp₁ h₂ hp₂
  have ht := dist_triangle (T f π₁) (T (u n) π₁) (T f π₂)
  have ht' := dist_triangle (T (u n) π₁) (T (u n) π₂) (T f π₂)
  linarith [hbound π₁ hp₁, hbound π₂ hp₂, dist_comm (T f π₂) (T (u n) π₂)]

end Spivak.Calculus.Chapter24

end

section

open Filter MeasureTheory Set intervalIntegral
open scoped BigOperators Topology

namespace Spivak.Calculus.Chapter24

private theorem integral_eq_sub_of_derivatives_on_Icc
    {F G : ℝ → ℝ} {a b y : ℝ} (hy : y ∈ Icc a b)
    (hderiv : ∀ x ∈ Icc a b, HasDerivWithinAt F (G x) (Icc a b) x)
    (hint : IntervalIntegrable G volume a b) :
    (∫ t in a..y, G t) = F y - F a := by
  have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc_right hy.2
  have hGy : IntervalIntegrable G volume a y := hint.mono_set (by
    rw [uIcc_of_le hy.1, uIcc_of_le (hy.1.trans hy.2)]
    exact hsub)
  refine integral_eq_sub_of_hasDerivAt_of_le hy.1
    (fun z hz => ((hderiv z (hsub hz)).continuousWithinAt).mono hsub) ?_ hGy
  intro z hz
  have hz' : z ∈ Ioo a b := ⟨hz.1, hz.2.trans_le hy.2⟩
  exact (hderiv z (Ioo_subset_Icc_self hz')).hasDerivAt (Icc_mem_nhds hz'.1 hz'.2)

/-- Theorem 3. A pointwise limit has derivative `g` on the interval if the
integrable derivatives converge uniformly to a continuous function `g`. -/
theorem hasDerivWithinAt_of_uniform_derivatives_Icc
    {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (F n) (G n x) (Icc a b) x)
    (hint : ∀ n, IntervalIntegrable (G n) volume a b)
    (hpoint : ∀ x ∈ Icc a b, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (huni : TendstoUniformlyOn G g atTop (Icc a b))
    (hcont : ContinuousOn g (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x := by
  intro x hx
  have hab : a ≤ b := hx.1.trans hx.2
  have hsub : uIcc a x ⊆ Icc a b := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have hg : IntervalIntegrable g volume a x := (hcont.mono hsub).intervalIntegrable
  have hrep (y : ℝ) (hy : y ∈ Icc a b) : (∫ t in a..y, g t) = f y - f a := by
    have hySub : uIcc a y ⊆ Icc a b := by
      rw [uIcc_of_le hy.1]
      exact Icc_subset_Icc_right hy.2
    have hGy (n : ℕ) : IntervalIntegrable (G n) volume a y :=
      (hint n).mono_set (by simpa only [uIcc_of_le hab] using hySub)
    have hgY : IntervalIntegrable g volume a y := (hcont.mono hySub).intervalIntegrable
    have hI := integral_limit_of_uniform_convergence hy.1 hGy hgY
      (huni.mono (Icc_subset_Icc_right hy.2))
    have hF (n : ℕ) : (∫ t in a..y, G n t) = F n y - F n a :=
      integral_eq_sub_of_derivatives_on_Icc hy (hderiv n) (hint n)
    have hlim := (hpoint y hy).sub (hpoint a ⟨le_rfl, hab⟩)
    exact tendsto_nhds_unique hI (hlim.congr fun n => (hF n).symm)
  letI : Fact (x ∈ Icc a b) := ⟨hx⟩
  have hPrimitive : HasDerivWithinAt (fun y => ∫ t in a..y, g t) (g x) (Icc a b) x :=
    integral_hasDerivWithinAt_right hg
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hcont x hx)
  exact (hPrimitive.add_const (f a)).congr_of_mem (fun y hy => by rw [hrep y hy]; ring) hx

/-- Termwise differentiation of a series, formulated using its finite partial sums. -/
theorem hasDerivWithinAt_of_uniform_derivative_series_Icc
    {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (F n) (G n x) (Icc a b) x)
    (hint : ∀ n, IntervalIntegrable (G n) volume a b)
    (hpoint : ∀ x ∈ Icc a b,
      Tendsto (fun n => ∑ k ∈ Finset.range n, F k x) atTop (𝓝 (f x)))
    (huni : TendstoUniformlyOn (fun n x => ∑ k ∈ Finset.range n, G k x) g atTop (Icc a b))
    (hcont : ContinuousOn g (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x := by
  refine hasDerivWithinAt_of_uniform_derivatives_Icc
    (F := fun n x => ∑ k ∈ Finset.range n, F k x)
    (G := fun n x => ∑ k ∈ Finset.range n, G k x) ?_ ?_ hpoint huni hcont
  · intro n x hx
    simpa only [← Finset.sum_apply] using
      (HasDerivWithinAt.sum (u := Finset.range n) (fun k _ => hderiv k x hx))
  · intro n
    simpa only [← Finset.sum_apply] using
      (IntervalIntegrable.sum (Finset.range n) (fun k _ => hint k))

end Spivak.Calculus.Chapter24

end

section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Spivak.Calculus.Chapter24.Exercises

/-- Exercise 25(a), for the interval integral: uniform limits of
interval-integrable functions are interval-integrable. -/
theorem intervalIntegrable_of_uniform_limit_Icc
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hint : ∀ n, IntervalIntegrable (F n) volume a b)
    (huni : TendstoUniformlyOn F f atTop (Icc a b)) :
    IntervalIntegrable f volume a b := by
  simp_rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint ⊢
  have hmem : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hint n).aestronglyMeasurable)
    (hmem.mono fun x hx => huni.tendsto_at (Ioc_subset_Icc_self hx))
  obtain ⟨N, hN⟩ := ((Metric.tendstoUniformlyOn_iff.mp huni) 1 zero_lt_one).exists
  have hdom : IntegrableOn (fun x => ‖F N x‖ + 1) (Ioc a b) volume :=
    (hint N).norm.add (integrableOn_const (by simp))
  refine hdom.mono' hmeas (hmem.mono fun x hx => ?_)
  have hclose := hN x (Ioc_subset_Icc_self hx)
  rw [dist_eq_norm] at hclose
  calc
    ‖f x‖ = ‖(f x - F N x) + F N x‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - F N x‖ + ‖F N x‖ := norm_add_le _ _
    _ ≤ ‖F N x‖ + 1 := by linarith

/-- Exercise 25(c). Convergence at one point, together with the derivative
hypotheses of Theorem 3, suffices for uniform convergence on the interval. -/
theorem uniform_limit_from_derivatives_and_one_point
    {F G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b x₀ L : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hderiv : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (F n) (G n x) (Icc a b) x)
    (hint : ∀ n, IntervalIntegrable (G n) volume a b)
    (hpoint : Tendsto (fun n => F n x₀) atTop (𝓝 L))
    (huni : TendstoUniformlyOn G g atTop (Icc a b))
    (hcont : ContinuousOn g (Icc a b)) :
    ∃ f : ℝ → ℝ, TendstoUniformlyOn F f atTop (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x := by
  let P (n : ℕ) (x : ℝ) := ∫ t in a..x, G n t
  let p (x : ℝ) := ∫ t in a..x, g t
  let f (x : ℝ) := (L - p x₀) + p x
  have hP : TendstoUniformlyOn P p atTop (Icc a b) :=
    integral_primitives_uniform_convergence (hx₀.1.trans hx₀.2) hint
      (hcont.intervalIntegrable_of_Icc (hx₀.1.trans hx₀.2)) huni
  have hC := hpoint.sub (hP.tendsto_at hx₀)
  have hF : TendstoUniformlyOn F f atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hC (ε / 2) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp hP (ε / 2) (by positivity)] with n hn hp x hx
    have hrep := integral_eq_sub_of_derivatives_on_Icc hx (hderiv n) (hint n)
    have hrep₀ := integral_eq_sub_of_derivatives_on_Icc hx₀ (hderiv n) (hint n)
    have heq : f x - F n x =
        ((L - p x₀) - (F n x₀ - P n x₀)) + (p x - P n x) := by
      change P n x = F n x - F n a at hrep
      change P n x₀ = F n x₀ - F n a at hrep₀
      dsimp only [f]
      rw [hrep, hrep₀]
      ring
    have hn' : ‖(L - p x₀) - (F n x₀ - P n x₀)‖ < ε / 2 := by
      simpa only [dist_comm, dist_eq_norm] using hn
    have hp' := hp x hx
    rw [dist_eq_norm] at hp'
    rw [dist_eq_norm, heq]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨f, hF, hasDerivWithinAt_of_uniform_derivatives_Icc hderiv hint
    (fun _ hx => hF.tendsto_at hx) huni hcont⟩

/-- Exercise 25(b). The pointwise limit in Theorem 3 is in fact a uniform limit. -/
theorem pointwise_limit_of_uniform_derivatives_is_uniform
    {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (F n) (G n x) (Icc a b) x)
    (hint : ∀ n, IntervalIntegrable (G n) volume a b)
    (hpoint : ∀ x ∈ Icc a b, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (huni : TendstoUniformlyOn G g atTop (Icc a b))
    (hcont : ContinuousOn g (Icc a b)) :
    TendstoUniformlyOn F f atTop (Icc a b) := by
  obtain ⟨f', hF, _⟩ := uniform_limit_from_derivatives_and_one_point
    ⟨le_rfl, hab⟩ hderiv hint (hpoint a ⟨le_rfl, hab⟩) huni hcont
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  filter_upwards [hF ε hε] with n hn x hx
  rw [tendsto_nhds_unique (hpoint x hx) (by
    apply (Metric.tendstoUniformlyOn_iff.mpr hF).tendsto_at
    exact hx)]
  exact hn x hx

end Spivak.Calculus.Chapter24.Exercises

end

section

open Filter Set
open scoped BigOperators Topology

namespace Spivak.Calculus.Chapter24.Exercises

private theorem alternating_abs_tail_le {q : ℕ → ℝ} (hq : Antitone q)
    {L : ℝ}
    (hL : Tendsto (fun n => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * q k) atTop (𝓝 L))
    (n : ℕ) : |L - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * q k| ≤ q n := by
  have hleft := fun k => hq.alternating_series_le_tendsto hL k
  have hright := fun k => hq.tendsto_le_alternating_series hL k
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hn
    have hu := hright k
    rw [Finset.sum_range_succ, Even.neg_pow (even_two.mul_right k), one_pow, one_mul] at hu
    exact abs_le.mpr ⟨by linarith [hleft k], by linarith⟩
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp hn
    have hl := hleft (k + 1)
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
      Odd.neg_pow (odd_iff_exists_bit1.mpr ⟨k, rfl⟩), one_pow, neg_one_mul] at hl
    exact abs_le.mpr ⟨by linarith, by linarith [hright k]⟩

/-- Exercise 25(d). The alternating reciprocal translates converge uniformly
on the entire positive half-line, including the endpoint zero. The finite sum
starts at the book's index 1, written as `k+1` with zero-based Lean indices. -/
theorem alternating_reciprocal_translates_uniform :
    ∃ f : ℝ → ℝ, TendstoUniformlyOn
      (fun n x => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) / (x + (k : ℝ) + 1))
      f atTop (Ici 0) := by
  let q (x : ℝ) (n : ℕ) : ℝ := (x + (n : ℝ) + 1)⁻¹
  have hpos (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 < x + (n : ℝ) + 1 := by positivity
  have hanti (x : ℝ) (hx : 0 ≤ x) : Antitone (q x) := by
    intro m n hmn
    exact inv_anti₀ (hpos x hx m) (by linarith [show (m : ℝ) ≤ n from by exact_mod_cast hmn])
  have hzero (x : ℝ) : Tendsto (q x) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    simpa only [q, add_comm x, add_assoc] using
      (tendsto_atTop_add_const_right _ (x + 1) tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ) + (x + 1)) atTop atTop)
  have hex (x : Ici (0 : ℝ)) := (hanti x x.2).tendsto_alternating_series_of_tendsto_zero (hzero x)
  choose L hL using hex
  let f (x : ℝ) : ℝ := if hx : x ∈ Ici (0 : ℝ) then -L ⟨x, hx⟩ else 0
  refine ⟨f, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have htop : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually (gt_mem_nhds hε)] with n hnear x hx
  have hbound := alternating_abs_tail_le (hanti x hx) (hL ⟨x, hx⟩) n
  have hsum : (∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) / (x + (k : ℝ) + 1)) =
      -(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * q x k) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [q, div_eq_mul_inv, pow_succ]
  rw [Real.dist_eq, hsum, show f x = -L ⟨x, hx⟩ by exact dif_pos hx]
  have habs : |-L ⟨x, hx⟩ - -(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * q x k)| =
      |L ⟨x, hx⟩ - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * q x k| := by
    rw [neg_sub_neg, abs_sub_comm]
  rw [habs]
  exact hbound.trans_lt ((inv_anti₀ (by positivity)
    (show (n : ℝ) + 1 ≤ x + (n : ℝ) + 1 from by linarith [show 0 ≤ x from hx])).trans_lt hnear)

end Spivak.Calculus.Chapter24.Exercises

end

section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace Spivak.Calculus.Chapter24

/-- The introductory tent of height `n+1` and width `1/(n+1)`. -/
def triangularSpike (n : ℕ) (x : ℝ) : ℝ :=
  let N : ℝ := n + 1
  max 0 (min (2 * N ^ 2 * x) (2 * N - 2 * N ^ 2 * x))

/-- Each of the spikes is continuous on the real line. -/
theorem continuous_triangularSpike (n : ℕ) : Continuous (triangularSpike n) := by
  unfold triangularSpike
  fun_prop

/-- The tents converge pointwise to zero, including at the fixed endpoint. -/
theorem triangularSpike_pointwise (x : ℝ) : Tendsto (fun n => triangularSpike n x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : x ≤ 0
  · exact Eventually.of_forall fun n => by
      symm
      apply max_eq_left
      exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx)
  · have hp : 0 < x := lt_of_not_ge hx
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (x⁻¹))] with n hn
    have hh : 1 ≤ ((n : ℝ) + 1) * x := (div_le_iff₀ hp).mp (by simpa [one_div] using hn)
    have hN : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    symm
    apply max_eq_left
    refine (min_le_right _ _).trans ?_
    nlinarith [mul_nonneg hN (sub_nonneg.mpr hh)]

/-- The area under each tent on the unit interval is one half. -/
theorem integral_triangularSpike (n : ℕ) : (∫ x in (0 : ℝ)..1, triangularSpike n x) = 1 / 2 := by
  let N : ℝ := n + 1
  let m := 1 / (2 * N)
  let r := 1 / N
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hNp : 0 < N := by linarith
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hmr : m ≤ r := by
    dsimp [m, r]
    apply one_div_le_one_div_of_le hNp
    linarith
  have hr : r ≤ 1 := (div_le_one hNp).mpr hN
  have h₁ : (∫ x in (0 : ℝ)..m, triangularSpike n x) = ∫ x in (0 : ℝ)..m, 2 * N ^ 2 * x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hm] at hx
    change max 0 (min (2 * N ^ 2 * x) (2 * N - 2 * N ^ 2 * x)) = _
    have hxm : x * (2 * N) ≤ 1 := (le_div_iff₀ (by positivity)).mp hx.2
    rw [min_eq_left (by nlinarith [mul_le_mul_of_nonneg_right hxm hNp.le]),
      max_eq_right (by positivity [hx.1])]
  have h₂ : (∫ x in m..r, triangularSpike n x) = ∫ x in m..r, 2 * N - 2 * N ^ 2 * x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hmr] at hx
    change max 0 (min (2 * N ^ 2 * x) (2 * N - 2 * N ^ 2 * x)) = _
    have hx₁ : 1 ≤ x * (2 * N) := (div_le_iff₀ (by positivity)).mp hx.1
    have hx₂ : x * N ≤ 1 := (le_div_iff₀ hNp).mp hx.2
    rw [min_eq_right (by nlinarith [mul_le_mul_of_nonneg_right hx₁ hNp.le]),
      max_eq_right (by nlinarith [mul_le_mul_of_nonneg_right hx₂ hNp.le])]
  have h₃ : (∫ x in r..(1 : ℝ), triangularSpike n x) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr] at hx
    change max 0 (min (2 * N ^ 2 * x) (2 * N - 2 * N ^ 2 * x)) = 0
    have hx₁ : 1 ≤ x * N := (div_le_iff₀ hNp).mp hx.1
    exact max_eq_left ((min_le_right _ _).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hx₁ hNp.le]))
  have hc (l r : ℝ) : IntervalIntegrable (triangularSpike n) volume l r :=
    (continuous_triangularSpike n).intervalIntegrable l r
  have hlin : IntervalIntegrable (fun x : ℝ => 2 * N ^ 2 * x) volume m r :=
    (show Continuous (fun x : ℝ => 2 * N ^ 2 * x) by fun_prop).intervalIntegrable m r
  have hconst : IntervalIntegrable (fun _ : ℝ => 2 * N) volume m r :=
    continuous_const.intervalIntegrable m r
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 r) (hc r 1), h₃, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hc 0 m) (hc m r), h₁, h₂,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_sub hconst hlin,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  dsimp [m, r]
  field_simp [hNp.ne']
  ring


/-- The introductory tents cannot converge uniformly on the unit interval. -/
theorem triangularSpike_not_uniform :
    ¬ TendstoUniformlyOn triangularSpike (fun _ => 0) atTop (Icc 0 1) := by
  intro h
  have ht := integral_limit_of_uniform_convergence zero_le_one
    (fun n => (continuous_triangularSpike n).intervalIntegrable 0 1)
    (intervalIntegrable_const (c := (0 : ℝ))) h
  simp only [integral_triangularSpike, intervalIntegral.integral_zero] at ht
  have he : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at he

/-- Exercise 26: the moving-endpoint statement fails under pointwise convergence.
For large indices the moving upper endpoint still contains the entire spike. -/
theorem triangularSpike_moving_endpoint_limit :
    Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(1 - 1 / ((n : ℝ) + 1)), triangularSpike n x)
      atTop (𝓝 (1 / 2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let N : ℝ := n + 1
  let c : ℝ := 1 - 1 / N
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNp : 0 < N := by dsimp [N]; positivity
  have hc : c ≤ 1 := sub_le_self _ (by positivity)
  have hr : 1 / N ≤ c := by
    dsimp [c]
    have hh : 2 / N ≤ 1 := (div_le_one hNp).mpr (by dsimp [N]; linarith)
    linarith [show (2 : ℝ) / N = 2 * (1 / N) by ring]
  have hz : (∫ x in c..(1 : ℝ), triangularSpike n x) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hc] at hx
    have hprod := (div_le_iff₀ hNp).mp (hr.trans hx.1)
    change max 0 (min (2 * N ^ 2 * x) (2 * N - 2 * N ^ 2 * x)) = 0
    exact max_eq_left ((min_le_right _ _).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hprod hNp.le]))
  have h₁ : IntervalIntegrable (triangularSpike n) volume 0 c :=
    (continuous_triangularSpike n).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (triangularSpike n) volume c 1 :=
    (continuous_triangularSpike n).intervalIntegrable _ _
  have hsum := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [hz, add_zero, integral_triangularSpike] at hsum
  exact hsum.symm

end Spivak.Calculus.Chapter24

end

section

open Set Filter
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter24

/-- The sum of a real power series centered at zero. -/
noncomputable def powerSeries (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, c n * x ^ n

/-- Derivative terms, starting with the derivative of the degree-one term. -/
def powerDerivativeTerm (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  c (n + 1) * (n + 1 : ℕ) * x ^ n

private theorem powerTerms_tendsto_zero {c : ℕ → ℝ} {x₀ L : ℝ}
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L)) :
    Tendsto (fun n => c n * x₀ ^ n) atTop (𝓝 0) := by
  have h' := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa [Function.comp_def, Finset.sum_range_succ] using h'

private theorem power_bounds {c : ℕ → ℝ} {x₀ a L : ℝ}
    (ha₀ : 0 ≤ a) (ha : a < |x₀|)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L)) :
    ∃ u v : ℕ → ℝ, Summable u ∧ Summable v ∧
      (∀ n x, |x| ≤ a → ‖c n * x ^ n‖ ≤ u n) ∧
      (∀ n x, |x| ≤ a → ‖powerDerivativeTerm c n x‖ ≤ v n) := by
  have hx₀ : 0 < |x₀| := ha₀.trans_lt ha
  obtain ⟨M, hM⟩ := (powerTerms_tendsto_zero h).norm.bddAbove_range
  have hM' (n : ℕ) : |c n| * |x₀| ^ n ≤ M := by
    simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hM (mem_range_self n)
  let r := a / |x₀|
  have hprod : |x₀| * r = a := by
    dsimp [r]
    field_simp [hx₀.ne']
  have hprod_pow (n : ℕ) : |x₀| ^ n * r ^ n = a ^ n := by
    rw [← mul_pow, hprod]
  have hr₀ : 0 ≤ r := div_nonneg ha₀ hx₀.le
  have hr : r < 1 := (div_lt_one hx₀).mpr ha
  have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr₀ hr
  have hgn : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hr₀] using hr)
  have hgs : Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
    simpa only [add_mul, one_mul] using hgn.add hg
  refine ⟨fun n => M * r ^ n, fun n => (M / |x₀|) * (((n : ℝ) + 1) * r ^ n),
    hg.mul_left _, hgs.mul_left _, ?_, ?_⟩
  · intro n x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |c n| * |x| ^ n ≤ |c n| * a ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (abs_nonneg _)
      _ = (|c n| * |x₀| ^ n) * r ^ n := by
        rw [mul_assoc, hprod_pow]
      _ ≤ M * r ^ n := mul_le_mul_of_nonneg_right (hM' n) (pow_nonneg hr₀ n)
  · intro n x hx
    rw [powerDerivativeTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ))]
    calc
      |c (n + 1)| * ((n + 1 : ℕ) : ℝ) * |x| ^ n ≤
          |c (n + 1)| * ((n + 1 : ℕ) : ℝ) * a ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (by positivity)
      _ = (|c (n + 1)| * |x₀| ^ (n + 1)) / |x₀| * (((n : ℝ) + 1) * r ^ n) := by
        rw [← hprod_pow n, pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp [hx₀.ne']
      _ ≤ (M / |x₀|) * (((n : ℝ) + 1) * r ^ n) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM' (n + 1)) hx₀.le) (by positivity)

/-- Theorem 6: both the power series and the derivative series converge uniformly on every
closed interval centered at zero strictly inside a point of convergence. -/
theorem powerSeries_uniformly {c : ℕ → ℝ} {x₀ a L : ℝ} (ha₀ : 0 ≤ a) (ha : a < |x₀|)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L)) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, c n * x ^ n)
      (powerSeries c) atTop (Icc (-a) a) ∧
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, powerDerivativeTerm c n x)
      (fun x => ∑' n, powerDerivativeTerm c n x) atTop (Icc (-a) a) := by
  obtain ⟨u, v, hu, hv, hb, hd⟩ := power_bounds ha₀ ha h
  exact ⟨tendstoUniformlyOn_tsum_nat hu (fun n x hx => hb n x (abs_le.mpr hx)),
    tendstoUniformlyOn_tsum_nat hv (fun n x hx => hd n x (abs_le.mpr hx))⟩

/-- Absolute convergence of the power and derivative series in the open interval. -/
theorem powerSeries_abs_summable {c : ℕ → ℝ} {x₀ x L : ℝ} (hx : |x| < |x₀|)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L)) :
    Summable (fun n => |c n * x ^ n|) ∧ Summable (fun n => |powerDerivativeTerm c n x|) := by
  obtain ⟨u, v, hu, hv, hb, hd⟩ := power_bounds (abs_nonneg x) hx h
  exact ⟨hu.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => by
      simpa [Real.norm_eq_abs] using hb n x le_rfl),
    hv.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => by
      simpa [Real.norm_eq_abs] using hd n x le_rfl)⟩

/-- Theorem 6: derivative of a power series, obtained by termwise differentiation. -/
theorem powerSeries_hasDerivAt {c : ℕ → ℝ} {x₀ x L : ℝ} (hx : |x| < |x₀|)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L)) :
    HasDerivAt (powerSeries c) (∑' n, powerDerivativeTerm c n x) x := by
  obtain ⟨a, hxa, ha⟩ := exists_between hx
  have ha₀ : 0 ≤ a := (abs_nonneg x).trans hxa.le
  obtain ⟨_, v, _, hv, _, hd⟩ := power_bounds ha₀ ha h
  have hsum : HasDerivAt (fun y => ∑' n : ℕ, c (n + 1) * y ^ (n + 1))
      (∑' n, powerDerivativeTerm c n x) x := by
    apply hasDerivAt_tsum_of_isPreconnected hv isOpen_Ioo (convex_Ioo (-a) a).isPreconnected
      (y₀ := 0)
    · intro n y _
      simpa [powerDerivativeTerm, mul_assoc] using (((hasDerivAt_id y).pow (n + 1)).const_mul (c (n + 1)))
    · exact fun n y hy => hd n y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
    · have : 0 < a := (abs_nonneg x).trans_lt hxa
      exact ⟨neg_lt_zero.mpr this, this⟩
    · simp
    · exact abs_lt.mp hxa
  have hadd := hsum.const_add (c 0)
  apply hadd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hxa).1 (abs_lt.mp hxa).2] with y hy
  have ha' : |y| < |x₀| := (abs_lt.mpr hy).trans ha
  have hsy : Summable (fun n => c n * y ^ n) := Summable.of_norm (by
    simpa [Real.norm_eq_abs] using (powerSeries_abs_summable ha' h).1)
  simpa [powerSeries, add_comm] using (hsy.sum_add_tsum_nat_add 1).symm

end Spivak.Calculus.Chapter24

end

section

open Set Filter
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter24

/-- A real power series represents its sum analytically near zero whenever it converges
at a nonzero real point. -/
theorem powerSeries_hasFPowerSeriesAt {c : ℕ → ℝ} {x₀ L : ℝ} (hx₀ : x₀ ≠ 0)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L)) :
    HasFPowerSeriesAt (powerSeries c) (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hx : 0 < |x₀| := abs_pos.mpr hx₀
  let r : NNReal := ⟨|x₀| / 2, (half_pos hx).le⟩
  have hr : (r : ℝ) < |x₀| := half_lt_self hx
  have hrad : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    simpa [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg r.property] using
      (powerSeries_abs_summable (x := (r : ℝ))
        (by simpa [abs_of_nonneg r.property] using hr) h).1
  have hr₀ : (0 : ENNReal) < r := by
    exact_mod_cast (show (0 : ℝ) < r from half_pos hx)
  have hsum : p.sum = powerSeries c := by
    funext x
    simpa [p, FormalMultilinearSeries.ofScalarsSum, powerSeries, smul_eq_mul] using
      (FormalMultilinearSeries.ofScalars_sum_eq c x)
  rw [← hsum]
  exact (p.hasFPowerSeriesOnBall (hr₀.trans_le hrad)).hasFPowerSeriesAt

/-- The coefficient of a convergent power series is the corresponding normalized
derivative of its sum at the center. -/
theorem powerSeries_coefficient {c : ℕ → ℝ} {x₀ L : ℝ} (hx₀ : x₀ ≠ 0)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L)) (n : ℕ) :
    c n = iteratedDeriv n (powerSeries c) 0 / n.factorial := by
  have hp := powerSeries_hasFPowerSeriesAt hx₀ h
  have hq := hp.analyticAt.hasFPowerSeriesAt
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ)
    (hp.eq_formalMultilinearSeries hq)) n

private theorem powerSeries_of_neg_hasFPowerSeriesAt {c : ℕ → ℝ} {x₀ L : ℝ} (hx₀ : x₀ ≠ 0)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L)) :
    HasFPowerSeriesAt (fun x => powerSeries c (-x))
      (FormalMultilinearSeries.ofScalars ℝ (fun n => (-1 : ℝ) ^ n * c n)) 0 := by
  let u : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  have h₀ : u 0 = 0 := map_zero u
  have hp := powerSeries_hasFPowerSeriesAt hx₀ h
  have h' := (h₀.symm ▸ hp).compContinuousLinearMap (u := u)
  simpa [u, FormalMultilinearSeries.ofScalars_comp_neg_id, Function.comp_def] using h'

/-- Problem 13: local evenness forces the odd coefficients to vanish. -/
theorem powerSeries_odd_coefficient_eq_zero {c : ℕ → ℝ} {x₀ L : ℝ} (hx₀ : x₀ ≠ 0)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L))
    (he : ∀ᶠ x in 𝓝 0, powerSeries c (-x) = powerSeries c x) {n : ℕ} (hn : Odd n) :
    c n = 0 := by
  have heq := (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ)
    ((powerSeries_of_neg_hasFPowerSeriesAt hx₀ h).eq_formalMultilinearSeries_of_eventually
      (powerSeries_hasFPowerSeriesAt hx₀ h) he)
  have hn' := congrFun heq n
  simp only [hn.neg_one_pow, neg_one_mul] at hn'
  linarith

/-- Problem 13: local oddness forces the even coefficients to vanish. -/
theorem powerSeries_even_coefficient_eq_zero {c : ℕ → ℝ} {x₀ L : ℝ} (hx₀ : x₀ ≠ 0)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L))
    (ho : ∀ᶠ x in 𝓝 0, powerSeries c (-x) = -(powerSeries c x)) {n : ℕ} (hn : Even n) :
    c n = 0 := by
  have hq : HasFPowerSeriesAt (fun x => -(powerSeries c x))
      (FormalMultilinearSeries.ofScalars ℝ (fun i => -c i)) 0 := by
    have hh := (powerSeries_hasFPowerSeriesAt hx₀ h).neg
    have hneg : FormalMultilinearSeries.ofScalars ℝ (fun i => -c i) =
        -(FormalMultilinearSeries.ofScalars ℝ c) := by
      calc
        _ = FormalMultilinearSeries.ofScalars ℝ ((-1 : ℝ) • c) := by
          congr 1
          ext i
          simp
        _ = _ := by rw [FormalMultilinearSeries.ofScalars_smul, neg_one_smul]
    rw [hneg]
    exact hh
  have heq := (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ)
    ((powerSeries_of_neg_hasFPowerSeriesAt hx₀ h).eq_formalMultilinearSeries_of_eventually hq ho)
  have hn' := congrFun heq n
  simp only [hn.neg_one_pow, one_mul] at hn'
  linarith

end Spivak.Calculus.Chapter24

end

section

open Set Filter
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter24

/-- Problem 17: the reciprocal of the sum of a power series with nonzero constant term
is again represented by a convergent real power series on a neighborhood of the center. -/
theorem reciprocal_powerSeries_representation {c : ℕ → ℝ} {x₀ L : ℝ} (hx₀ : x₀ ≠ 0)
    (hc : c 0 ≠ 0)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L)) :
    ∃ d : ℕ → ℝ, ∃ ε > 0, ∀ x : ℝ, |x| < ε →
      HasSum (fun n => d n * x ^ n) (powerSeries c x)⁻¹ := by
  have hc₀ : powerSeries c 0 = c 0 := by
    rw [powerSeries, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  have hi := (powerSeries_hasFPowerSeriesAt hx₀ h).analyticAt.inv (hc₀.symm ▸ hc)
  let d := fun n => iteratedDeriv n (fun x => (powerSeries c x)⁻¹) 0 / n.factorial
  have hs : HasFPowerSeriesAt (fun x => (powerSeries c x)⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ d) 0 := hi.hasFPowerSeriesAt
  obtain ⟨r, hr⟩ := hs
  have hmem : Metric.eball (0 : ℝ) r ∈ 𝓝 (0 : ℝ) :=
    Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr.r_pos)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨d, ε, hε, fun x hx => ?_⟩
  have hx' : x ∈ Metric.eball (0 : ℝ) r := hsub (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hr.hasSum hx'

/-- The power series product is represented by the Cauchy convolution of its coefficients
at every point where both series converge absolutely. -/
theorem powerSeries_hasSum_cauchyProduct {c d : ℕ → ℝ} {x : ℝ}
    (hc : Summable (fun n => |c n * x ^ n|))
    (hd : Summable (fun n => |d n * x ^ n|)) :
    HasSum (fun n => (∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * x ^ n)
      (powerSeries c x * powerSeries d x) := by
  have hc' : Summable (fun n => ‖c n * x ^ n‖) := by simpa only [Real.norm_eq_abs] using hc
  have hd' : Summable (fun n => ‖d n * x ^ n‖) := by simpa only [Real.norm_eq_abs] using hd
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm hc' hd').of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hc' hd'] at h
  apply h.congr_fun
  intro n
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [← hp', pow_add]
  ring

end Spivak.Calculus.Chapter24

end

section

open Filter Set
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter24

/-- The distance from a real number to the nearest integer. -/
noncomputable def nearestIntegerWave (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

private theorem wave_period (x : ℝ) (z : ℤ) :
    nearestIntegerWave ((z : ℝ) + x) = nearestIntegerWave x := by
  simp [nearestIntegerWave, Int.fract_intCast_add]

private theorem wave_int (z : ℤ) : nearestIntegerWave (z : ℝ) = 0 := by
  simp [nearestIntegerWave]

private theorem wave_unit {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    nearestIntegerWave x = min x (1 - x) := by
  rcases h₁.lt_or_eq with h | rfl
  · rw [nearestIntegerWave, Int.fract_eq_self.mpr ⟨h₀, h⟩]
  · norm_num [nearestIntegerWave]

private theorem wave_left {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1 / 2) :
    nearestIntegerWave x = x := by
  rw [wave_unit h₀ (by linarith), min_eq_left (by linarith)]

private theorem wave_right {x : ℝ} (h₀ : 1 / 2 ≤ x) (h₁ : x ≤ 1) :
    nearestIntegerWave x = 1 - x := by
  rw [wave_unit (by linarith) h₁, min_eq_right (by linarith)]

/-- The nearest-integer wave is continuous, including at integers. -/
theorem continuous_nearestIntegerWave : Continuous nearestIntegerWave := by
  exact ((continuous_id.min (continuous_const.sub continuous_id)).continuousOn :
    ContinuousOn (fun x : ℝ => min x (1 - x)) (Icc 0 1)).comp_fract'' (by norm_num)

private theorem wave_bound (x : ℝ) : ‖nearestIntegerWave x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact (min_le_left _ _).trans (Int.fract_lt_one x).le
  · exact le_min (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)

/-- A term of the decimal triangular-wave series, indexed from the first
positive power of ten. -/
noncomputable def decimalWaveTerm (n : ℕ) (x : ℝ) : ℝ :=
  nearestIntegerWave ((10 : ℝ) ^ (n + 1) * x) / (10 : ℝ) ^ (n + 1)

/-- Spivak's continuous nowhere-differentiable example. -/
noncomputable def decimalWaveSeries (x : ℝ) : ℝ := ∑' n, decimalWaveTerm n x

private theorem term_bound (n : ℕ) (x : ℝ) :
    ‖decimalWaveTerm n x‖ ≤ (1 / 10 : ℝ) ^ (n + 1) := by
  rw [decimalWaveTerm, norm_div, div_pow, one_pow, Real.norm_eq_abs (10 ^ (n + 1)),
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 10) _)]
  exact div_le_div_of_nonneg_right (wave_bound _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) _)

private theorem bound_summable : Summable (fun n : ℕ => (1 / 10 : ℝ) ^ (n + 1)) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one (by norm_num))

private theorem terms_summable (x : ℝ) : Summable (fun n => decimalWaveTerm n x) :=
  bound_summable.of_norm_bounded (fun n => term_bound n x)

/-- Uniform convergence of the triangular-wave series on the whole real line. -/
theorem decimalWaveSeries_uniform :
    TendstoUniformly (fun n x => ∑ i ∈ Finset.range n, decimalWaveTerm i x)
      decimalWaveSeries atTop :=
  tendstoUniformly_tsum_nat bound_summable term_bound

/-- The continuity assertion in Theorem 5. -/
theorem decimalWaveSeries_continuous : Continuous decimalWaveSeries :=
  continuous_tsum (fun _ => (continuous_nearestIntegerWave.comp
    (continuous_const.mul continuous_id)).div_const _) bound_summable term_bound

private theorem grid_wave_midpoint (j q : ℤ) (hq : 0 < q) (he : Even q) :
    nearestIntegerWave ((j : ℝ) / q) +
      nearestIntegerWave (((j : ℝ) + 1) / q) =
    2 * nearestIntegerWave (((j : ℝ) + 1 / 2) / q) := by
  let r := j % q
  let k := j / q
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr₀ : (0 : ℝ) ≤ r := by exact_mod_cast Int.emod_nonneg j hq.ne'
  have hr₁ : (r : ℝ) < q := by exact_mod_cast Int.emod_lt_of_pos j hq
  have hj : (j : ℝ) = (k : ℝ) * q + r := by
    exact_mod_cast (show j = k * q + r by
      rw [mul_comm]; exact (Int.mul_ediv_add_emod j q).symm)
  have hs (t : ℝ) : ((j : ℝ) + t) / q = (k : ℝ) + ((r : ℝ) + t) / q := by
    rw [hj]; field_simp; ring
  rw [show (j : ℝ) / q = ((j : ℝ) + 0) / q by ring, hs 0, hs 1, hs (1 / 2)]
  simp only [wave_period, add_zero]
  obtain ⟨d, hd⟩ := he
  by_cases hr : r < d
  · have ht : (r : ℝ) + 1 ≤ (q : ℝ) / 2 := by
      have hi : r + 1 ≤ d := by omega
      have hdi : (q : ℝ) = (d : ℝ) + (d : ℝ) := by exact_mod_cast hd
      have hi' : (r : ℝ) + 1 ≤ d := by exact_mod_cast hi
      linarith
    have hb (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
        nearestIntegerWave (((r : ℝ) + t) / q) = ((r : ℝ) + t) / q :=
      wave_left (div_nonneg (by linarith) hq'.le) ((div_le_iff₀ hq').mpr (by linarith))
    rw [show (r : ℝ) / q = ((r : ℝ) + 0) / q by ring,
      hb 0 (by norm_num) (by norm_num), hb 1 (by norm_num) (by norm_num),
      hb (1 / 2) (by norm_num) (by norm_num)]
    ring
  · have ht : (q : ℝ) / 2 ≤ (r : ℝ) := by
      have hi : d ≤ r := le_of_not_gt hr
      have hdi : (q : ℝ) = (d : ℝ) + (d : ℝ) := by exact_mod_cast hd
      have hi' : (d : ℝ) ≤ r := by exact_mod_cast hi
      linarith
    have hr' : (r : ℝ) + 1 ≤ q := by exact_mod_cast (show r + 1 ≤ q by
      have := Int.emod_lt_of_pos j hq
      dsimp [r]; omega)
    have hb (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
        nearestIntegerWave (((r : ℝ) + t) / q) = 1 - ((r : ℝ) + t) / q :=
      wave_right ((le_div_iff₀ hq').mpr (by linarith)) ((div_le_iff₀ hq').mpr (by linarith))
    rw [show (r : ℝ) / q = ((r : ℝ) + 0) / q by ring,
      hb 0 (by norm_num) (by norm_num), hb 1 (by norm_num) (by norm_num),
      hb (1 / 2) (by norm_num) (by norm_num)]
    ring


private noncomputable def gridPoint (m : ℕ) (t : ℝ) : ℝ := t / (10 : ℝ) ^ (m + 1)

private theorem grid_term_difference (m n : ℕ) (j : ℤ) :
    decimalWaveTerm n (gridPoint m j) + decimalWaveTerm n (gridPoint m ((j : ℝ) + 1)) -
      2 * decimalWaveTerm n (gridPoint m ((j : ℝ) + 1 / 2)) =
    if n = m then -(1 / (10 : ℝ) ^ (m + 1)) else 0 := by
  have hne (i : ℕ) : (10 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  rcases lt_trichotomy n m with h | rfl | h
  · rw [if_neg h.ne]
    let q : ℤ := (10 : ℤ) ^ (m - n)
    have hq : 0 < q := by dsimp [q]; positivity
    have hqe : Even q :=
      (by decide : Even (10 : ℤ)).pow_of_ne_zero (by omega)
    have hs (t : ℝ) : (10 : ℝ) ^ (n + 1) * gridPoint m t = t / (q : ℝ) := by
      rw [gridPoint, show m + 1 = (n + 1) + (m - n) by omega, pow_add]
      simp only [q, Int.cast_pow, Int.cast_ofNat]
      field_simp [hne]; ring
    simp only [decimalWaveTerm, hs]
    rw [← add_div, grid_wave_midpoint j q hq hqe]
    ring
  · rw [if_pos rfl]
    have hs (t : ℝ) : (10 : ℝ) ^ (n + 1) * gridPoint n t = t := by
      rw [gridPoint]; field_simp [hne]
    simp only [decimalWaveTerm, hs, wave_int, wave_period, zero_div, zero_add]
    rw [show nearestIntegerWave 1 = 0 by simpa only [Int.cast_one] using wave_int 1,
      wave_left (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl]
    ring
  · rw [if_neg h.ne']
    let q : ℤ := (10 : ℤ) ^ (n - m)
    have hqe : Even q :=
      (by decide : Even (10 : ℤ)).pow_of_ne_zero (by omega)
    have hs (t : ℝ) : (10 : ℝ) ^ (n + 1) * gridPoint m t = (q : ℝ) * t := by
      rw [gridPoint, show n + 1 = (m + 1) + (n - m) by omega, pow_add]
      simp only [q, Int.cast_pow, Int.cast_ofNat]
      field_simp [hne]
    obtain ⟨v, hv⟩ := hqe
    have hv' : (q : ℝ) = (v : ℝ) + v := by exact_mod_cast hv
    have hz₁ : (q : ℝ) * (j : ℝ) = ((q * j : ℤ) : ℝ) := by push_cast; rfl
    have hz₂ : (q : ℝ) * ((j : ℝ) + 1) = ((q * (j + 1) : ℤ) : ℝ) := by push_cast; rfl
    have hz₃ : (q : ℝ) * ((j : ℝ) + 1 / 2) = ((q * j + v : ℤ) : ℝ) := by
      push_cast; rw [hv']; ring
    simp only [decimalWaveTerm, hs, hz₁, hz₂, hz₃, wave_int, zero_div, zero_add, mul_zero, sub_zero]

private theorem grid_series_difference (m : ℕ) (j : ℤ) :
    decimalWaveSeries (gridPoint m j) + decimalWaveSeries (gridPoint m ((j : ℝ) + 1)) -
      2 * decimalWaveSeries (gridPoint m ((j : ℝ) + 1 / 2)) = -(1 / (10 : ℝ) ^ (m + 1)) := by
  let l := gridPoint m j
  let r := gridPoint m ((j : ℝ) + 1)
  let c := gridPoint m ((j : ℝ) + 1 / 2)
  have h₁ := terms_summable l
  have h₂ := terms_summable r
  have h₃ := (terms_summable c).mul_left 2
  change (∑' n, decimalWaveTerm n l) + (∑' n, decimalWaveTerm n r) -
    2 * (∑' n, decimalWaveTerm n c) = _
  rw [← h₁.tsum_add h₂, ← tsum_mul_left, ← (h₁.add h₂).tsum_sub h₃]
  change (∑' n, (decimalWaveTerm n (gridPoint m j) +
    decimalWaveTerm n (gridPoint m ((j : ℝ) + 1)) -
    2 * decimalWaveTerm n (gridPoint m ((j : ℝ) + 1 / 2)))) = _
  simp_rw [grid_term_difference]
  simp


/-- The differentiability assertion of Theorem 5. Each decimal grid interval
has a midpoint second difference of magnitude equal to its length. A
differentiable function has a second difference of smaller order on any such
interval containing the point of differentiation. -/
theorem decimalWaveSeries_nowhere_differentiable (x : ℝ) :
    ¬ DifferentiableAt ℝ decimalWaveSeries x := by
  intro hx
  let d := deriv decimalWaveSeries x
  let E (y : ℝ) := decimalWaveSeries y - decimalWaveSeries x - (y - x) * d
  have hsmall := (hasDerivAt_iff_isLittleO.mp hx.hasDerivAt).bound
    (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 10 : ℝ) < 1)
  let P : ℝ := 10 ^ (m + 1)
  let Δ : ℝ := 1 / P
  have hP : 0 < P := by dsimp [P]; positivity
  have hΔ : 0 < Δ := one_div_pos.mpr hP
  have hδ' : Δ < δ := by
    calc
      Δ = (1 / 10 : ℝ) ^ (m + 1) := by simp [Δ, P]
      _ ≤ (1 / 10 : ℝ) ^ m := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) m]
      _ < δ := hm
  let j : ℤ := ⌊P * x⌋
  let l := gridPoint m j
  let r := gridPoint m ((j : ℝ) + 1)
  let c := gridPoint m ((j : ℝ) + 1 / 2)
  have hlx : l ≤ x := by
    change (j : ℝ) / P ≤ x
    exact (div_le_iff₀ hP).mpr (by simpa [j, mul_comm] using Int.floor_le (P * x))
  have hxr : x ≤ r := by
    change x ≤ ((j : ℝ) + 1) / P
    exact (le_div_iff₀ hP).mpr (by simpa [j, mul_comm] using (Int.lt_floor_add_one (P * x)).le)
  have hwidth : r - l = Δ := by
    change ((j : ℝ) + 1) / P - (j : ℝ) / P = 1 / P
    ring
  have hcenter : l + r = 2 * c := by
    change (j : ℝ) / P + ((j : ℝ) + 1) / P = 2 * (((j : ℝ) + 1 / 2) / P)
    ring
  have herror (y : ℝ) (hyl : l ≤ y) (hyr : y ≤ r) : |E y| ≤ (1 / 8) * Δ := by
    have hy : |y - x| ≤ Δ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hyb : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hy.trans_lt hδ'
    have h := hbound y hyb
    have he : |E y| ≤ (1 / 8) * |y - x| := by
      simpa only [E, d, Real.norm_eq_abs, smul_eq_mul] using h
    exact he.trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  have hl' := (abs_le.mp (herror l le_rfl (by linarith))).1
  have hr' := (abs_le.mp (herror r (by linarith) le_rfl)).1
  have hc' := (abs_le.mp (herror c (by linarith) (by linarith))).2
  have heq : E l + E r - 2 * E c = -Δ := by
    have hgrid : decimalWaveSeries l + decimalWaveSeries r - 2 * decimalWaveSeries c = -Δ :=
      grid_series_difference m j
    dsimp [E]
    rw [← hgrid]
    linear_combination -d * hcenter
  linarith

end Spivak.Calculus.Chapter24

end

section

open Filter Set
open scoped Topology

namespace Spivak.Calculus.Chapter24.Exercises

/-- Exercise 1(i): the pointwise limit of the positive-index root functions. -/
theorem roots_pointwise {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => x ^ (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (if x = 0 then 0 else 1)) := by
  by_cases h : x = 0
  · subst x
    have he (n : ℕ) : (0 : ℝ) ^ (1 / ((n : ℝ) + 1)) = 0 :=
      Real.zero_rpow (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0)
    simpa only [he, if_pos rfl] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · simpa [h, Function.comp_def] using
      (Real.continuousAt_const_rpow (b := 0) h).tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat

/-- Exercise 1(i): convergence of the root functions is nonuniform on the unit interval. -/
theorem roots_not_uniform_on_unit :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ (1 / ((n : ℝ) + 1)))
      (fun x : ℝ => if x = 0 then 0 else 1) atTop (Icc 0 1) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp h) (1 / 2) (by norm_num))
  let x : ℝ := (1 / 2) ^ (N + 1)
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [x]; positivity, by
    exact pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hx₀ : x ≠ 0 := by dsimp [x]; positivity
  have he : x ^ (1 / ((N : ℝ) + 1)) = 1 / 2 := by
    have hd : ((N : ℝ) + 1) ≠ 0 := by positivity
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_add, Nat.cast_one,
      mul_one_div_cancel hd, Real.rpow_one]
  have hc := hN N le_rfl x hx
  rw [if_neg hx₀, he, Real.dist_eq] at hc
  norm_num at hc

/-- Exercise 1(ii): the shifting ramp vanishes uniformly on every fixed closed interval. -/
theorem ramp_uniform_on_closed_interval (a b : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => max 0 (x - n)) (fun _ => 0)
      atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hb : ∀ᶠ n : ℕ in atTop, b ≤ (n : ℝ) :=
    tendsto_atTop.mp tendsto_natCast_atTop_atTop b
  filter_upwards [hb] with n hn x hx
  simpa [max_eq_left (sub_nonpos.mpr (hx.2.trans hn))] using hε

/-- Exercise 1(ii): the ramp tends pointwise to zero on the real line. -/
theorem ramp_pointwise (x : ℝ) :
    Tendsto (fun n : ℕ => max 0 (x - n)) atTop (𝓝 0) :=
  (ramp_uniform_on_closed_interval x x).tendsto_at ⟨le_rfl, le_rfl⟩

/-- Exercise 1(ii): the ramp does not converge uniformly on the real line. -/
theorem ramp_not_uniform :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => max 0 (x - n)) (fun _ => 0)
      atTop (univ : Set ℝ) := by
  intro h
  have hb := (Metric.tendstoUniformlyOn_iff.mp h) 1 (by norm_num)
  obtain ⟨n, hn⟩ := hb.exists
  have hc := hn ((n : ℝ) + 1) (mem_univ _)
  norm_num [Real.dist_eq] at hc

/-- Exercise 1(iii): on `(1,∞)` the exponential divided by the increasing
powers converges pointwise to zero. -/
theorem exp_div_pow_pointwise {x : ℝ} (hx : 1 < x) :
    Tendsto (fun n : ℕ => Real.exp x / x ^ n) atTop (𝓝 0) := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hinv : |x⁻¹| < 1 := by rw [abs_of_pos (inv_pos.mpr hx₀)]; exact inv_lt_one_of_one_lt₀ hx
  have hh := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hinv).const_mul (Real.exp x)
  simpa only [inv_pow, ← div_eq_mul_inv, mul_zero] using hh

/-- Exercise 1(iii): the functions are unbounded on the common domain at each index. -/
theorem exp_div_pow_not_uniform :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => Real.exp x / x ^ n)
      (fun _ => 0) atTop (Ioi 1) := by
  intro h
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp h) 1 (by norm_num)).exists
  have hb := tendsto_atTop.mp (Real.tendsto_exp_div_pow_atTop n) 1
  obtain ⟨x, hx, hx'⟩ := (hb.and (eventually_gt_atTop (1 : ℝ))).exists
  have hc := hn x hx'
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (div_pos (Real.exp_pos _) (pow_pos (zero_lt_one.trans hx') _))] at hc
  exact (not_lt_of_ge hx) hc

/-- Exercise 1(iv): narrowing Gaussian functions converge pointwise to the
function that is one at zero and zero elsewhere. -/
theorem narrowing_gaussian_pointwise (x : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * x ^ 2)) atTop
      (𝓝 (if x = 0 then 1 else 0)) := by
  by_cases h : x = 0
  · simp [h]
  · have hn : -(x ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero h)
    have hh : Tendsto (fun n : ℕ => (n : ℝ) * (-(x ^ 2))) atTop atBot :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg hn
    simpa [h, Function.comp_def, neg_mul, mul_neg] using Real.tendsto_exp_atBot.comp hh

/-- Exercise 1(iv): the Gaussian limit is nonuniform even on the unit interval about zero. -/
theorem narrowing_gaussian_not_uniform :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => Real.exp (-(n : ℝ) * x ^ 2))
      (fun x : ℝ => if x = 0 then 1 else 0) atTop (Icc (-1) 1) := by
  intro h
  have he : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp h) _ he).exists
  let x : ℝ := 1 / ((n : ℝ) + 1)
  have hx₀ : 0 < x := by dsimp [x]; positivity
  have hx₁ : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
  have hx : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hx₁⟩
  have hxN : (n : ℝ) * x ≤ 1 := by
    dsimp [x]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hbound : (n : ℝ) * x ^ 2 ≤ 1 := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hxN hx₀.le).trans (by simpa using hx₁)
  have hc := hn x hx
  rw [if_neg hx₀.ne', Real.dist_eq, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)] at hc
  rw [Real.exp_lt_exp] at hc
  linarith

/-- Exercise 1(v): widening Gaussian functions converge pointwise to one. -/
theorem widening_gaussian_pointwise (x : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-(x ^ 2) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-(x ^ 2))
  have h' : Tendsto (fun n : ℕ => -(x ^ 2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using h
  simpa only [Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h'

/-- Exercise 1(v): widening Gaussian functions do not converge uniformly on the real line. -/
theorem widening_gaussian_not_uniform :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => Real.exp (-(x ^ 2) / ((n : ℝ) + 1)))
      (fun _ => 1) atTop (univ : Set ℝ) := by
  intro h
  have he : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp h) (1 - Real.exp (-1))
    (sub_pos.mpr he)).exists
  let x : ℝ := (n : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hval : -(x ^ 2) / ((n : ℝ) + 1) = -x := by
    change -(x ^ 2) / x = -x
    field_simp
  have hle : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hc := hn x (mem_univ _)
  rw [Real.dist_eq, hval, abs_of_nonneg (sub_nonneg.mpr (hle.trans he.le))] at hc
  linarith

/-- Exercise 4(ii): sum of the alternating powers at exponents divisible by three. -/
theorem alternating_cubes_geometric_sum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (3 * n)) (1 + x ^ 3)⁻¹ := by
  have hnorm : ‖-(x ^ 3)‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hx (by decide)
  have he (n : ℕ) : (-(x ^ 3)) ^ n = (-1 : ℝ) ^ n * x ^ (3 * n) := by
    rw [neg_pow (x ^ 3) n, pow_mul]
  simpa only [sub_neg_eq_add, he] using hasSum_geometric_of_norm_lt_one hnorm


/-- Exercise 2(i): the difference of powers tends pointwise to zero. -/
theorem difference_of_powers_pointwise {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => x ^ n - x ^ (2 * n)) atTop (𝓝 0) := by
  rcases hx.2.lt_or_eq with hx₁ | rfl
  · have h : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hx.1])
    have hd : Tendsto (fun n : ℕ => x ^ n * x ^ n) atTop (𝓝 0) := by simpa using h.mul h
    simpa only [show ∀ n : ℕ, x ^ (2 * n) = x ^ n * x ^ n by
      intro n
      rw [two_mul, pow_add], sub_zero] using h.sub hd
  · simp

/-- Exercise 2(i): every positive index admits a point attaining the error `1/4`. -/
theorem difference_of_powers_not_uniform :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n - x ^ (2 * n)) (fun _ => 0)
      atTop (Icc 0 1) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp h) (1 / 4 : ℝ) (by norm_num))
  let n := N + 1
  let x : ℝ := (1 / 2) ^ (1 / (n : ℝ))
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  have hx : x ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [x]; positivity, Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)⟩
  have he : x ^ n = (1 / 2 : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hn.ne', Real.rpow_one]
  have hc := hN n (Nat.le_succ N) x hx
  rw [Real.dist_eq, show x ^ (2 * n) = x ^ n * x ^ n by rw [two_mul, pow_add], he] at hc
  norm_num at hc

/-- Exercise 2(ii): the rational functions converge pointwise to the identity on the half-line. -/
theorem rational_approximants_pointwise {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (n : ℝ) * x / (1 + n + x)) atTop (𝓝 x) := by
  have hden : Tendsto (fun n : ℕ => (1 : ℝ) + n + x) atTop atTop :=
    by simpa only [add_comm (1 : ℝ), add_assoc] using
      (tendsto_atTop_add_const_right atTop (1 + x) tendsto_natCast_atTop_atTop)
  have hi := (tendsto_inv_atTop_zero.comp hden).const_mul (x * (1 + x))
  have hh := hi.const_sub x
  rw [mul_zero, sub_zero] at hh
  apply hh.congr
  intro n
  change x - x * (1 + x) * (1 + n + x)⁻¹ = (n : ℝ) * x / (1 + n + x)
  have hne : (1 + (n : ℝ) + x) ≠ 0 := by positivity
  field_simp
  ring

/-- Exercise 2(ii): the identity is not approached uniformly on the half-line. -/
theorem rational_approximants_not_uniform :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => (n : ℝ) * x / (1 + n + x)) id
      atTop (Ici 0) := by
  intro h
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp h) (1 / 2 : ℝ) (by norm_num)).exists
  let x : ℝ := (n : ℝ) + 1
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hd : 0 < (1 : ℝ) + n + x := by positivity
  have hc := hn x hx
  change |x - (n : ℝ) * x / (1 + n + x)| < 1 / 2 at hc
  have hl := (abs_lt.mp hc).2
  have he : x - (n : ℝ) * x / (1 + n + x) = ((n : ℝ) + 2) / 2 := by
    dsimp [x]
    field_simp [show (1 + (n : ℝ) + ((n : ℝ) + 1)) ≠ 0 by positivity]
    ring
  rw [he] at hl
  linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

/-- Exercise 4(i): the alternating exponential series evaluates to `exp (-x)`. -/
theorem alternating_exponential_sum (x : ℝ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ n / (n.factorial : ℝ)) (Real.exp (-x)) := by
  rw [Real.exp_eq_exp_ℝ]
  have he (n : ℕ) : (-x) ^ n = (-1 : ℝ) ^ n * x ^ n := neg_pow x n
  simpa only [he] using NormedSpace.expSeries_div_hasSum_exp (-x)

/-- Exercise 5(i): the cosine series at one full revolution. -/
theorem cosine_series_full_turn :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * 2 ^ (2 * n) * Real.pi ^ (2 * n) /
      ((2 * n).factorial : ℝ)) 1 := by
  simpa only [mul_pow, ← mul_assoc, Real.cos_two_pi] using Real.hasSum_cos (2 * Real.pi)

/-- Exercise 5(ii): the sum of reciprocal even factorials is `cosh 1`. -/
theorem reciprocal_even_factorials_sum :
    HasSum (fun n : ℕ => 1 / ((2 * n).factorial : ℝ)) (Real.cosh 1) := by
  simpa only [one_pow] using Real.hasSum_cosh 1

/-- Exercise 5(iii): the odd-power logarithm series at one half. -/
theorem logarithm_odd_half_sum :
    HasSum (fun n : ℕ => (1 / (2 * (n : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * n + 1))
      ((Real.log (3 / 2) - Real.log (1 / 2)) / 2) := by
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one
    (x := 1 / 2) (by norm_num)).div_const 2
  convert h using 1
  · funext n
    ring
  · norm_num

/-- Exercise 5(iv): the differentiated geometric series at one half. -/
theorem index_weighted_geometric_half_sum :
    HasSum (fun n : ℕ => (n : ℝ) / 2 ^ n) 2 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num [Real.norm_eq_abs])
  convert h using 1
  · funext n
    rw [div_pow, one_pow, mul_one_div]
  · norm_num

/-- Exercise 5(v): evaluation via the power series of the logarithm. -/
theorem reciprocal_geometric_log_sum :
    HasSum (fun n : ℕ => 1 / (3 ^ n * ((n : ℝ) + 1))) (-3 * Real.log (2 / 3)) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one
    (x := 1 / 3) (by norm_num)).mul_left (3 : ℝ)
  convert h using 1
  · funext n
    rw [div_pow, pow_succ]
    have hn : (3 : ℝ) ^ n ≠ 0 := by positivity
    have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    simp [pow_succ]
  · norm_num

end Spivak.Calculus.Chapter24.Exercises

end

section

open Filter Set
open scoped Topology

namespace Spivak.Calculus.Chapter24.Exercises

/-- Scalar coefficients agree when their power series agree near the center. -/
theorem power_series_coefficients_unique {a b : ℕ → ℝ} {f g : ℝ → ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ b) 0)
    (he : f =ᶠ[𝓝 0] g) : a = b := by
  have h := hf.eq_formalMultilinearSeries_of_eventually hg he
  funext n
  have hn := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p n (fun _ => 1)) h
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] using hn

/-- Exercise 12: equality along a sequence approaching the center through
nonzero arguments implies equality of coefficients. The puncture excludes
the constant zero sequence, which supplies no information on higher coefficients. -/
theorem power_series_coefficients_unique_of_sequence {a b : ℕ → ℝ}
    {f g : ℝ → ℝ} {u : ℕ → ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ b) 0)
    (hu : Tendsto u atTop (𝓝 0)) (hne : ∀ᶠ n in atTop, u n ≠ 0)
    (he : ∀ᶠ n in atTop, f (u n) = g (u n)) : a = b := by
  have hp : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, by simpa using hne⟩
  apply power_series_coefficients_unique hf hg
  apply (hf.analyticAt.frequently_eq_iff_eventually_eq hg.analyticAt).mp
  intro hnot
  obtain ⟨_, hne, heq⟩ := ((hp.eventually hnot).and he).exists
  exact hne heq

/-- Exercise 22(a): a uniform limit of bounded real functions is bounded. -/
theorem uniform_limit_bounded {s : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ∃ M : ℝ, ∀ x ∈ s, |F n x| ≤ M)
    (h : TendstoUniformlyOn F f atTop s) : ∃ M : ℝ, ∀ x ∈ s, |f x| ≤ M := by
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one).exists
  obtain ⟨M, hM⟩ := hF n
  refine ⟨1 + M, fun x hx => ?_⟩
  have hdist := hn x hx
  rw [Real.dist_eq] at hdist
  have htriangle := abs_add_le (f x - F n x) (F n x)
  rw [sub_add_cancel] at htriangle
  linarith [hM x hx]

/-- Exercise 22(b): continuous functions can have an unbounded pointwise
limit, here the reciprocal function on the closed unit interval. -/
theorem pointwise_limit_unbounded :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), (∀ n, Continuous (F n)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (F · x) atTop (𝓝 (f x))) ∧
      ¬ BddAbove (f '' Icc (0 : ℝ) 1) := by
  let F : ℕ → ℝ → ℝ := fun n x => x / (x ^ 2 + 1 / ((n : ℝ) + 1))
  refine ⟨F, fun x => x⁻¹, ?_, ?_, ?_⟩
  · intro n
    unfold F
    exact continuous_id.div ((continuous_id.pow 2).add continuous_const)
      (fun x => by dsimp; positivity)
  · intro x _
    by_cases h : x = 0
    · subst x
      simp [F]
    · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_add (x ^ 2)
      rw [add_zero] at ht
      have hu := (tendsto_const_nhds (x := x)).div ht (pow_ne_zero 2 h)
      have hq : x / x ^ 2 = x⁻¹ := by field_simp
      simpa only [F, hq] using hu
  · rintro ⟨M, hM⟩
    let x : ℝ := (|M| + 2)⁻¹
    have hx : x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by dsimp [x]; positivity, ?_⟩
      dsimp [x]
      apply inv_le_one_of_one_le₀
      linarith [abs_nonneg M]
    have hl := hM (show x⁻¹ ∈ (fun x : ℝ => x⁻¹) '' Icc (0 : ℝ) 1 from ⟨x, hx, rfl⟩)
    change x⁻¹ ≤ M at hl
    rw [show x⁻¹ = |M| + 2 by simp [x]] at hl
    linarith [le_abs_self M]

/-- Exercise 23: derivatives are pointwise limits of continuous difference quotients. -/
theorem derivative_pointwise_continuous_limit {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, Continuous (F n)) ∧
      ∀ x, Tendsto (F · x) atTop (𝓝 (deriv f x)) := by
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      have hp : 0 < h n := by dsimp [h]; positivity
      simpa using hp.ne'
  refine ⟨fun n x => (h n)⁻¹ * (f (x + h n) - f x), ?_, ?_⟩
  · intro n
    exact continuous_const.mul ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous)
  · intro x
    simpa only [Function.comp_apply, smul_eq_mul] using
      ((hf x).hasDerivAt.tendsto_slope_zero.comp ht)

/-- Exercise 27(b): Dini's theorem for decreasing real sequences on a closed interval. -/
theorem dini_decreasing_interval {a b : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ContinuousOn (F n) (Icc a b))
    (hdec : ∀ x ∈ Icc a b, Antitone (F · x))
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, Tendsto (F · x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn F f atTop (Icc a b) :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hF hdec hf h

/-- Exercise 27(b): Dini's theorem for increasing real sequences on a closed interval. -/
theorem dini_increasing_interval {a b : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ContinuousOn (F n) (Icc a b))
    (hinc : ∀ x ∈ Icc a b, Monotone (F · x))
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, Tendsto (F · x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn F f atTop (Icc a b) :=
  Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hF hinc hf h

/-- Exercise 28(a): uniform convergence allows simultaneous evaluation along a convergent sequence. -/
theorem uniform_limit_along_arguments {s : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {v : ℕ → ℝ} {x : ℝ} (hx : x ∈ s) (hF : ∀ n, ContinuousOn (F n) s)
    (h : TendstoUniformlyOn F f atTop s) (hv : Tendsto v atTop (𝓝[s] x)) :
    Tendsto (fun n => F n (v n)) atTop (𝓝 (f x)) := by
  exact h.tendsto_comp (h.continuousOn ((Eventually.of_forall hF).frequently) x hx) hv

end Spivak.Calculus.Chapter24.Exercises

end

section

open Filter Finset Set
open scoped Topology

namespace Spivak.Calculus.Chapter24.Exercises

/-- Abel summation bounds finite weighted sums by the bound on ordinary
partial sums, when the weights decrease from a value at most one. -/
private theorem weighted_sum_bound {a w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ n, |∑ i ∈ range n, a i| ≤ B)
    (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n) (hw1 : w 0 ≤ 1) (n : ℕ) :
    |∑ i ∈ range n, w i * a i| ≤ B := by
  let S : ℕ → ℝ := fun n => ∑ i ∈ range n, a i
  have hd (k : ℕ) : 0 ≤ w k - w (k + 1) :=
    sub_nonneg.mpr (hw (Nat.le_succ k))
  have hi := sum_range_by_parts w a n
  simp only [smul_eq_mul] at hi
  rw [hi]
  change |w (n - 1) * S n - ∑ i ∈ range (n - 1), (w (i + 1) - w i) * S (i + 1)| ≤ B
  have hs : |∑ i ∈ range (n - 1), (w (i + 1) - w i) * S (i + 1)| ≤
      ∑ i ∈ range (n - 1), (w i - w (i + 1)) * B := by
    have hnorm := norm_sum_le (range (n - 1)) (fun i => (w (i + 1) - w i) * S (i + 1))
    simp only [Real.norm_eq_abs] at hnorm
    refine hnorm.trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hw (Nat.le_succ i))), neg_sub]
    exact mul_le_mul_of_nonneg_left (hA _) (hd i)
  have ht : ∑ i ∈ range (n - 1), (w i - w (i + 1)) = w 0 - w (n - 1) := by
    simpa using congrArg Neg.neg (sum_range_sub w (n - 1))
  calc
    _ ≤ |w (n - 1) * S n| +
        |∑ i ∈ range (n - 1), (w (i + 1) - w i) * S (i + 1)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (w (n - 1) * S n) (-(∑ i ∈ range (n - 1), (w (i + 1) - w i) * S (i + 1))))
    _ ≤ w (n - 1) * B + ∑ i ∈ range (n - 1), (w i - w (i + 1)) * B := by
      apply add_le_add _ hs
      rw [abs_mul, abs_of_nonneg (hw0 _)]
      exact mul_le_mul_of_nonneg_left (hA _) (hw0 _)
    _ = w 0 * B := by rw [← sum_mul, ht]; ring
    _ ≤ B := by simpa using mul_le_mul_of_nonneg_right hw1 hB

/-- Exercise 19: if the series at one converges in its stated order, the
power series converges uniformly throughout the closed interval [0,1].
The value at one is specified separately to allow conditional convergence. -/
theorem abel_uniform_convergence {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n => ∑ k ∈ range n, a k) atTop (𝓝 L)) :
    TendstoUniformlyOn (fun n (x : ℝ) => ∑ k ∈ range n, a k * x ^ k)
      (fun x => if x = 1 then L else ∑' k, a k * x ^ k) atTop (Set.Icc 0 1) := by
  have hC : UniformCauchySeqOn (fun n (x : ℝ) => ∑ k ∈ range n, a k * x ^ k) atTop
      (Set.Icc 0 1) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq (ε / 2) (half_pos hε)
    have ht (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
        |(∑ k ∈ range n, a k * x ^ k) - ∑ k ∈ range m, a k * x ^ k| < ε := by
      rw [← sum_Ico_eq_sub _ hmn]
      have hw : Antitone (fun k : ℕ => x ^ (m + k)) :=
        fun i j hij => pow_le_pow_of_le_one hx.1 hx.2 (Nat.add_le_add_left hij m)
      have ha (k : ℕ) : |∑ i ∈ range k, a (m + i)| ≤ ε / 2 := by
        have he : ∑ i ∈ range k, a (m + i) = ∑ i ∈ Ico m (m + k), a i := by
          rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        rw [he, sum_Ico_eq_sub _ (Nat.le_add_right m k), ← Real.dist_eq]
        exact (hN (m + k) (hm.trans (Nat.le_add_right m k)) m hm).le
      have hb := weighted_sum_bound (a := fun i => a (m + i)) (w := fun i => x ^ (m + i))
        (half_pos hε).le ha hw (fun _ => pow_nonneg hx.1 _) (pow_le_one₀ hx.1 hx.2) (n - m)
      have he : ∑ i ∈ range (n - m), x ^ (m + i) * a (m + i) = ∑ i ∈ Ico m n, a i * x ^ i := by
        rw [sum_Ico_eq_sum_range]
        apply sum_congr rfl
        intro i _
        exact mul_comm _ _
      rw [← he]
      exact hb.trans_lt (half_lt_self hε)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rcases le_total n m with hnm | hmn
    · simpa only [Real.dist_eq] using ht n m hn hnm x hx
    · rw [dist_comm, Real.dist_eq]
      exact ht m n hm hmn x hx
  apply hC.tendstoUniformlyOn_of_tendsto
  intro x hx
  by_cases he : x = 1
  · subst x
    simpa using h
  · have habs : ‖x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact lt_of_le_of_ne hx.2 he
    simpa only [if_neg he] using
      (summable_powerSeries_of_norm_lt_one h.cauchySeq habs).hasSum.tendsto_sum_nat

/-- Abel's one-sided limit statement for the same ordered series. -/
theorem abel_limit_at_one {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n => ∑ k ∈ range n, a k) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => ∑' k, a k * x ^ k) (𝓝[<] 1) (𝓝 L) :=
  Real.tendsto_tsum_powerSeries_nhdsWithin_lt h

/-- Exercise 20: Grandi's series has Abel sum one half, but no ordinary sum. -/
theorem grandi_abel_but_not_ordinary :
    Tendsto (fun x : ℝ => ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ n) (𝓝[<] 1) (𝓝 (1 / 2)) ∧
      ¬ ∃ L : ℝ, Tendsto (fun n => ∑ k ∈ range n, (-1 : ℝ) ^ k) atTop (𝓝 L) := by
  constructor
  · have hf : ContinuousAt (fun x : ℝ => (1 + x)⁻¹) 1 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    have ht : Tendsto (fun x : ℝ => (1 + x)⁻¹) (𝓝[<] 1) (𝓝 (1 / 2)) := by
      convert hf.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1) using 1
      norm_num
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hx' : |(-1 : ℝ) * x| < 1 := by simpa [abs_of_pos hx.1] using hx.2
    rw [show (fun n : ℕ => (-1 : ℝ) ^ n * x ^ n) = fun n : ℕ => ((-1 : ℝ) * x) ^ n by
      funext n; exact (mul_pow _ _ _).symm]
    rw [tsum_geometric_of_abs_lt_one hx']
    congr 1
    ring
  · rintro ⟨L, h⟩
    have ht : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 0) := by
      have hh := (h.comp (tendsto_add_atTop_nat 1)).sub h
      rw [sub_self] at hh
      apply hh.congr
      intro n
      change (∑ k ∈ range (n + 1), (-1 : ℝ) ^ k) - (∑ k ∈ range n, (-1 : ℝ) ^ k) = _
      rw [sum_range_succ, add_sub_cancel_left]
    have habs : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      simpa [abs_pow] using ht.abs
    have he : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds habs
    norm_num at he

end Spivak.Calculus.Chapter24.Exercises

end

section

open Filter Finset
open scoped Topology

namespace Spivak.Calculus.Chapter24.Exercises

/-- Exercise 21(b): if two ordered series and their Cauchy product
converge, the product series has the expected sum. -/
theorem abel_cauchy_product {a b : ℕ → ℝ} {A B C : ℝ}
    (ha : Tendsto (fun n => ∑ k ∈ range n, a k) atTop (𝓝 A))
    (hb : Tendsto (fun n => ∑ k ∈ range n, b k) atTop (𝓝 B))
    (hc : Tendsto (fun n => ∑ k ∈ range n, ∑ p ∈ antidiagonal k, a p.1 * b p.2)
      atTop (𝓝 C)) : C = A * B := by
  have hpa := Real.tendsto_tsum_powerSeries_nhdsWithin_lt ha
  have hpb := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hb
  have hpc := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hc
  refine tendsto_nhds_unique hpc ((hpa.mul hpb).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hsa := summable_powerSeries_of_norm_lt_one ha.cauchySeq hnorm
  have hsb := summable_powerSeries_of_norm_lt_one hb.cauchySeq hnorm
  have hsa' : Summable (fun n => ‖a n * x ^ n‖) := by
    simpa only [Real.norm_eq_abs] using hsa.abs
  have hsb' : Summable (fun n => ‖b n * x ^ n‖) := by
    simpa only [Real.norm_eq_abs] using hsb.abs
  change (∑' n, a n * x ^ n) * (∑' n, b n * x ^ n) =
    ∑' n, (∑ p ∈ antidiagonal n, a p.1 * b p.2) * x ^ n
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa' hsb']
  apply tsum_congr
  intro n
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  have hp' := mem_antidiagonal.mp hp
  rw [← hp', pow_add]
  ring

end Spivak.Calculus.Chapter24.Exercises

end

section

open Set Filter
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter24

/-- Exercise 17: the recursively determined reciprocal coefficients give a convergent
power series representing the reciprocal near zero. The two coefficient identities
uniquely determine the coefficients by induction. -/
theorem reciprocal_powerSeries_coefficients {c : ℕ → ℝ} {x₀ L : ℝ} (hx₀ : x₀ ≠ 0)
    (hc : c 0 = 1)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * x₀ ^ n) atTop (𝓝 L)) :
    ∃ d : ℕ → ℝ, ∃ ε > 0,
      d 0 = 1 ∧
      (∀ n : ℕ, d (n + 1) = -(∑ k ∈ Finset.range (n + 1), d k * c (n + 1 - k))) ∧
      ∀ x : ℝ, |x| < ε → HasSum (fun n => d n * x ^ n) (powerSeries c x)⁻¹ := by
  obtain ⟨d, ε, hε, hd⟩ := reciprocal_powerSeries_representation hx₀ (by rw [hc]; norm_num) h
  let r := min (ε / 2) (|x₀| / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos (abs_pos.mpr hx₀))
  have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hrx : r < |x₀| := (min_le_right _ _).trans_lt (half_lt_self (abs_pos.mpr hx₀))
  have hdr := (hd r (by simpa [abs_of_pos hr] using hrε)).tendsto_sum_nat
  let q : ℕ → ℝ := fun n => ∑ p ∈ Finset.antidiagonal n, d p.1 * c p.2
  have hprod (x : ℝ) (hx : |x| < r) :
      HasSum (fun n => q n * x ^ n) ((powerSeries c x)⁻¹ * powerSeries c x) := by
    have h₁ := (powerSeries_abs_summable (by simpa [abs_of_pos hr] using hx) hdr).1
    have h₂ := (powerSeries_abs_summable (hx.trans hrx) h).1
    rw [← (hd x (hx.trans hrε)).tsum_eq, ← powerSeries]
    exact powerSeries_hasSum_cauchyProduct h₁ h₂
  have hq := powerSeries_hasFPowerSeriesAt (half_pos hr).ne'
    (hprod (r / 2) (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)).tendsto_sum_nat
  let e : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have he (x : ℝ) : HasSum (fun n => e n * x ^ n) 1 := by
    convert (hasSum_single (f := fun n : ℕ => e n * x ^ n) 0
      (fun n hn => by simp [e, hn])) using 1
    simp [e]
  have he' := powerSeries_hasFPowerSeriesAt (one_ne_zero : (1 : ℝ) ≠ 0) (he 1).tendsto_sum_nat
  have hc₀ : powerSeries c 0 = 1 := by
    rw [powerSeries, tsum_eq_single 0]
    · simp [hc]
    · intro n hn
      simp [zero_pow hn]
  have hnonzero : ∀ᶠ x in 𝓝 (0 : ℝ), powerSeries c x ≠ 0 :=
    (powerSeries_hasFPowerSeriesAt hx₀ h).analyticAt.continuousAt.eventually_ne
      (by rw [hc₀]; norm_num)
  have heq : powerSeries q =ᶠ[𝓝 0] powerSeries e := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr, hnonzero] with x hx hn
    have hx' : |x| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    exact (hprod x hx').tsum_eq.trans ((inv_mul_cancel₀ hn).trans (he x).tsum_eq.symm)
  have hcoeff := (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ)
    (hq.eq_formalMultilinearSeries_of_eventually he' heq)
  have hbase : d 0 = 1 := by
    simpa [q, e, hc] using congrFun hcoeff 0
  refine ⟨d, ε, hε, hbase, fun n => ?_, hd⟩
  have hn := congrFun hcoeff (n + 1)
  simp only [q, e, Nat.succ_ne_zero, if_false] at hn
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at hn
  push_cast at hn
  simpa [hc] using (eq_neg_of_add_eq_zero_right hn)

end Spivak.Calculus.Chapter24

end

section

open Filter Finset
open scoped Topology

namespace Spivak.Calculus.Chapter24.Exercises

/-- The terms of the paired logarithm series in Exercise 18. -/
noncomputable def pairedLogTerm (n : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) - x ^ (n + 1) / (2 * (n : ℝ) + 2)

/-- Exercise 18: the paired series converges uniformly on each closed
subinterval centered at zero of radius less than one. -/
theorem paired_log_uniform {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    TendstoUniformlyOn (fun N (x : ℝ) => ∑ n ∈ range N, pairedLogTerm n x)
      (fun x => Real.log (1 + x) / 2) atTop (Set.Icc (-a) a) := by
  have hu := (summable_geometric_of_lt_one ha ha').mul_left (2 : ℝ)
  have hB (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-a) a) : ‖pairedLogTerm n x‖ ≤ 2 * a ^ n := by
    have hx' : |x| ≤ a := abs_le.mpr hx
    have hbound (k : ℕ) (hk : n ≤ k) (d : ℝ) (hd : 1 ≤ d) : |x ^ k / d| ≤ a ^ n := by
      rw [abs_div, abs_pow, abs_of_nonneg (by linarith : 0 ≤ d)]
      exact (div_le_self (pow_nonneg (abs_nonneg x) _) hd).trans
        ((pow_le_pow_left₀ (abs_nonneg x) hx' _).trans (pow_le_pow_of_le_one ha ha'.le hk))
    rw [Real.norm_eq_abs, pairedLogTerm, sub_eq_add_neg]
    have hs := abs_add_le (x ^ (2 * n + 1) / (2 * (n : ℝ) + 1))
      (-(x ^ (n + 1) / (2 * (n : ℝ) + 2)))
    rw [abs_neg] at hs
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hu := hbound (2 * n + 1) (by omega) (2 * n + 1) (by linarith)
    have hv := hbound (n + 1) (by omega) (2 * n + 2) (by linarith)
    exact hs.trans (by linarith)
  apply (tendstoUniformlyOn_tsum_nat hu hB).congr_right
  intro x hx
  have hx' := (abs_le.mpr hx).trans_lt ha'
  have h₁ := (Real.hasSum_log_sub_log_of_abs_lt_one hx').mul_left (1 / 2)
  have h₂ := (Real.hasSum_pow_div_log_of_abs_lt_one hx').mul_left (1 / 2)
  have hh : HasSum (fun n => pairedLogTerm n x) (Real.log (1 + x) / 2) := by
    convert h₁.sub h₂ using 1
    · funext n
      dsimp [pairedLogTerm]
      rw [show 2 * (n : ℝ) + 2 = 2 * ((n : ℝ) + 1) by ring, div_mul_eq_div_div]
      ring
    · ring
  exact hh.tsum_eq

/-- The alternating harmonic series sums in order to the logarithm of two. -/
private theorem alternating_harmonic_log_two :
    Tendsto (fun N => ∑ k ∈ range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1)) atTop
      (𝓝 (Real.log 2)) := by
  let a (k : ℕ) : ℝ := (-1 : ℝ) ^ k / ((k : ℝ) + 1)
  have hm : Antitone (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    linarith
  obtain ⟨L, hL⟩ := hm.tendsto_alternating_series_of_tendsto_zero
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto (fun N => ∑ k ∈ range N, a k) atTop (𝓝 L) := by
    simpa only [a, mul_one_div] using hL
  have hab := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt ha).mul
    (nhdsWithin_le_nhds : Tendsto id (𝓝[<] (1 : ℝ)) (𝓝 1))
  rw [mul_one] at hab
  have hg : Tendsto (fun x : ℝ => Real.log (1 + x)) (𝓝[<] 1) (𝓝 L) := by
    apply hab.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with x hx
    rw [← tsum_mul_right]
    have ht := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x)
      (by rw [abs_neg]; exact abs_lt.mpr hx)).neg
    have he (n : ℕ) : a n * x ^ n * x = -((-x) ^ (n + 1) / ((n : ℝ) + 1)) := by
      rw [show -x = (-1 : ℝ) * x by ring, mul_pow, pow_succ (-1 : ℝ), pow_succ x]
      dsimp [a]
      ring
    simp_rw [he]
    simpa only [sub_neg_eq_add, neg_neg] using ht.tsum_eq
  have hc : Tendsto (fun x : ℝ => Real.log (1 + x)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have he := ((Real.continuousAt_log (x := 1 + (1 : ℝ)) (by norm_num)).comp
      (continuousAt_const.add continuousAt_id)).tendsto
    convert he.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1) using 1
    norm_num
  exact (tendsto_nhds_unique hg hc) ▸ ha

/-- Exercise 18: the sum at one is log two rather than half log two. -/
theorem paired_log_at_one :
    Tendsto (fun N => ∑ n ∈ range N, pairedLogTerm n 1) atTop (𝓝 (Real.log 2)) := by
  have hscale : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  have he (N : ℕ) : (∑ k ∈ range (2 * N), (-1 : ℝ) ^ k / ((k : ℝ) + 1)) =
      ∑ n ∈ range N, pairedLogTerm n 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, pairedLogTerm]
      simp [pow_add, pow_mul]
      ring
  exact (alternating_harmonic_log_two.comp hscale).congr he

end Spivak.Calculus.Chapter24.Exercises

end
