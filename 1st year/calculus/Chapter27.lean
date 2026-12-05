import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Spivak, Calculus, Chapter 27: Complex Power Series

Ordered convergence of complex series, radii of convergence, termwise
differentiation, and selected applications and exercises. Ordered convergence
is expressed using initial partial sums. Mathlib sums are used in the
regions where the series converge absolutely.
-/

section

open Complex Filter Set
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter27

/-- Partial sums in their original order, starting with the empty sum. -/
def partialSums {A : Type*} [AddCommMonoid A] (u : ℕ → A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range n, u k

/-- A series has an ordered sum when its sequence of partial sums converges. -/
def OrderedHasSum {A : Type*} [AddCommMonoid A] [TopologicalSpace A] (u : ℕ → A) (L : A) : Prop :=
  Tendsto (partialSums u) atTop (𝓝 L)

/-- Convergence of a series in its prescribed order. -/
def OrderedConverges {A : Type*} [AddCommMonoid A] [TopologicalSpace A] (u : ℕ → A) : Prop :=
  ∃ L, OrderedHasSum u L

/-- Theorem 1: a complex sequence converges exactly when both coordinates
converge to the corresponding coordinates of its limit. -/
theorem sequence_limit_iff_coordinates (u : ℕ → ℂ) (L : ℂ) :
    Tendsto u atTop (𝓝 L) ↔
      Tendsto (fun n => (u n).re) atTop (𝓝 L.re) ∧
      Tendsto (fun n => (u n).im) atTop (𝓝 L.im) := by
  constructor
  · intro h
    exact ⟨(continuous_re.tendsto _).comp h, (continuous_im.tendsto _).comp h⟩
  · rintro ⟨hr, hi⟩
    have hR := (continuous_ofReal.tendsto L.re).comp hr
    have hI := (continuous_ofReal.tendsto L.im).comp hi
    simpa only [Function.comp_apply, re_add_im] using hR.add (hI.mul_const I)

/-- The Cartesian version with real and imaginary coordinate sequences given separately. -/
theorem cartesian_sequence_limit (u v : ℕ → ℝ) (a b : ℝ) :
    Tendsto (fun n => (u n : ℂ) + (v n : ℂ) * I) atTop (𝓝 ((a : ℂ) + (b : ℂ) * I)) ↔
      Tendsto u atTop (𝓝 a) ∧ Tendsto v atTop (𝓝 b) := by
  rw [sequence_limit_iff_coordinates]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

private theorem partialSums_re (u : ℕ → ℂ) (n : ℕ) :
    (partialSums u n).re = partialSums (fun k => (u k).re) n := by
  exact map_sum Complex.reCLM _ _

private theorem partialSums_im (u : ℕ → ℂ) (n : ℕ) :
    (partialSums u n).im = partialSums (fun k => (u k).im) n := by
  exact map_sum Complex.imCLM _ _

/-- Theorem 2: the ordered sum has the ordered sums of the coordinates as its real and imaginary parts. -/
theorem series_sum_iff_coordinates (u : ℕ → ℂ) (L : ℂ) :
    OrderedHasSum u L ↔
      OrderedHasSum (fun n => (u n).re) L.re ∧ OrderedHasSum (fun n => (u n).im) L.im := by
  unfold OrderedHasSum
  rw [sequence_limit_iff_coordinates]
  simp only [partialSums_re, partialSums_im]

/-- Theorem 2, convergence formulation. -/
theorem series_convergence_iff_coordinates (u : ℕ → ℂ) :
    OrderedConverges u ↔
      OrderedConverges (fun n => (u n).re) ∧ OrderedConverges (fun n => (u n).im) := by
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨hr, hi⟩ := (series_sum_iff_coordinates u L).mp hL
    exact ⟨⟨L.re, hr⟩, ⟨L.im, hi⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a : ℂ) + (b : ℂ) * I, (series_sum_iff_coordinates u _).mpr ?_⟩
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using And.intro ha hb

/-- Theorem 3: absolute convergence is equivalent to absolute convergence of both coordinates. -/
theorem absolute_convergence_iff_coordinates (u : ℕ → ℂ) :
    Summable (fun n => ‖u n‖) ↔
      Summable (fun n => |(u n).re|) ∧ Summable (fun n => |(u n).im|) := by
  constructor
  · intro h
    exact ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => abs_re_le_norm (u n)) h,
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => abs_im_le_norm (u n)) h⟩
  · rintro ⟨hr, hi⟩
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_le_abs_re_add_abs_im (u n)) (hr.add hi)

/-- The direct absolute convergence implication, as requested in Exercise 13(c). -/
theorem absolutely_convergent_complex_series {u : ℕ → ℂ} (h : Summable fun n => ‖u n‖) :
    OrderedHasSum u (∑' n, u n) :=
  h.of_norm.tendsto_sum_tsum_nat

/-- A permutation preserves both absolute convergence and the ordered sum. -/
theorem absolutely_convergent_complex_rearrangement {u : ℕ → ℂ}
    (h : Summable fun n => ‖u n‖) (e : Equiv.Perm ℕ) :
    Summable (fun n => ‖u (e n)‖) ∧ OrderedHasSum (u ∘ e) (∑' n, u n) :=
  ⟨e.summable_iff.mpr h, ((e.hasSum_iff).mpr h.of_norm.hasSum).tendsto_sum_nat⟩

/-- Exercise 13(a): the coordinate characterization of complex Cauchy sequences. -/
theorem cauchy_complex_iff_coordinates (u : ℕ → ℂ) :
    CauchySeq u ↔ CauchySeq (fun n => (u n).re) ∧ CauchySeq (fun n => (u n).im) := by
  constructor
  · intro hu
    exact ⟨Complex.reCLM.uniformContinuous.comp_cauchySeq hu,
      Complex.imCLM.uniformContinuous.comp_cauchySeq hu⟩
  · rintro ⟨hr, hi⟩
    have hc := cauchySeq_tendsto_of_complete hr
    have hd := cauchySeq_tendsto_of_complete hi
    obtain ⟨a, ha⟩ := hc
    obtain ⟨b, hb⟩ := hd
    have he : Tendsto u atTop (𝓝 ((a : ℂ) + (b : ℂ) * I)) := by
      apply (sequence_limit_iff_coordinates _ _).mpr
      simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using And.intro ha hb
    exact he.cauchySeq

/-- Exercise 13(b): a complex Cauchy sequence converges. -/
theorem complex_cauchy_converges {u : ℕ → ℂ} (h : CauchySeq u) :
    ∃ L : ℂ, Tendsto u atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete h

end Spivak.Calculus.Chapter27

end

section

open Set Filter
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter27

/-- Convergence of the partial sums of a complex power series centered at zero. -/
def ComplexPowerSeriesConverges (c : ℕ → ℂ) (z : ℂ) : Prop :=
  OrderedConverges (fun n => c n * z ^ n)

private theorem complexPowerTerms_tendsto_zero {c : ℕ → ℂ} {z₀ L : ℂ}
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * z₀ ^ n) atTop (𝓝 L)) :
    Tendsto (fun n => c n * z₀ ^ n) atTop (𝓝 0) := by
  have h' := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa [Function.comp_def, Finset.sum_range_succ] using h'

/-- Geometric majorants for the terms and the derivative terms on a smaller closed disk. -/
theorem complexPowerSeries_majorants {c : ℕ → ℂ} {z₀ : ℂ} {a : ℝ}
    (ha₀ : 0 ≤ a) (ha : a < ‖z₀‖) (h : ComplexPowerSeriesConverges c z₀) :
    ∃ u v : ℕ → ℝ, Summable u ∧ Summable v ∧
      (∀ n z, ‖z‖ ≤ a → ‖c n * z ^ n‖ ≤ u n) ∧
      (∀ n z, ‖z‖ ≤ a → ‖c (n + 1) * (n + 1 : ℕ) * z ^ n‖ ≤ v n) := by
  have hz₀ : 0 < ‖z₀‖ := ha₀.trans_lt ha
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := (complexPowerTerms_tendsto_zero hL).norm.bddAbove_range
  have hM' (n : ℕ) : ‖c n‖ * ‖z₀‖ ^ n ≤ M := by
    simpa [norm_mul, norm_pow] using hM (mem_range_self n)
  let r := a / ‖z₀‖
  have hprod : ‖z₀‖ * r = a := by
    dsimp [r]
    field_simp [hz₀.ne']
  have hprod_pow (n : ℕ) : ‖z₀‖ ^ n * r ^ n = a ^ n := by
    rw [← mul_pow, hprod]
  have hr₀ : 0 ≤ r := div_nonneg ha₀ hz₀.le
  have hr : r < 1 := (div_lt_one hz₀).mpr ha
  have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr₀ hr
  have hgn : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hr₀] using hr)
  have hgs : Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
    simpa only [add_mul, one_mul] using hgn.add hg
  refine ⟨fun n => M * r ^ n, fun n => (M / ‖z₀‖) * (((n : ℝ) + 1) * r ^ n),
    hg.mul_left _, hgs.mul_left _, ?_, ?_⟩
  · intro n z hz
    rw [norm_mul, norm_pow]
    calc
      ‖c n‖ * ‖z‖ ^ n ≤ ‖c n‖ * a ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (norm_nonneg _)
      _ = (‖c n‖ * ‖z₀‖ ^ n) * r ^ n := by rw [mul_assoc, hprod_pow]
      _ ≤ M * r ^ n := mul_le_mul_of_nonneg_right (hM' n) (pow_nonneg hr₀ n)
  · intro n z hz
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc
      ‖c (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ n ≤
          ‖c (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * a ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity)
      _ = (‖c (n + 1)‖ * ‖z₀‖ ^ (n + 1)) / ‖z₀‖ * (((n : ℝ) + 1) * r ^ n) := by
        rw [← hprod_pow n, pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp [hz₀.ne']
      _ ≤ (M / ‖z₀‖) * (((n : ℝ) + 1) * r ^ n) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM' (n + 1)) hz₀.le)
          (by positivity)

/-- Theorem 4. The power series and its differentiated series converge absolutely at every
point strictly closer to zero than a point of convergence. -/
theorem complexPowerSeries_abs_summable {c : ℕ → ℂ} {z₀ z : ℂ}
    (hz : ‖z‖ < ‖z₀‖) (h : ComplexPowerSeriesConverges c z₀) :
    Summable (fun n => ‖c n * z ^ n‖) ∧
      Summable (fun n => ‖c (n + 1) * (n + 1 : ℕ) * z ^ n‖) := by
  obtain ⟨u, v, hu, hv, hb, hd⟩ := complexPowerSeries_majorants (norm_nonneg z) hz h
  exact ⟨hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n z le_rfl),
    hv.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hd n z le_rfl)⟩

theorem ComplexPowerSeriesConverges.of_abs_summable {c : ℕ → ℂ} {z : ℂ}
    (h : Summable fun n => ‖c n * z ^ n‖) : ComplexPowerSeriesConverges c z :=
  ⟨_, h.of_norm.tendsto_sum_tsum_nat⟩

theorem complexPowerSeriesConverges_zero (c : ℕ → ℂ) : ComplexPowerSeriesConverges c 0 := by
  apply ComplexPowerSeriesConverges.of_abs_summable
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp [zero_pow hn]

/-- Theorem 5. A complex power series converges only at zero, converges absolutely everywhere,
or has a positive finite radius. In the finite case it converges absolutely inside the circle
and diverges outside the circle. -/
theorem complexPowerSeries_radius_trichotomy (c : ℕ → ℂ) :
    (∀ z, ComplexPowerSeriesConverges c z ↔ z = 0) ∨
      (∀ z : ℂ, Summable fun n => ‖c n * z ^ n‖) ∨
      (∃ R : ℝ, 0 < R ∧
        (∀ z : ℂ, ‖z‖ < R → Summable fun n => ‖c n * z ^ n‖) ∧
        (∀ z : ℂ, R < ‖z‖ → ¬ ComplexPowerSeriesConverges c z)) := by
  classical
  by_cases hnonzero : ∃ z, z ≠ 0 ∧ ComplexPowerSeriesConverges c z
  · let S : Set ℝ := {r | ∃ z : ℂ, ComplexPowerSeriesConverges c z ∧ ‖z‖ = r}
    by_cases hb : BddAbove S
    · obtain ⟨z₀, hz₀, hz₀conv⟩ := hnonzero
      have hS₀ : ‖z₀‖ ∈ S := ⟨z₀, hz₀conv, rfl⟩
      refine Or.inr (Or.inr ⟨sSup S, (norm_pos_iff.mpr hz₀).trans_le (le_csSup hb hS₀), ?_, ?_⟩)
      · intro z hz
        obtain ⟨r, hrS, hr⟩ := exists_lt_of_lt_csSup ⟨_, hS₀⟩ hz
        obtain ⟨w, hw, rfl⟩ := hrS
        exact (complexPowerSeries_abs_summable hr hw).1
      · intro z hz h
        exact hz.not_ge (le_csSup hb (show ‖z‖ ∈ S from ⟨z, h, rfl⟩))
    · refine Or.inr (Or.inl ?_)
      intro z
      obtain ⟨r, hrS, hr⟩ := not_bddAbove_iff.mp hb ‖z‖
      obtain ⟨w, hw, rfl⟩ := hrS
      exact (complexPowerSeries_abs_summable hr hw).1
  · refine Or.inl (fun z => ⟨?_, ?_⟩)
    · intro h
      by_contra hz
      exact hnonzero ⟨z, hz, h⟩
    · rintro rfl
      exact complexPowerSeriesConverges_zero c

end Spivak.Calculus.Chapter27

end

section

open Set Filter
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter27

/-- The sum of a complex power series centered at zero. -/
noncomputable def complexPowerSeries (c : ℕ → ℂ) (x : ℂ) : ℂ := ∑' n, c n * x ^ n

/-- Derivative terms, starting with the derivative of the degree-one term. -/
def complexDerivativeTerm (c : ℕ → ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  c (n + 1) * (n + 1 : ℕ) * x ^ n

/-- Theorem 6: both the power series and the derivative series converge uniformly on every
closed disk centered at zero strictly inside a point of convergence. -/
theorem complexPowerSeries_uniformly {c : ℕ → ℂ} {x₀ : ℂ} {a : ℝ} (ha₀ : 0 ≤ a) (ha : a < ‖x₀‖)
    (h : ComplexPowerSeriesConverges c x₀) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, c n * x ^ n)
      (complexPowerSeries c) atTop (Metric.closedBall 0 a) ∧
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, complexDerivativeTerm c n x)
      (fun x => ∑' n, complexDerivativeTerm c n x) atTop (Metric.closedBall 0 a) := by
  obtain ⟨u, v, hu, hv, hb, hd⟩ := complexPowerSeries_majorants ha₀ ha h
  exact ⟨tendstoUniformlyOn_tsum_nat hu (fun n x hx => hb n x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)),
    tendstoUniformlyOn_tsum_nat hv (fun n x hx => hd n x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx))⟩

/-- Theorem 6: derivative of a power series, obtained by termwise differentiation. -/
theorem complexPowerSeries_hasDerivAt {c : ℕ → ℂ} {x₀ x : ℂ} (hx : ‖x‖ < ‖x₀‖)
    (h : ComplexPowerSeriesConverges c x₀) :
    HasDerivAt (complexPowerSeries c) (∑' n, complexDerivativeTerm c n x) x := by
  obtain ⟨a, hxa, ha⟩ := exists_between hx
  have ha₀ : 0 ≤ a := (norm_nonneg x).trans hxa.le
  obtain ⟨_, v, _, hv, _, hd⟩ := complexPowerSeries_majorants ha₀ ha h
  have hsum : HasDerivAt (fun y => ∑' n : ℕ, c (n + 1) * y ^ (n + 1))
      (∑' n, complexDerivativeTerm c n x) x := by
    apply hasDerivAt_tsum_of_isPreconnected hv Metric.isOpen_ball (convex_ball (0 : ℂ) a).isPreconnected
      (y₀ := 0)
    · intro n y _
      simpa [complexDerivativeTerm, mul_assoc] using (((hasDerivAt_id y).pow (n + 1)).const_mul (c (n + 1)))
    · exact fun n y hy => hd n y ((by simpa only [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < a).le)
    · have : 0 < a := (norm_nonneg x).trans_lt hxa
      simpa [Metric.mem_ball] using this
    · simp
    · simpa [Metric.mem_ball, dist_zero_right] using hxa
  have hadd := hsum.const_add (c 0)
  apply hadd.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : ℂ) a by simpa [Metric.mem_ball, dist_zero_right] using hxa)] with y hy
  have ha' : ‖y‖ < ‖x₀‖ := ((by simpa only [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < a)).trans ha
  have hsy : Summable (fun n => c n * y ^ n) := Summable.of_norm (complexPowerSeries_abs_summable ha' h).1
  simpa [complexPowerSeries, add_comm] using (hsy.sum_add_tsum_nat_add 1).symm

private theorem complexPowerSeries_eq_formalSum (c : ℕ → ℂ) :
    complexPowerSeries c = (FormalMultilinearSeries.ofScalars ℂ c).sum := by
  funext x
  change complexPowerSeries c x = FormalMultilinearSeries.ofScalarsSum c x
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [complexPowerSeries, smul_eq_mul]

/-- A power series is analytic at every point strictly inside its disk of convergence. -/
theorem complexPowerSeries_analyticAt {c : ℕ → ℂ} {x : ℂ}
    (hx : x ∈ Metric.eball 0 (FormalMultilinearSeries.ofScalars ℂ c).radius) :
    AnalyticAt ℂ (complexPowerSeries c) x := by
  have hr : 0 < (FormalMultilinearSeries.ofScalars ℂ c).radius :=
    bot_le.trans_lt (mem_eball_zero_iff.mp hx)
  have h := ((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall hr).analyticAt_of_mem hx
  simpa only [complexPowerSeries_eq_formalSum] using h

/-- In the open disk of convergence the power series is infinitely differentiable. -/
theorem complexPowerSeries_contDiffAt {c : ℕ → ℂ} {x : ℂ}
    (hx : x ∈ Metric.eball 0 (FormalMultilinearSeries.ofScalars ℂ c).radius) :
    ContDiffAt ℂ ⊤ (complexPowerSeries c) x :=
  (complexPowerSeries_analyticAt hx).contDiffAt

/-- With positive radius, the original coefficients are the Taylor coefficients at zero. -/
theorem complexPowerSeries_taylor_coeff {c : ℕ → ℂ}
    (hr : 0 < (FormalMultilinearSeries.ofScalars ℂ c).radius) (n : ℕ) :
    iteratedDeriv n (complexPowerSeries c) 0 = (n.factorial : ℂ) * c n := by
  have h : HasFPowerSeriesOnBall (complexPowerSeries c)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    rw [complexPowerSeries_eq_formalSum]
    exact (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall hr
  simpa [iteratedDeriv_eq_iteratedFDeriv, FormalMultilinearSeries.ofScalars_apply_eq,
    nsmul_eq_mul, smul_eq_mul] using (h.factorial_smul (1 : ℂ) n).symm

end Spivak.Calculus.Chapter27

end

section

open scoped BigOperators

namespace Spivak.Calculus.Chapter27

/-- The Cauchy product coefficient, written with pairs whose indices add to the given degree. -/
noncomputable def cauchyCoefficient (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2

private theorem cauchyCoefficient_mul_pow (a b : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    cauchyCoefficient a b n * z ^ n =
      ∑ p ∈ Finset.antidiagonal n, (a p.1 * z ^ p.1) * (b p.2 * z ^ p.2) := by
  rw [cauchyCoefficient, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

/-- Adding complex power series adds their coefficients. -/
theorem hasSum_powerSeries_add {a b : ℕ → ℂ} {z A B : ℂ}
    (ha : HasSum (fun n => a n * z ^ n) A) (hb : HasSum (fun n => b n * z ^ n) B) :
    HasSum (fun n => (a n + b n) * z ^ n) (A + B) := by
  simpa only [add_mul] using ha.add hb

/-- The Cauchy product converges absolutely, and its sum is the product of the two sums. -/
theorem complexPowerSeries_cauchyProduct {a b : ℕ → ℂ} {z : ℂ}
    (ha : Summable fun n => ‖a n * z ^ n‖) (hb : Summable fun n => ‖b n * z ^ n‖) :
    (Summable fun n => ‖cauchyCoefficient a b n * z ^ n‖) ∧
      (∑' n, cauchyCoefficient a b n * z ^ n) =
        (∑' n, a n * z ^ n) * (∑' n, b n * z ^ n) := by
  simp only [cauchyCoefficient_mul_pow]
  exact ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm
    (f := fun n => a n * z ^ n) (g := fun n => b n * z ^ n) ha hb,
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := fun n => a n * z ^ n) (g := fun n => b n * z ^ n) ha hb).symm⟩

end Spivak.Calculus.Chapter27

end

section

/-!
# Spivak, Calculus, Chapter 27: the exponential and trigonometric series

The exponential, sine, and cosine series converge on the whole complex plane.
Splitting the exponential series into its even and odd terms gives Euler's formula.
-/

open scoped Nat

namespace Spivak.Calculus.Chapter27

theorem hasSum_complexExp (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n ! : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem hasSum_complexSin (z : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n * z ^ (2 * n + 1) / ((2 * n + 1)! : ℂ))
      (Complex.sin z) :=
  Complex.hasSum_sin z

theorem hasSum_complexCos (z : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n * z ^ (2 * n) / ((2 * n)! : ℂ)) (Complex.cos z) :=
  Complex.hasSum_cos z

theorem hasDerivAt_complexExp (z : ℂ) : HasDerivAt Complex.exp (Complex.exp z) z :=
  Complex.hasDerivAt_exp z

theorem hasDerivAt_complexSin (z : ℂ) : HasDerivAt Complex.sin (Complex.cos z) z :=
  Complex.hasDerivAt_sin z

theorem hasDerivAt_complexCos (z : ℂ) : HasDerivAt Complex.cos (-Complex.sin z) z :=
  Complex.hasDerivAt_cos z

/-- Euler's formula obtained by recombining the even and odd exponential terms. -/
theorem eulerFormula (z : ℂ) :
    Complex.exp (z * Complex.I) = Complex.cos z + Complex.I * Complex.sin z := by
  have he :
      HasSum (fun n : ℕ => (z * Complex.I) ^ (2 * n) / ((2 * n)! : ℂ))
        (Complex.cos z) := Complex.hasSum_cos' z
  have ho :
      HasSum (fun n : ℕ => (z * Complex.I) ^ (2 * n + 1) / ((2 * n + 1)! : ℂ))
        (Complex.I * Complex.sin z) := by
    convert (hasSum_complexSin z).mul_left Complex.I using 1
    funext n
    have h : Complex.I ^ (2 * n) = (-1 : ℂ) ^ n := by
      rw [pow_mul, Complex.I_sq]
    simp only [mul_pow, pow_succ Complex.I, h]
    ring
  exact (hasSum_complexExp (z * Complex.I)).unique (he.even_add_odd ho)

theorem eulerFormula_neg (z : ℂ) :
    Complex.exp (-z * Complex.I) = Complex.cos z - Complex.I * Complex.sin z := by
  rw [eulerFormula, Complex.cos_neg, Complex.sin_neg, mul_neg, ← sub_eq_add_neg]

theorem complexSin_eq_exp_sub (z : ℂ) :
    Complex.sin z = (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) /
      (2 * Complex.I) := by
  rw [eulerFormula, eulerFormula_neg]
  field_simp [Complex.I_ne_zero]
  ring

theorem complexCos_eq_exp_add (z : ℂ) :
    Complex.cos z = (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := by
  rw [eulerFormula, eulerFormula_neg]
  ring

theorem exp_pi_mul_I_eq_neg_one : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 :=
  Complex.exp_pi_mul_I

/-- The exponential at 2πi/n is an nth root of unity for positive n. -/
theorem exp_two_pi_I_div_pow (n : ℕ) (hn : n ≠ 0) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) ^ n = 1 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Complex.exp_nat_mul, mul_comm (n : ℂ), div_mul_cancel₀ _ hn',
    Complex.exp_two_pi_mul_I]

end Spivak.Calculus.Chapter27

end

section

/-!
# Spivak, Calculus, Chapter 27: two examples at the boundary of convergence

The geometric expansion of the reciprocal quadratic has radius exactly one.
The real smooth function built from the exponential behaves differently
when its argument approaches zero along the imaginary axis.
-/

namespace Spivak.Calculus.Chapter27

private theorem reciprocalQuadraticTerm (z : ℂ) (n : ℕ) :
    (-(z ^ 2)) ^ n = (-1) ^ n * z ^ (2 * n) := by
  rw [show -(z ^ 2) = (-1) * z ^ 2 by simp, mul_pow, pow_mul z 2 n]

theorem hasSum_reciprocalQuadraticSeries (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (-1) ^ n * z ^ (2 * n)) (1 / (1 + z ^ 2)) := by
  have h : ‖-(z ^ 2)‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  simpa only [reciprocalQuadraticTerm, sub_neg_eq_add, one_div] using
    (hasSum_geometric_of_norm_lt_one h)

theorem reciprocalQuadraticSeries_summable_iff (z : ℂ) :
    Summable (fun n : ℕ => (-1) ^ n * z ^ (2 * n)) ↔ ‖z‖ < 1 := by
  have h : (fun n : ℕ => (-1) ^ n * z ^ (2 * n)) = fun n => (-(z ^ 2)) ^ n :=
    funext fun n => (reciprocalQuadraticTerm z n).symm
  rw [h, summable_geometric_iff_norm_lt_one, norm_neg, norm_pow]
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (one_le_pow₀ hn)) h
  · intro h
    exact pow_lt_one₀ (norm_nonneg z) h (by decide)

theorem exp_neg_inv_sq_imaginary (y : ℝ) :
    Complex.exp (-1 / ((y : ℂ) * Complex.I) ^ 2) = (Real.exp (1 / y ^ 2) : ℂ) := by
  rw [mul_pow, Complex.I_sq, mul_neg_one, div_neg, neg_div, neg_neg]
  simp only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]

/-- Giving the real flat function's complex extension its real value at zero
does not make it continuous at zero. -/
theorem not_continuousAt_complexFlatExtension :
    ¬ ContinuousAt (fun z : ℂ => if z = 0 then 0 else Complex.exp (-1 / z ^ 2)) 0 := by
  intro hc
  obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let y := δ / 2
  have hy : 0 < y := half_pos hδ
  have hz : (y : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  have hb : dist ((y : ℂ) * Complex.I) 0 < δ := by
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hy, Complex.norm_I, mul_one]
    exact half_lt_self hδ
  specialize hcδ hb
  rw [if_neg hz, if_pos rfl, exp_neg_inv_sq_imaginary, dist_zero_right,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hcδ
  exact (not_lt_of_ge (Real.one_le_exp (by positivity))) hcδ

end Spivak.Calculus.Chapter27

end

section

open Complex Filter
open scoped BigOperators Nat Topology

namespace Spivak.Calculus.Chapter27.Exercises

/-- Exercise 1(i): the factorial denominator gives absolute convergence. -/
theorem summable_norm_one_add_I_pow_div_factorial :
    Summable (fun n : ℕ => ‖(1 + I) ^ (n + 1) / ((n + 1).factorial : ℂ)‖) :=
  (summable_nat_add_iff 1).2 (NormedSpace.norm_expSeries_div_summable (1 + I))

/-- Exercise 1(ii): the complex constant times a geometric sequence is absolutely summable. -/
theorem summable_norm_complex_constant_div_two_pow :
    Summable (fun n : ℕ => ‖(1 + 2 * I) / (2 : ℂ) ^ (n + 1)‖) := by
  have h : Summable (fun n : ℕ => (2⁻¹ : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  convert ((summable_nat_add_iff 1).2 h).mul_left ‖(1 + 2 * I : ℂ)‖ using 1
  ext n
  rw [norm_div, norm_pow, inv_pow, div_eq_mul_inv]
  norm_num

/-- Exercise 1(iii): the series with numerator `I ^ n` fails absolute convergence. -/
theorem not_summable_norm_I_pow_div_nat :
    ¬ Summable (fun n : ℕ => ‖I ^ (n + 1) / ((n + 1 : ℕ) : ℂ)‖) := by
  simpa only [norm_div, norm_pow, norm_I, one_pow, Complex.norm_natCast] using
    (mt (summable_nat_add_iff 1).mp Real.not_summable_one_div_natCast)

/-- Exercise 1(iv): a geometric series whose ratio lies strictly inside the unit disk. -/
theorem summable_norm_half_add_half_I_pow :
    Summable (fun n : ℕ => ‖(1 / 2 + 1 / 2 * I : ℂ) ^ (n + 1)‖) := by
  have h : ‖(1 / 2 + 1 / 2 * I : ℂ)‖ < 1 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    norm_num [div_re, div_im]
  simpa [norm_pow] using (summable_nat_add_iff 1).2
    (summable_geometric_of_lt_one (norm_nonneg _) h)

/-- Exercise 1(v): the imaginary part of the summand grows without bound. -/
theorem not_tendsto_logarithmic_complex_term_zero :
    ¬ Tendsto (fun n : ℕ =>
      Complex.ofReal (Real.log (n + 2) / (n + 2)) + I * Complex.ofReal (Real.log (n + 2)))
      atTop (𝓝 0) := by
  intro h
  have hi := Complex.continuous_im.continuousAt.tendsto.comp h
  have h0 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
      zero_mul, one_mul, zero_add, add_zero, zero_im] using hi
  have hinfty : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    by
      have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa only [Nat.cast_add, Nat.cast_ofNat] using (tendsto_add_atTop_iff_nat 2).2 hl
  exact not_tendsto_nhds_of_tendsto_atTop hinfty 0 h0

/-- Exercises 2(iii) and 5: the geometric series converges exactly in the open unit disk. -/
theorem summable_geometric_iff_norm_lt_one (z : ℂ) :
    Summable (fun n : ℕ => z ^ (n + 1)) ↔ ‖z‖ < 1 := by
  rw [summable_nat_add_iff 1]
  refine ⟨fun h => ?_, summable_geometric_of_norm_lt_one⟩
  by_contra! hz
  have ht := h.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  have he := (tendsto_order.1 ht).2 1 zero_lt_one
  obtain ⟨n, hn⟩ := he.exists
  exact (not_lt_of_ge (one_le_pow₀ hz)) (by simpa [norm_pow] using hn)

/-- Exercise 5: the power series with inverse-square coefficients converges absolutely on
the closed unit disk. -/
theorem summable_norm_pow_div_nat_sq (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ => ‖z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2‖) := by
  have h : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by decide))
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  simp only [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

/-- Exercise 5: the reciprocal-coefficient power series diverges at `z = 1`. -/
theorem not_summable_one_pow_div_nat :
    ¬ Summable (fun n : ℕ => (1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) := by
  intro h
  have hComplex : Summable (fun n : ℕ => ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
    simpa only [one_pow, ofReal_div, ofReal_one, ofReal_natCast] using h
  have hShift := Complex.summable_ofReal.1 hComplex
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hShift)

/-- Exercises 1(iii) and 5: ordinary partial sums converge on the closed unit disk,
apart from the point `1`, for the series with reciprocal coefficients. -/
theorem tendsto_reciprocal_power_partial_sums (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    ∃ l : ℂ, Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range n, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
      atTop (𝓝 l) := by
  have hm : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hBound (n : ℕ) : ‖∑ i ∈ Finset.range n, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
    simp_rw [pow_succ, ← Finset.sum_mul]
    rw [geom_sum_eq hz1, norm_mul, norm_div]
    calc
      ‖z ^ n - 1‖ / ‖z - 1‖ * ‖z‖ ≤ ‖z ^ n - 1‖ / ‖z - 1‖ :=
        mul_le_of_le_one_right (by positivity) hz
      _ ≤ 2 / ‖z - 1‖ := by
        apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        calc
          ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 := by
            rw [norm_pow, norm_one]
            linarith [pow_le_one₀ (norm_nonneg z) hz (n := n)]
  have hC := hm.cauchySeq_series_mul_of_tendsto_zero_of_bounded
    tendsto_one_div_add_atTop_nhds_zero_nat hBound
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨l, ?_⟩
  convert hl using 1
  ext n
  apply Finset.sum_congr rfl
  intro k _
  simp [Algebra.smul_def, mul_comm, div_eq_mul_inv]

/-- Exercise 6(a): the exponential takes addition to multiplication. -/
theorem exp_add_eq_mul (z w : ℂ) : exp (z + w) = exp z * exp w := Complex.exp_add z w

/-- Exercise 6(b): the complex sine addition law. -/
theorem sin_add_eq (z w : ℂ) :
    sin (z + w) = sin z * cos w + cos z * sin w := Complex.sin_add z w

/-- Exercise 6(b): the complex cosine addition law. -/
theorem cos_add_eq (z w : ℂ) :
    cos (z + w) = cos z * cos w - sin z * sin w := Complex.cos_add z w

/-- Exercise 7(a): each complex number on the unit circle has an imaginary exponential
parametrization. -/
theorem exists_exp_of_norm_eq_one (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ y : ℝ, exp ((y : ℂ) * I) = z := by
  exact ⟨arg z, by simpa [hz] using norm_mul_exp_arg_mul_I z⟩

/-- Exercise 7(b): the modulus of the exponential depends only on the real part. -/
theorem norm_exp_real_add_imag (x y : ℝ) :
    ‖exp ((x : ℂ) + (y : ℂ) * I)‖ = Real.exp x := by simp [norm_exp]

/-- Exercise 8(a): zero is the unique value outside the image of the complex exponential. -/
theorem exists_exp_eq_iff_ne_zero (w : ℂ) : (∃ z : ℂ, exp z = w) ↔ w ≠ 0 :=
  ⟨fun ⟨z, hz⟩ => hz ▸ exp_ne_zero z, fun hw => ⟨log w, exp_log hw⟩⟩

/-- Exercise 8(b): every complex number is a value of sine. -/
theorem sin_surjective : Function.Surjective Complex.sin := by
  intro w
  let a : ℂ := w * I
  let b : ℂ := (a ^ 2 + 1) ^ ((2 : ℂ)⁻¹)
  let u := a + b
  have hb : b ^ 2 = a ^ 2 + 1 :=
    Complex.cpow_nat_inv_pow (a ^ 2 + 1) (by decide : (2 : ℕ) ≠ 0)
  have hu : u ^ 2 - 2 * a * u = 1 := by
    dsimp [u]
    linear_combination hb
  have hu0 : u ≠ 0 := by
    intro he
    simp [he] at hu
  have hinv : u⁻¹ = u - 2 * a := by
    apply (inv_eq_of_mul_eq_one_right ?_)
    linear_combination hu
  refine ⟨log u / I, ?_⟩
  have h1 : log u / I * I = log u := div_mul_cancel₀ _ I_ne_zero
  have h2 : -(log u / I) * I = -(log u) := by rw [neg_mul, h1]
  rw [Complex.sin, h1, h2, Complex.exp_neg, Complex.exp_log hu0, hinv]
  dsimp [a]
  linear_combination -w * Complex.I_sq

/-- Exercise 10(a): complex differentiation agrees with componentwise differentiation
of the restriction to the real line. -/
theorem deriv_eq_restriction_derivs {f : ℂ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℂ f (x : ℂ)) :
    deriv f (x : ℂ) =
      (↑(deriv (fun y : ℝ => (f y).re) x) : ℂ) +
        (↑(deriv (fun y : ℝ => (f y).im) x) : ℂ) * I := by
  have hre := hf.hasDerivAt.real_of_complex.deriv
  have him := (imCLM.hasFDerivAt.comp x
    hf.hasDerivAt.comp_ofReal.hasFDerivAt).hasDerivAt.deriv
  rw [hre]
  have him' : deriv (fun y : ℝ => (f y).im) x = (deriv f (x : ℂ)).im := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using him
  rw [him']
  exact (re_add_im _).symm

/-- Exercises 11(a,b): every nonzero value has exactly the logarithms obtained by adding
an integral multiple of the exponential's period to the principal logarithm. -/
theorem exp_eq_iff_eq_log_add_integer_period {z w : ℂ} (hw : w ≠ 0) :
    exp z = w ↔ ∃ k : ℤ, z = log w + k * (2 * Real.pi * I) := by
  rw [← Complex.exp_eq_exp_iff_exists_int, exp_log hw]

/-- Exercise 11(a): the complex exponential has two distinct inputs with value `1`. -/
theorem exp_not_injective : ¬ Function.Injective exp := by
  intro h
  have he : exp (2 * Real.pi * I) = exp 0 :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by simp⟩
  have him := congrArg Complex.im (h he)
  simp [Real.pi_ne_zero] at him

/-- Exercise 11(c): the exponential has no continuous right inverse even on the unit circle. -/
theorem no_continuous_log_on_unit_circle :
    ¬ ∃ f : Metric.sphere (0 : ℂ) 1 → ℂ, Continuous f ∧
      ∀ z, exp (f z) = (z : ℂ) := by
  rintro ⟨f, hf, hExp⟩
  let p : ℝ := 2 * Real.pi
  have hp : p ≠ 0 := by dsimp [p]; positivity
  let e (x : ℝ) : Metric.sphere (0 : ℂ) 1 :=
    ⟨exp ((x : ℂ) * I), by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp_ofReal_mul_I]⟩
  have he : Continuous e :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).subtype_mk _
  let g (x : ℝ) := ((f (e x)).im - x) / p
  have hg : Continuous g :=
    ((Complex.continuous_im.comp (hf.comp he)).sub continuous_id).div_const p
  have hInt (x : ℝ) : ∃ n : ℤ, g x = n := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hExp (e x))
    refine ⟨n, (div_eq_iff hp).2 ?_⟩
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_mul, add_zero, Complex.intCast_re,
      Complex.intCast_im, zero_add] at him
    have hRe : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp [Complex.mul_re]
    rw [hRe] at him
    change (f (e x)).im - x = (n : ℝ) * p
    linarith [show p = 2 * Real.pi from rfl]
  have hPeriod : e p = e 0 := by
    apply Subtype.ext
    change exp ((p : ℂ) * I) = exp ((↑(0 : ℝ) : ℂ) * I)
    simp [p, Complex.exp_two_pi_mul_I]
  have hEnds : g p = g 0 - 1 := by
    dsimp only [g]
    rw [hPeriod, sub_zero, sub_div, div_self hp]
  have hMid : g 0 - 1 / 2 ∈ Set.range g :=
    intermediate_value_univ p 0 hg ⟨by rw [hEnds]; linarith, by linarith⟩
  obtain ⟨x, hx⟩ := hMid
  obtain ⟨k, hk⟩ := hInt 0
  obtain ⟨m, hm⟩ := hInt x
  have hCast : ((2 * (k - m) : ℤ) : ℝ) = 1 := by
    push_cast
    linarith
  have hNat : 2 * (k - m) = 1 := by exact_mod_cast hCast
  omega

/-- The values obtained by exponentiating a multiple of a logarithm of `a`. -/
def powerValues (a b : ℂ) : Set ℂ := {w | ∃ z : ℂ, exp z = a ∧ exp (b * z) = w}

/-- Exercise 11(d): for a nonzero base and integer exponent the set is a singleton. -/
theorem powerValues_int (a : ℂ) (ha : a ≠ 0) (m : ℤ) :
    powerValues a m = {a ^ m} := by
  ext w
  constructor
  · rintro ⟨z, hz, hw⟩
    rw [Complex.exp_int_mul, hz] at hw
    exact hw.symm
  · intro hw
    rw [Set.mem_singleton_iff] at hw
    exact ⟨log a, exp_log ha, by rw [Complex.exp_int_mul, exp_log ha, hw]⟩

/-- Exercise 11(i): any value of the single power also occurs when taking the
two successive powers. -/
theorem powerValues_mul_subset_nested (a b c : ℂ) :
    powerValues a (b * c) ⊆ ⋃ z ∈ powerValues a b, powerValues z c := by
  rintro w ⟨l, hl, hw⟩
  refine Set.mem_iUnion.2 ⟨exp (b * l), Set.mem_iUnion.2 ⟨⟨l, hl, rfl⟩, ?_⟩⟩
  exact ⟨b * l, rfl, by rw [← hw]; congr 1; ring⟩

/-- Exercise 12(b): partial fractions over the complex numbers. -/
theorem arctan_integrand_partial_fractions (x : ℝ) :
    1 / (1 + (x : ℂ) ^ 2) =
      (1 / (2 * I)) * (1 / ((x : ℂ) - I) - 1 / ((x : ℂ) + I)) := by
  have hm : (x : ℂ) - I ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im h
    simp at hIm
  have hp : (x : ℂ) + I ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im h
    simp at hIm
  have hfac : ((x : ℂ) - I) * ((x : ℂ) + I) = 1 + (x : ℂ) ^ 2 := by
    linear_combination -Complex.I_sq
  have hq : (1 + (x : ℂ) ^ 2) ≠ 0 := hfac ▸ mul_ne_zero hm hp
  field_simp [hm, hp, hq, Complex.I_ne_zero]
  linear_combination -2 * I * Complex.I_sq

end Spivak.Calculus.Chapter27.Exercises

end

section

open Filter
open scoped Topology

namespace Spivak.Calculus.Chapter27.Exercises

/-- Exercise 14(a), geometric-series form. The summation starts at one. -/
theorem exponential_sum_geometric (n : ℕ) (x : ℝ)
    (hx : Complex.exp ((x : ℂ) * Complex.I) ≠ 1) :
    (∑ k ∈ Finset.range n, Complex.exp (((k + 1 : ℕ) : ℂ) * x * Complex.I)) =
      Complex.exp ((x : ℂ) * Complex.I) *
        ((1 - Complex.exp ((n : ℂ) * x * Complex.I)) /
          (1 - Complex.exp ((x : ℂ) * Complex.I))) := by
  simp only [mul_assoc, Complex.exp_nat_mul, pow_succ', ← Finset.mul_sum]
  congr 1
  rw [geom_sum_eq hx, ← neg_div_neg_eq]
  simp

private theorem exp_two_mul_I_sub_one (t : ℂ) :
    Complex.exp (2 * t * Complex.I) - 1 =
      Complex.exp (t * Complex.I) * (2 * Complex.I * Complex.sin t) := by
  have ht : Complex.exp (t * Complex.I) * Complex.exp (-(t * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have he : Complex.exp (2 * t * Complex.I) =
      Complex.exp (t * Complex.I) * Complex.exp (t * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hs : 2 * Complex.I * Complex.sin t =
      Complex.exp (t * Complex.I) - Complex.exp (-(t * Complex.I)) := by
    rw [show 2 * Complex.I * Complex.sin t = (2 * Complex.sin t) * Complex.I by ring,
      Complex.two_sin, mul_assoc, Complex.I_mul_I,
      show -t * Complex.I = -(t * Complex.I) by ring]
    ring
  rw [hs, mul_sub, ht, he]

/-- Exercise 14(a), the sine form of the finite exponential sum. -/
theorem exponential_sum_sine (n : ℕ) (x : ℝ)
    (hx : Real.sin (x / 2) ≠ 0) :
    (∑ k ∈ Finset.range n, Complex.exp (((k + 1 : ℕ) : ℂ) * x * Complex.I)) =
      (Real.sin (n * x / 2) / Real.sin (x / 2) : ℝ) *
        Complex.exp (((n : ℂ) + 1) * x / 2 * Complex.I) := by
  let t : ℂ := (x : ℂ) / 2
  have ht : Complex.sin t ≠ 0 := by
    rw [show t = ((x / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
    exact_mod_cast hx
  have h₁ : Complex.exp ((x : ℂ) * Complex.I) - 1 =
      Complex.exp (t * Complex.I) * (2 * Complex.I * Complex.sin t) := by
    convert exp_two_mul_I_sub_one t using 3; dsimp [t]; ring
  have h₂ : Complex.exp ((n : ℂ) * x * Complex.I) - 1 =
      Complex.exp ((n : ℂ) * t * Complex.I) *
        (2 * Complex.I * Complex.sin ((n : ℂ) * t)) := by
    convert exp_two_mul_I_sub_one ((n : ℂ) * t) using 3; dsimp [t]; ring
  have hq : Complex.exp ((x : ℂ) * Complex.I) ≠ 1 := by
    apply sub_ne_zero.mp
    rw [h₁]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by simp [Complex.I_ne_zero]) ht)
  rw [exponential_sum_geometric n x hq, ← neg_div_neg_eq]
  simp only [neg_sub]
  rw [h₁, h₂]
  push_cast
  have hxt : (x : ℂ) * Complex.I = t * Complex.I + t * Complex.I := by dsimp [t]; ring
  have hphase : ((n : ℂ) + 1) * x / 2 * Complex.I =
      (n : ℂ) * t * Complex.I + t * Complex.I := by dsimp [t]; ring
  rw [hxt, hphase, Complex.exp_add, Complex.exp_add]
  have hs : (n : ℂ) * x / 2 = (n : ℂ) * t := by dsimp [t]; ring
  rw [hs]
  change _ = Complex.sin ((n : ℂ) * t) / Complex.sin t * _
  field_simp [ht, Complex.exp_ne_zero, Complex.I_ne_zero]

/-- Exercise 14(b), the corresponding cosine and sine sums. -/
theorem cosine_and_sine_sums (n : ℕ) (x : ℝ)
    (hx : Real.sin (x / 2) ≠ 0) :
    (∑ k ∈ Finset.range n, Real.cos ((k + 1 : ℕ) * x)) =
      Real.sin (n * x / 2) / Real.sin (x / 2) * Real.cos ((n + 1) * x / 2) ∧
    (∑ k ∈ Finset.range n, Real.sin ((k + 1 : ℕ) * x)) =
      Real.sin (n * x / 2) / Real.sin (x / 2) * Real.sin ((n + 1) * x / 2) := by
  have h := exponential_sum_sine n x hx
  have hterm (k : ℕ) :
      Complex.exp (((k + 1 : ℕ) : ℂ) * x * Complex.I) =
        (Real.cos ((k + 1 : ℕ) * x) : ℂ) + (Real.sin ((k + 1 : ℕ) * x) : ℂ) * Complex.I := by
    push_cast
    exact Complex.exp_mul_I _
  have hphase :
      Complex.exp (((n : ℂ) + 1) * x / 2 * Complex.I) =
        (Real.cos ((n + 1) * x / 2) : ℂ) + (Real.sin ((n + 1) * x / 2) : ℂ) * Complex.I := by
    push_cast
    exact Complex.exp_mul_I _
  simp only [hterm, hphase] at h
  constructor
  · simpa only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, sub_zero, zero_sub, neg_zero, add_zero] using congrArg Complex.re h
  · simpa only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add] using congrArg Complex.im h

/-- Exercise 15(a), with the first ratio at index one. -/
theorem fibonacci_ratio_recurrence (n : ℕ) :
    (Nat.fib (n + 2) : ℝ) / Nat.fib (n + 1) =
      1 + 1 / ((Nat.fib (n + 1) : ℝ) / Nat.fib n) := by
  have hnext : (Nat.fib (n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos n)).ne'
  rw [Nat.fib_add_two, Nat.cast_add, one_div, inv_div, add_div, div_self hnext, add_comm]

/-- Exercise 15(b), the limit of consecutive Fibonacci ratios. -/
theorem fibonacci_ratio_limit :
    Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / Nat.fib n)
      atTop (𝓝 ((1 + Real.sqrt 5) / 2)) :=
  tendsto_fib_succ_div_fib_atTop

/-- Exercise 15(b), the fixed-point relation for the limit of the ratios. -/
theorem fibonacci_ratio_limit_fixed_point :
    Real.goldenRatio = 1 + 1 / Real.goldenRatio := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  calc
    Real.goldenRatio = (Real.goldenRatio + 1) / Real.goldenRatio :=
      (eq_div_iff hφ).2 (by simpa only [pow_two] using Real.goldenRatio_sq)
    _ = 1 + 1 / Real.goldenRatio := by rw [add_div, div_self hφ]

private theorem fibonacci_series_ratio (z : ℂ) (hz : z ≠ 0) :
    Tendsto (fun n : ℕ ↦
      ‖(Nat.fib (n + 1) : ℂ) * z ^ (n + 1)‖ / ‖(Nat.fib n : ℂ) * z ^ n‖)
      atTop (𝓝 (Real.goldenRatio * ‖z‖)) := by
  apply (fibonacci_ratio_limit.mul_const ‖z‖).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hzNorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hpow : ‖z‖ ^ n ≠ 0 := pow_ne_zero _ hzNorm
  simp only [norm_mul, norm_pow, Complex.norm_natCast, pow_succ]
  rw [mul_comm (‖z‖ ^ n) ‖z‖, ← mul_assoc, mul_div_mul_right _ _ hpow, mul_div_right_comm]

/-- Exercise 15(c), convergence on the open Fibonacci disk. -/
theorem fibonacci_series_summable (z : ℂ) (hz : ‖z‖ < 2 / (1 + Real.sqrt 5)) :
    Summable (fun n : ℕ ↦ (Nat.fib n : ℂ) * z ^ n) := by
  by_cases hzZero : z = 0
  · subst z
    have hzero (n : ℕ) : (Nat.fib n : ℂ) * 0 ^ n = 0 := by
      cases n <;> simp
    exact (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℂ))).congr (fun n ↦ (hzero n).symm)
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hbound : Real.goldenRatio * ‖z‖ < 1 := by
    have hr : ‖z‖ < 1 / Real.goldenRatio := by
      simpa only [Real.goldenRatio, div_div_eq_mul_div, one_mul] using hz
    rw [lt_div_iff₀ hφ, mul_comm] at hr
    exact hr
  refine summable_of_ratio_test_tendsto_lt_one
    (f := fun n : ℕ ↦ (Nat.fib n : ℂ) * z ^ n) hbound ?_ (fibonacci_series_ratio z hzZero)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact mul_ne_zero (by exact_mod_cast (Nat.fib_pos.mpr hn).ne') (pow_ne_zero _ hzZero)

/-- Exercise 15(c), divergence outside the closed Fibonacci disk. -/
theorem fibonacci_series_not_summable (z : ℂ) (hz : 2 / (1 + Real.sqrt 5) < ‖z‖) :
    ¬ Summable (fun n : ℕ ↦ (Nat.fib n : ℂ) * z ^ n) := by
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hr : 1 / Real.goldenRatio < ‖z‖ := by
    simpa only [Real.goldenRatio, div_div_eq_mul_div, one_mul] using hz
  have hzZero : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((by positivity : 0 < 1 / Real.goldenRatio).trans hr))
  rw [div_lt_iff₀ hφ, mul_comm] at hr
  exact not_summable_of_ratio_test_tendsto_gt_one hr (fibonacci_series_ratio z hzZero)

/-- Exercise 16, the formal generating-function identity. -/
theorem bernoulli_generating_function :
    bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
  bernoulliPowerSeries_mul_exp_sub_one ℚ

/-- Exercise 16(a), the first Bernoulli numbers and vanishing of the odd ones. -/
theorem bernoulli_initial_and_odd :
    bernoulli 0 = 1 ∧ bernoulli 1 = -1 / 2 ∧
      ∀ n : ℕ, Odd n → 1 < n → bernoulli n = 0 :=
  ⟨bernoulli_zero, bernoulli_one, fun _ ↦ bernoulli_eq_zero_of_odd⟩

/-- Exercise 16(b), the recurrence that determines the Bernoulli numbers. -/
theorem bernoulli_recurrence (n : ℕ) (hn : 1 < n) :
    (∑ i ∈ Finset.range n, (n.choose i : ℚ) * bernoulli i) = 0 := by
  rw [sum_bernoulli, if_neg (ne_of_gt hn)]

/-- Exercise 16(b), two sample even Bernoulli numbers. -/
theorem bernoulli_two_and_four : bernoulli 2 = 1 / 6 ∧ bernoulli 4 = -(1 / 30) := by
  constructor
  · simpa only [one_div] using bernoulli_two
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    norm_num

/-- Exercise 16(d), the tangent in terms of two cotangents away from their poles. -/
theorem tangent_eq_cotangent_sub (z : ℂ) (hs : Complex.sin z ≠ 0) (hc : Complex.cos z ≠ 0) :
    Complex.tan z = Complex.cot z - 2 * Complex.cot (2 * z) := by
  rw [Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
    Complex.sin_two_mul, Complex.cos_two_mul']
  field_simp [hs, hc]
  ring

/-- Exercise 17(d), Faulhaber's formula in the Bernoulli polynomial form. -/
theorem sum_powers_bernoulli (n p : ℕ) :
    (p + 1 : ℚ) * (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ p) =
      (Polynomial.bernoulli (p + 1)).eval (n + 1 : ℚ) - bernoulli (p + 1) := by
  simpa only [Nat.cast_add, Nat.cast_one, Polynomial.bernoulli_eval_zero] using
    Polynomial.sum_range_pow_eq_bernoulli_sub (n + 1) p

/-- Exercise 17(d), the sum from one through `n` as a finite Bernoulli expansion. -/
theorem sum_powers_faulhaber (n p : ℕ) :
    (∑ k ∈ Finset.Ico 1 (n + 1), (k : ℚ) ^ p) =
      ∑ i ∈ Finset.range (p + 1),
        bernoulli' i * (p + 1).choose i * (n : ℚ) ^ (p + 1 - i) / (p + 1) :=
  sum_Ico_pow n p

/-- Exercise 18(a), the endpoint values of a Bernoulli polynomial. -/
theorem bernoulli_polynomial_endpoints (n : ℕ) (hn : 1 < n) :
    (Polynomial.bernoulli n).eval 0 = bernoulli n ∧
      (Polynomial.bernoulli n).eval 1 = bernoulli n := by
  exact ⟨Polynomial.bernoulli_eval_zero n, by
    rw [Polynomial.bernoulli_eval_one, bernoulli_eq_bernoulli'_of_ne_one (ne_of_gt hn)]⟩

/-- Exercise 18(a), the derivative identity for Bernoulli polynomials. -/
theorem bernoulli_polynomial_derivative (n : ℕ) :
    Polynomial.derivative (Polynomial.bernoulli n) =
      n * Polynomial.bernoulli (n - 1) :=
  Polynomial.derivative_bernoulli n

/-- Exercise 18(a), reflection of the Bernoulli polynomial. -/
theorem bernoulli_polynomial_reflection (n : ℕ) (x : ℚ) :
    (Polynomial.bernoulli n).eval (1 - x) =
      (-1) ^ n * (Polynomial.bernoulli n).eval x :=
  Polynomial.bernoulli_eval_one_sub n x

/-- The asymptotic Stirling formula discussed following Exercise 19. -/
theorem factorial_stirling_asymptotic :
    Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (n.factorial : ℝ))
      (fun n : ℕ ↦ Real.sqrt (2 * n * Real.pi) * (n / Real.exp 1) ^ n) :=
  Stirling.factorial_isEquivalent_stirling

/-- Exercise 19(g), the lower Stirling bound in the equivalent square-root form. -/
theorem factorial_stirling_lower (n : ℕ) :
    Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n ≤ (n.factorial : ℝ) :=
  Stirling.le_factorial_stirling n

end Spivak.Calculus.Chapter27.Exercises

end
