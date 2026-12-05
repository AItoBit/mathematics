import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.LeftRight
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Polynomial.Factorization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Spivak, Calculus, Chapter 26: Complex Functions

Complex limits and differentiability, continuous root selections, and
the minimum-modulus proof of the fundamental theorem of algebra.
-/

section

open Filter Set Complex
open scoped ComplexConjugate Topology

namespace Spivak.Calculus.Chapter26

/-- The epsilon–delta characterization uses a punctured neighborhood. -/
theorem complex_limit_iff_epsilon_delta (f : ℂ → ℂ) (a L : ℂ) :
    Tendsto f (𝓝[≠] a) (𝓝 L) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, 0 < ‖z - a‖ → ‖z - a‖ < δ → ‖f z - L‖ < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hh⟩ := h ε hε
    refine ⟨δ, hδ, fun z hz hzδ => ?_⟩
    rw [norm_pos_iff, sub_ne_zero] at hz
    exact hh (by simpa using hz) (by simpa [dist_eq_norm] using hzδ)
  · intro h ε hε
    obtain ⟨δ, hδ, hh⟩ := h ε hε
    refine ⟨δ, hδ, fun z hz hzδ => ?_⟩
    have hne : z ≠ a := by simpa using hz
    exact hh z (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by simpa [dist_eq_norm] using hzδ)

/-- Theorem 1: convergence of a complex-valued function is equivalent to
convergence of its real and imaginary parts. The filter can be punctured. -/
theorem complex_limit_iff_coordinates {α : Type*} {f : α → ℂ} {l : Filter α} {L : ℂ} :
    Tendsto f l (𝓝 L) ↔
      Tendsto (fun x => (f x).re) l (𝓝 L.re) ∧
      Tendsto (fun x => (f x).im) l (𝓝 L.im) := by
  constructor
  · intro h
    exact ⟨(Complex.continuous_re.tendsto L).comp h, (Complex.continuous_im.tendsto L).comp h⟩
  · rintro ⟨hr, hi⟩
    have hc := (Complex.continuous_ofReal.tendsto L.re).comp hr
    have hd := (Complex.continuous_ofReal.tendsto L.im).comp hi
    simpa only [Function.comp_apply, re_add_im] using hc.add (hd.mul_const I)

/-- The Cartesian statement of Theorem 1 at a puncture, with prescribed coordinate limits. -/
theorem punctured_complex_limit_iff (u v : ℂ → ℝ) (a : ℂ) (α β : ℝ) :
    Tendsto (fun z => (u z : ℂ) + (v z : ℂ) * I) (𝓝[≠] a) (𝓝 ((α : ℂ) + (β : ℂ) * I)) ↔
      Tendsto u (𝓝[≠] a) (𝓝 α) ∧ Tendsto v (𝓝[≠] a) (𝓝 β) := by
  rw [complex_limit_iff_coordinates]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- The coordinate limit criterion also characterizes continuity at a point. -/
theorem complex_continuousAt_iff_coordinates {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (a : X) :
    ContinuousAt f a ↔ ContinuousAt (fun x => (f x).re) a ∧ ContinuousAt (fun x => (f x).im) a :=
  complex_limit_iff_coordinates

/-- Complex conjugation is continuous. -/
theorem complex_conjugation_continuous : Continuous (conj : ℂ → ℂ) :=
  Complex.continuous_conj

/-- Modulus is continuous. -/
theorem complex_modulus_continuous : Continuous (fun z : ℂ => ‖z‖) := continuous_norm

/-- Evaluation of complex polynomial functions is continuous. -/
theorem complex_polynomial_continuous (p : Polynomial ℂ) : Continuous p.eval := by
  exact continuous_iff_continuousAt.mpr fun z => (p.hasDerivAt z).continuousAt

/-- The explicit real and imaginary example from the continuity discussion. -/
theorem mixed_coordinate_function_continuous :
    Continuous (fun z : ℂ => ((Real.exp z.im * Real.sin z.re : ℝ) : ℂ) +
      ((z.re ^ 3 * Real.cos z.im : ℝ) : ℂ) * I) :=
  (Complex.continuous_ofReal.comp
    ((Real.continuous_exp.comp Complex.continuous_im).mul
      (Real.continuous_sin.comp Complex.continuous_re))).add
    ((Complex.continuous_ofReal.comp ((Complex.continuous_re.pow 3).mul
      (Real.continuous_cos.comp Complex.continuous_im))).mul continuous_const)

/-- The closed rectangle in the complex plane with the given real and imaginary bounds. -/
def closedRectangle (a b c d : ℝ) : Set ℂ := Icc a b ×ℂ Icc c d

/-- A closed complex rectangle is compact by the Cartesian homeomorphism. -/
theorem closedRectangle_compact (a b c d : ℝ) : IsCompact (closedRectangle a b c d) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- Exercise 5(a): an infinite subset of a closed rectangle has an accumulation point there. -/
theorem complex_bolzano_weierstrass {A : Set ℂ} {a b c d : ℝ}
    (hA : A.Infinite) (hsub : A ⊆ closedRectangle a b c d) :
    ∃ z ∈ closedRectangle a b c d, AccPt z (𝓟 A) :=
  hA.exists_accPt_of_subset_isCompact (closedRectangle_compact a b c d) hsub

/-- Exercise 5(b): continuous complex-valued functions on the rectangle are bounded. -/
theorem continuous_on_rectangle_norm_bounded {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (closedRectangle a b c d)) :
    ∃ M : ℝ, ∀ z ∈ closedRectangle a b c d, ‖f z‖ ≤ M :=
  (closedRectangle_compact a b c d).exists_bound_of_continuousOn hf

/-- Exercise 5(c): a continuous real-valued function on a nonempty rectangle attains both extrema. -/
theorem continuous_real_on_rectangle_extrema {f : ℂ → ℝ} {a b c d : ℝ}
    (hs : (closedRectangle a b c d).Nonempty) (hf : ContinuousOn f (closedRectangle a b c d)) :
    (∃ z ∈ closedRectangle a b c d, ∀ w ∈ closedRectangle a b c d, f z ≤ f w) ∧
      (∃ z ∈ closedRectangle a b c d, ∀ w ∈ closedRectangle a b c d, f w ≤ f z) :=
  ⟨(closedRectangle_compact a b c d).exists_isMinOn hs hf,
    (closedRectangle_compact a b c d).exists_isMaxOn hs hf⟩

/-- A continuous complex function on a nonempty rectangle attains its minimum and maximum modulus. -/
theorem continuous_on_rectangle_modulus_extrema {f : ℂ → ℂ} {a b c d : ℝ}
    (hs : (closedRectangle a b c d).Nonempty) (hf : ContinuousOn f (closedRectangle a b c d)) :
    (∃ z ∈ closedRectangle a b c d, ∀ w ∈ closedRectangle a b c d, ‖f z‖ ≤ ‖f w‖) ∧
      (∃ z ∈ closedRectangle a b c d, ∀ w ∈ closedRectangle a b c d, ‖f w‖ ≤ ‖f z‖) :=
  continuous_real_on_rectangle_extrema hs hf.norm

end Spivak.Calculus.Chapter26

end

section

open Complex Set Filter
open scoped Topology

namespace Spivak.Calculus.Chapter26

/-- The chapter's choice of argument takes values in `[0, 2π)`. -/
noncomputable def argumentFromZero (z : ℂ) : ℝ :=
  if z.arg < 0 then z.arg + 2 * Real.pi else z.arg

/-- The argument in the chapter's range. -/
theorem argumentFromZero_mem_Ico (z : ℂ) : argumentFromZero z ∈ Ico 0 (2 * Real.pi) := by
  have hz := Complex.arg_mem_Ioc z
  unfold argumentFromZero
  split_ifs with hn
  · exact ⟨by linarith [hz.1, Real.pi_pos], by linarith⟩
  · exact ⟨le_of_not_gt hn, by linarith [hz.2, Real.pi_pos]⟩

private theorem argumentFromZero_exp (z : ℂ) :
    Complex.exp ((argumentFromZero z : ℂ) * I) = Complex.exp ((z.arg : ℂ) * I) := by
  unfold argumentFromZero
  split_ifs with h
  · rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    push_cast
    ring
  · rfl

/-- The argument reconstructs the original complex number from its modulus. -/
theorem argumentFromZero_polar (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((argumentFromZero z : ℂ) * I) = z := by
  rw [argumentFromZero_exp, norm_mul_exp_arg_mul_I]

/-- The argument is unique within the chapter's half-open range, for a nonzero input. -/
theorem argumentFromZero_unique {z : ℂ} (hz : z ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * Real.pi))
    (h : (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * I) = z) :
    θ = argumentFromZero z := by
  have he := h.trans (argumentFromZero_polar z).symm
  rw [mul_right_inj' (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),
    Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨k, hk⟩ := he
  have hs := congrArg Complex.im hk
  simp [Complex.add_im, Complex.mul_im, Complex.mul_re] at hs
  have ha := argumentFromZero_mem_Ico z
  have hz₀ : k = 0 := by
    rcases lt_trichotomy k 0 with hneg | heq | hpos
    · have hh : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2 * Real.pi by positivity)
      nlinarith [ha.2, hθ.1]
    · exact heq
    · have hh : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2 * Real.pi by positivity)
      nlinarith [ha.1, hθ.2]
  simpa [hz₀] using hs

/-- The square-root selection obtained by halving the chapter's argument. -/
noncomputable def squareRootFromZero (z : ℂ) : ℂ :=
  (Real.sqrt ‖z‖ : ℂ) * Complex.exp (((argumentFromZero z / 2 : ℝ) : ℂ) * I)

/-- This branch is a square root at every complex number. -/
theorem squareRootFromZero_sq (z : ℂ) : squareRootFromZero z ^ 2 = z := by
  rw [squareRootFromZero, mul_pow, ← ofReal_pow, Real.sq_sqrt (norm_nonneg _),
    ← Complex.exp_nat_mul]
  convert argumentFromZero_polar z using 3
  push_cast
  ring

/-- The chapter's branch of argument is discontinuous on the positive real axis. -/
theorem argumentFromZero_not_continuousAt_positive {r : ℝ} (hr : 0 < r) :
    ¬ ContinuousAt argumentFromZero (r : ℂ) := by
  let γ := fun t : ℝ => (r : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * I)
  have hg : Continuous γ :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_neg).mul continuous_const))
  have ht : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (r : ℂ)) := by
    simpa [γ] using (hg.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hp : Tendsto (argumentFromZero ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
    have hc : Continuous (fun t : ℝ => 2 * Real.pi - t) := continuous_const.sub continuous_id
    have hconst : Tendsto (fun t : ℝ => 2 * Real.pi - t) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
      simpa using (hc.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    apply hconst.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0),
      nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with t hpos htπ
    have he : (γ t).arg = -t := by
      change ((r : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * I)).arg = -t
      rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
      rw [toIocMod_eq_self]
      exact ⟨by linarith [mem_Iio.mp htπ], by linarith [mem_Ioi.mp hpos, Real.pi_pos]⟩
    simp [Function.comp_apply, argumentFromZero, he, mem_Ioi.mp hpos, sub_eq_add_neg, add_comm]
  intro h
  have h₀ : argumentFromZero (r : ℂ) = 0 := by simp [argumentFromZero, arg_ofReal_of_nonneg hr.le]
  have he := tendsto_nhds_unique hp (h.tendsto.comp ht)
  rw [h₀] at he
  linarith [Real.pi_pos]

end Spivak.Calculus.Chapter26

end

section

open Set
open scoped Topology

namespace Spivak.Calculus.Chapter26

/-- No continuous function selecting an `n`-th root can be defined on
the entire unit circle when `1 < n`. The ratio along the lifted circle is
constant because it is continuous and its values lie among the finitely
many roots of unity. -/
theorem no_continuous_nth_root_on_unit_circle {n : ℕ} (hn : 1 < n) :
    ¬ ∃ f : ℂ → ℂ, ContinuousOn f {z : ℂ | ‖z‖ = 1} ∧
      ∀ z : ℂ, ‖z‖ = 1 → f z ^ n = z := by
  rintro ⟨f, hf, hs⟩
  have hn0 : 0 < n := by omega
  let β : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  let g : ℝ → ℂ := fun t => f (β t ^ n) / β t
  have hβ : Continuous β := by
    unfold β
    exact Complex.continuous_exp.comp (by fun_prop)
  have hβ₀ (t : ℝ) : β t ≠ 0 := Complex.exp_ne_zero _
  have hβnorm (t : ℝ) : ‖β t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hβpowNorm (t : ℝ) : ‖β t ^ n‖ = 1 := by rw [norm_pow, hβnorm, one_pow]
  have hg : Continuous g := by
    have hc : Continuous (fun t => f (β t ^ n)) :=
      hf.comp_continuous (hβ.pow n) hβpowNorm
    exact hc.div hβ hβ₀
  have hpow (t : ℝ) : g t ^ n = 1 := by
    change (f (β t ^ n) / β t) ^ n = 1
    rw [div_pow, hs _ (hβpowNorm t), div_self (pow_ne_zero _ (hβ₀ t))]
  have hfin : (range g).Finite := by
    apply (Polynomial.finite_setOf_isRoot
      (Polynomial.X_pow_sub_C_ne_zero hn0 (1 : ℂ))).subset
    rintro _ ⟨t, rfl⟩
    simp [Polynomial.IsRoot.def, hpow t]
  have hsub : (range g).Subsingleton :=
    Set.not_nontrivial_iff.mp (fun ht => (isPreconnected_range hg).infinite_of_nontrivial ht hfin)
  have h01 : g 0 = g 1 := hsub (mem_range_self 0) (mem_range_self 1)
  have he₀ : β 0 = 1 := by simp [β]
  have he₁ : β 1 = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by
    dsimp [β]
    push_cast
    congr 1
    ring
  have hprim : IsPrimitiveRoot (β 1) n := by rw [he₁]; exact Complex.isPrimitiveRoot_exp n hn0.ne'
  have hf₁ : f 1 ≠ 0 := by
    intro h
    simpa [h, zero_pow hn0.ne'] using hs 1 (by simp)
  change f (β 0 ^ n) / β 0 = f (β 1 ^ n) / β 1 at h01
  rw [he₀, one_pow, div_one, hprim.pow_eq_one] at h01
  have hmul := (eq_div_iff (hβ₀ 1)).mp h01
  exact hprim.ne_one hn (mul_left_cancel₀ hf₁ (hmul.trans (mul_one _).symm))

/-- Even on the unit circle there is no globally continuous square-root selection. -/
theorem no_continuous_square_root_on_unit_circle :
    ¬ ∃ f : ℂ → ℂ, ContinuousOn f {z : ℂ | ‖z‖ = 1} ∧
      ∀ z : ℂ, ‖z‖ = 1 → f z ^ 2 = z :=
  no_continuous_nth_root_on_unit_circle (by decide)

/-- A continuous square-root selection on the whole plane would restrict to
a continuous selection on the unit circle. -/
theorem no_continuous_square_root :
    ¬ ∃ f : ℂ → ℂ, Continuous f ∧ ∀ z : ℂ, f z ^ 2 = z := by
  rintro ⟨f, hf, hs⟩
  exact no_continuous_square_root_on_unit_circle
    ⟨f, hf.continuousOn, fun z _ => hs z⟩

/-- A continuous choice of argument on the entire unit circle would give
a continuous square-root selection by halving that argument. -/
theorem no_continuous_argument_on_unit_circle :
    ¬ ∃ arg : ℂ → ℝ, ContinuousOn arg {z : ℂ | ‖z‖ = 1} ∧
      ∀ z : ℂ, ‖z‖ = 1 → Complex.exp ((arg z : ℂ) * Complex.I) = z := by
  rintro ⟨arg, hc, ha⟩
  let g : ℝ → ℂ := fun t => Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)
  have hg : Continuous g := by
    unfold g
    exact Complex.continuous_exp.comp (by fun_prop)
  refine no_continuous_square_root_on_unit_circle
    ⟨g ∘ arg, hg.comp_continuousOn hc, fun z hz => ?_⟩
  change Complex.exp (((arg z / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = z
  rw [← Complex.exp_nat_mul]
  convert ha z hz using 2
  push_cast
  ring

end Spivak.Calculus.Chapter26

end

section

open Filter Complex
open scoped Topology ComplexConjugate

namespace Spivak.Calculus.Chapter26

/-- The chapter's difference-quotient definition of complex differentiation. -/
theorem complex_hasDerivAt_iff_difference_quotient (f : ℂ → ℂ) (a L : ℂ) :
    HasDerivAt f L a ↔
      Tendsto (fun z => (f (a + z) - f a) / z) (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Differentiation of powers, including the constant case. -/
theorem complex_power_derivative (n : ℕ) (a : ℂ) :
    HasDerivAt (fun z : ℂ => z ^ n) ((n : ℂ) * a ^ (n - 1)) a := by
  simpa using (hasDerivAt_id a).pow n

/-- The constant and identity derivatives and the chapter's sum, product,
reciprocal, and chain rules. -/
theorem complex_derivative_rules (a c : ℂ) {f g : ℂ → ℂ} {A B D : ℂ}
    (hf : HasDerivAt f A a) (hg : HasDerivAt g B a)
    (hd : HasDerivAt f D (g a)) :
    HasDerivAt (fun _ : ℂ => c) 0 a ∧ HasDerivAt (fun z : ℂ => z) 1 a ∧
      HasDerivAt (fun z => f z + g z) (A + B) a ∧
      HasDerivAt (fun z => f z * g z) (A * g a + f a * B) a ∧
      (g a ≠ 0 → HasDerivAt (fun z => (g z)⁻¹) (-B / g a ^ 2) a) ∧
      HasDerivAt (f ∘ g) (D * B) a := by
  refine ⟨hasDerivAt_const a c, hasDerivAt_id a, hf.add hg, hf.mul hg, ?_, hd.comp a hg⟩
  intro hn
  exact hg.inv hn

/-- Conjugation is nowhere complex differentiable. Its known real derivative
acts as conjugation, which cannot be given by multiplication by a complex scalar. -/
theorem conjugation_not_complex_differentiableAt (a : ℂ) :
    ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) a := by
  intro h
  let D := deriv (conj : ℂ → ℂ) a
  have hD : HasDerivAt (conj : ℂ → ℂ) D a := h.hasDerivAt
  have hR := hD.hasFDerivAt.restrictScalars ℝ
  have hs : HasFDerivAt (conj : ℂ → ℂ) conjCLE.toContinuousLinearMap a :=
    conjCLE.toContinuousLinearMap.hasFDerivAt
  have he := hR.unique hs
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) he
  have hI := congrArg (fun L : ℂ →L[ℝ] ℂ => L I) he
  have hD1 : D = 1 := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using h1
  have hi : I = -I := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hD1] using hI
  have hnum := congrArg Complex.im hi
  norm_num at hnum

end Spivak.Calculus.Chapter26

end

section

open Polynomial Filter Set
open scoped Topology

namespace Spivak.Calculus.Chapter26

private theorem polynomial_shift_nonconstant {p : ℂ[X]} (hp : 0 < p.degree) (z₀ : ℂ) :
    taylor z₀ p - C (p.eval z₀) ≠ 0 := by
  intro h
  have h' := congrArg Polynomial.degree (sub_eq_zero.mp h)
  rw [degree_taylor] at h'
  exact (not_le_of_gt hp) (h'.le.trans degree_C_le)

/-- A nonconstant polynomial's change from its value at a point factors into
a positive power of the displacement and a polynomial with nonzero constant term. -/
theorem first_nonconstant_term {p : ℂ[X]} (hp : 0 < p.degree) (z₀ : ℂ) :
    ∃ (m : ℕ) (q : ℂ[X]), 0 < m ∧ q.eval 0 ≠ 0 ∧
      ∀ z : ℂ, p.eval (z + z₀) = p.eval z₀ + z ^ m * q.eval z := by
  let g := taylor z₀ p - C (p.eval z₀)
  have hg : g ≠ 0 := polynomial_shift_nonconstant hp z₀
  have hg0 : g.coeff 0 = 0 := by simp [g, taylor_coeff_zero]
  let m := g.natTrailingDegree
  have hm : 0 < m := Nat.pos_of_ne_zero (natTrailingDegree_ne_zero.mpr ⟨hg, hg0⟩)
  have hdvd : X ^ m ∣ g := X_pow_dvd_iff.mpr fun _ => coeff_eq_zero_of_lt_natTrailingDegree
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q.eval 0 ≠ 0 := by
    have he := coeff_natTrailingDegree_ne_zero.mpr hg
    have he' : g.coeff m = q.coeff 0 := by
      conv_lhs => rw [hq, mul_comm]
      simpa only [zero_add] using (coeff_mul_X_pow (p := q) (n := m) (d := 0))
    rw [he'] at he
    simpa only [coeff_zero_eq_eval_zero] using he
  refine ⟨m, q, hm, hq0, fun z => ?_⟩
  have he := congrArg (Polynomial.eval z) hq
  change (taylor z₀ p - C (p.eval z₀)).eval z = (X ^ m * q).eval z at he
  rw [eval_sub, taylor_eval, eval_C, eval_mul, eval_pow, eval_X] at he
  linear_combination he

private theorem exists_nth_root_ne_zero {w : ℂ} (hw : w ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∃ v : ℂ, v ^ m = w := by
  refine ⟨Complex.exp (Complex.log w / (m : ℂ)), ?_⟩
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
    Complex.exp_log hw]

/-- The minimum-modulus descent estimate for a factored displacement.
The direction cancels the first nonconstant term. -/
theorem smaller_modulus_of_factored_displacement {F : ℂ → ℂ} {α γ : ℂ} {m : ℕ} {q : ℂ[X]}
    (hα : α ≠ 0) (hform : ∀ z : ℂ, F z = α + z ^ m * q.eval z)
    (hqγ : γ ^ m * q.eval 0 = -α) : ∃ z : ℂ, ‖F z‖ < ‖α‖ := by
  let r (t : ℝ) : ℂ := γ ^ m * q.eval ((t : ℂ) * γ) + α
  have hr : Continuous r := by
    unfold r
    exact (continuous_const.mul (q.continuous.comp
      (Complex.continuous_ofReal.mul continuous_const))).add continuous_const
  have hr0 : r 0 = 0 := by simp [r, hqγ]
  have hrpos : ∀ᶠ t in 𝓝 (0 : ℝ), ‖r t‖ < ‖α‖ := by
    have h := hr.norm.tendsto 0
    rw [hr0, norm_zero] at h
    exact h.eventually_lt_const (norm_pos_iff.mpr hα)
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp hrpos
  let t : ℝ := min δ 1 / 2
  have ht : 0 < t := by exact half_pos (lt_min hδ zero_lt_one)
  have ht1 : t < 1 := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right _ _)
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have hsmall := hbound htδ
  have hpowpos : 0 < t ^ m := pow_pos ht _
  have hpowle : t ^ m ≤ 1 := pow_le_one₀ ht.le ht1.le
  refine ⟨(t : ℂ) * γ, ?_⟩
  rw [hform]
  have he : α + ((t : ℂ) * γ) ^ m * q.eval ((t : ℂ) * γ) =
      ((1 - t ^ m : ℝ) : ℂ) * α + ((t ^ m : ℝ) : ℂ) * r t := by
    simp only [r, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, mul_pow]
    ring
  change ‖α + ((t : ℂ) * γ) ^ m * q.eval ((t : ℂ) * γ)‖ < ‖α‖
  rw [he]
  calc
    _ ≤ ‖((1 - t ^ m : ℝ) : ℂ) * α‖ + ‖((t ^ m : ℝ) : ℂ) * r t‖ := norm_add_le _ _
    _ = (1 - t ^ m) * ‖α‖ + t ^ m * ‖r t‖ := by
      simp only [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hpowle),
        Complex.norm_of_nonneg hpowpos.le]
    _ < (1 - t ^ m) * ‖α‖ + t ^ m * ‖α‖ :=
      add_lt_add_right (mul_lt_mul_of_pos_left hsmall hpowpos) _
    _ = ‖α‖ := by ring

/-- The local descent step of Spivak's minimum-modulus proof. -/
theorem smaller_modulus_of_nonzero_value {p : ℂ[X]} (hp : 0 < p.degree)
    {z₀ : ℂ} (hα : p.eval z₀ ≠ 0) :
    ∃ z : ℂ, ‖p.eval z‖ < ‖p.eval z₀‖ := by
  obtain ⟨m, q, hm, hq, hform⟩ := first_nonconstant_term hp z₀
  obtain ⟨γ, hγ⟩ := exists_nth_root_ne_zero (div_ne_zero (neg_ne_zero.mpr hα) hq) hm
  have hqγ : γ ^ m * q.eval 0 = -p.eval z₀ := by
    rw [hγ, div_mul_cancel₀ _ hq]
  obtain ⟨z, hz⟩ := smaller_modulus_of_factored_displacement hα hform hqγ
  exact ⟨z + z₀, hz⟩

/-- Theorem 2. A nonconstant complex polynomial has a zero, by minimizing its modulus. -/
theorem fundamental_theorem_of_algebra {p : ℂ[X]} (hp : 0 < p.degree) :
    ∃ z : ℂ, IsRoot p z := by
  obtain ⟨z₀, hz₀⟩ := p.exists_forall_norm_le
  refine ⟨z₀, ?_⟩
  by_contra h
  obtain ⟨z, hz⟩ := smaller_modulus_of_nonzero_value hp h
  exact (not_lt_of_ge (hz₀ z)) hz


/-- The coefficient formulation of Theorem 2 with a positive degree. -/
theorem monic_complex_polynomial_has_root {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) :
    ∃ z : ℂ, z ^ n + ∑ k : Fin n, a k * z ^ (k : ℕ) = 0 := by
  let q : ℂ[X] := ∑ k : Fin n, monomial (k : ℕ) (a k)
  let p : ℂ[X] := X ^ n + q
  have hq : q.degree < n := by
    simpa only [q, C_mul_X_pow_eq_monomial] using (degree_sum_fin_lt a)
  have hp : 0 < p.degree := by
    change 0 < (X ^ n + q).degree
    rw [degree_add_eq_left_of_degree_lt (by simpa only [degree_X_pow] using hq), degree_X_pow]
    exact_mod_cast hn
  obtain ⟨z, hz⟩ := fundamental_theorem_of_algebra hp
  refine ⟨z, ?_⟩
  simpa [Polynomial.IsRoot, p, q, eval_finset_sum, eval_monomial] using hz

end Spivak.Calculus.Chapter26

end

section

open Complex Set Polynomial Filter
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter26.Exercises

/-- Exercise 1(a): the horizontal complex parametrization is continuous. -/
theorem horizontal_continuous (y : ℝ) :
    Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) :=
  continuous_ofReal.add continuous_const

/-- Exercise 1(a): the vertical complex parametrization is continuous. -/
theorem vertical_continuous (x : ℝ) :
    Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

/-- Exercise 1(b): continuous functions have continuous horizontal and vertical restrictions. -/
theorem continuous_restrictions {f : ℂ → ℂ} (hf : Continuous f) (x y : ℝ) :
    Continuous (fun t : ℝ => f ((t : ℂ) + (y : ℂ) * I)) ∧
    Continuous (fun t : ℝ => f ((x : ℂ) + (t : ℂ) * I)) :=
  ⟨hf.comp (horizontal_continuous y), hf.comp (vertical_continuous x)⟩

/-- Exercise 2(a): a continuous real-valued function takes every intermediate value
between the images of two points of a closed rectangle. -/
theorem rectangle_intermediate_value {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    {z w : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc c d) (hw : w ∈ Icc a b ×ˢ Icc c d) :
    uIcc (f z) (f w) ⊆ f '' (Icc a b ×ˢ Icc c d) := by
  have h := (isPreconnected_Icc.prod isPreconnected_Icc).image f hf
  exact h.ordConnected.uIcc_subset ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩

/-- Exercise 2(b): the images of two rectangle points can have a midpoint
which is absent from the image of the rectangle. -/
theorem rectangle_complex_intermediate_value_counterexample :
    ∃ f : ℝ × ℝ → ℂ, Continuous f ∧
      f (-1, 0) = -1 + I ∧ f (1, 0) = 1 + I ∧
      (f (-1, 0) + f (1, 0)) / 2 ∉ f '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + ((p.1 ^ 2 : ℝ) : ℂ) * I
  have hf : Continuous f :=
    (continuous_ofReal.comp continuous_fst).add
      ((continuous_ofReal.comp (continuous_fst.pow 2)).mul continuous_const)
  have h₁ : f (-1, 0) = -1 + I := by norm_num [f]
  have h₂ : f (1, 0) = 1 + I := by norm_num [f]
  refine ⟨f, hf, h₁, h₂, ?_⟩
  rw [h₁, h₂, show (-1 + I + (1 + I)) / (2 : ℂ) = I by ring]
  rintro ⟨⟨x, y⟩, _, hx⟩
  have hr := congrArg Complex.re hx
  have hi := congrArg Complex.im hx
  simp [f, add_re, mul_re, -Complex.ofReal_pow] at hr
  simp [f, hr] at hi

/-- Exercise 3(a): a monic complex polynomial is the product of the
linear factors given by its multiset of roots, counted with multiplicity. -/
theorem complex_monic_factorization (p : ℂ[X]) (hp : p.Monic) :
    p = (p.roots.map (fun z => X - C z)).prod ∧ p.roots.card = p.natDegree :=
  ⟨(IsAlgClosed.splits p).eq_prod_roots_of_monic hp, (IsAlgClosed.splits p).natDegree_eq_card_roots.symm⟩

open UniqueFactorizationMonoid in
/-- Exercise 3(b): real monic polynomials factor into real monic polynomials of
degree one or two. -/
theorem real_monic_factorization (p : ℝ[X]) (hp : p.Monic) :
    ∃ factors : Multiset ℝ[X], p = factors.prod ∧
      ∀ q ∈ factors, q.Monic ∧ (q.natDegree = 1 ∨ q.natDegree = 2) := by
  classical
  refine ⟨normalizedFactors p, ?_, ?_⟩
  · simpa [hp.leadingCoeff] using (leadingCoeff_mul_prod_normalizedFactors p).symm
  · intro q hq
    obtain ⟨hir, hqm, -⟩ := Polynomial.mem_normalizedFactors_iff hp.ne_zero |>.mp hq
    have hle := hir.natDegree_le_two
    have hpos := hir.natDegree_pos
    exact ⟨hqm, by omega⟩

/-- Exercise 4(a): a sum of polynomial squares is nonnegative on the real line. -/
theorem real_sum_sq_eval_nonneg {p : ℝ[X]} (hp : IsSumSq p) (x : ℝ) :
    0 ≤ p.eval x := by
  induction hp with
  | zero => simp
  | sq_add a _ ih => simpa only [eval_add, eval_mul] using add_nonneg (mul_self_nonneg (a.eval x)) ih

/-- Exercise 4(b): the product of two sums of squares is a sum of squares. -/
theorem real_sum_sq_mul {p q : ℝ[X]} (hp : IsSumSq p) (hq : IsSumSq q) :
    IsSumSq (p * q) :=
  hp.mul hq

/-- Exercise 8: complex differentiability implies continuity. -/
theorem continuousAt_of_complex_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : ContinuousAt f z := hf.continuousAt

private theorem horizontal_hasDerivAt (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (1 : ℂ) x := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)

private theorem vertical_hasDerivAt (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)

/-- Exercise 9(a): horizontal real derivatives of the two components. -/
theorem horizontal_component_derivatives {f : ℂ → ℂ} {f' : ℂ} {x y : ℝ}
    (hf : HasDerivAt f f' ((x : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => (f ((t : ℂ) + (y : ℂ) * I)).re) f'.re x ∧
    HasDerivAt (fun t : ℝ => (f ((t : ℂ) + (y : ℂ) * I)).im) f'.im x := by
  have h := hf.comp x (horizontal_hasDerivAt x y)
  constructor
  · simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  · simpa using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

/-- Exercise 9(b): vertical real derivatives of the two components. -/
theorem vertical_component_derivatives {f : ℂ → ℂ} {f' : ℂ} {x y : ℝ}
    (hf : HasDerivAt f f' ((x : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => (f ((x : ℂ) + (t : ℂ) * I)).re) (-f'.im) y ∧
    HasDerivAt (fun t : ℝ => (f ((x : ℂ) + (t : ℂ) * I)).im) f'.re y := by
  have h := hf.comp y (vertical_hasDerivAt x y)
  constructor
  · simpa [Complex.mul_re] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h
  · simpa [Complex.mul_im] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h

/-- Exercise 9(c): an everywhere differentiable complex function with zero derivative is constant. -/
theorem complex_constant_of_deriv_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hz : ∀ z, deriv f z = 0) (z w : ℂ) : f z = f w :=
  is_const_of_deriv_eq_zero hf hz z w


/-- Exercise 6(a): a square root computed from Cartesian coordinates and
nonnegative real square roots. -/
theorem complex_explicit_square_root (c : ℂ) :
    let x := Real.sqrt ((‖c‖ + c.re) / 2)
    let y := Real.sqrt ((‖c‖ - c.re) / 2)
    let z : ℂ := ⟨x, if 0 ≤ c.im then y else -y⟩
    z ^ 2 = c := by
  dsimp only
  let x := Real.sqrt ((‖c‖ + c.re) / 2)
  let y := Real.sqrt ((‖c‖ - c.re) / 2)
  have hpos := abs_le.mp (Complex.abs_re_le_norm c)
  have hx : x ^ 2 = (‖c‖ + c.re) / 2 := Real.sq_sqrt (by linarith [hpos.1])
  have hy : y ^ 2 = (‖c‖ - c.re) / 2 := Real.sq_sqrt (by linarith [hpos.2])
  have hc : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  have hxy : 2 * x * y = |c.im| := by
    have hsq : (2 * x * y) ^ 2 = |c.im| ^ 2 := by
      rw [sq_abs]
      calc
        _ = 4 * x ^ 2 * y ^ 2 := by ring
        _ = ‖c‖ ^ 2 - c.re ^ 2 := by rw [hx, hy]; ring
        _ = _ := by rw [hc]; ring
    apply (pow_left_inj₀ (by dsimp [x, y]; positivity) (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    exact hsq
  change (⟨x, if 0 ≤ c.im then y else -y⟩ : ℂ) ^ 2 = c
  by_cases hi : 0 ≤ c.im
  · rw [if_pos hi]
    apply Complex.ext
    · simp only [pow_two, mul_re]
      nlinarith [hx, hy]
    · simp only [pow_two, mul_im]
      rw [abs_of_nonneg hi] at hxy
      nlinarith [hxy]
  · rw [if_neg hi]
    apply Complex.ext
    · simp only [pow_two, mul_re]
      nlinarith [hx, hy]
    · simp only [pow_two, mul_im]
      rw [abs_of_neg (lt_of_not_ge hi)] at hxy
      nlinarith [hxy]

/-- Exercise 6(b): existence for odd positive exponents implies existence
for every positive exponent, by taking a square root after halving an even exponent. -/
theorem roots_reduce_to_odd
    (ho : ∀ n : ℕ, Odd n → ∀ c : ℂ, ∃ z : ℂ, z ^ n = c)
    (n : ℕ) (hn : 0 < n) (c : ℂ) : ∃ z : ℂ, z ^ n = c := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    rcases Nat.even_or_odd n with h | h
    · obtain ⟨k, hk⟩ := h
      have hk₀ : 0 < k := by omega
      have hkₙ : k < n := by omega
      obtain ⟨z, hz⟩ := ih k hkₙ hk₀ c
      have hs := complex_explicit_square_root z
      dsimp only at hs
      obtain ⟨t, ht⟩ : ∃ t : ℂ, t ^ 2 = z := ⟨_, hs⟩
      exact ⟨t, by rw [hk, ← two_mul k, pow_mul, ht, hz]⟩
    · exact ho n h c

/-- Exercise 6(c): away from zero the linear term is nonzero for a positive exponent. -/
theorem monomial_minus_constant_derivative_ne_zero {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hz : z ≠ 0) (c : ℂ) : deriv (fun w : ℂ => w ^ n - c) z ≠ 0 := by
  rw [((hasDerivAt_pow n z).sub_const c).deriv]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz)


private theorem positive_quadratic_sum_sq {p : ℝ[X]} (hm : p.Monic)
    (hd : p.natDegree = 2) (hn : ∀ x : ℝ, p.eval x ≠ 0) :
    IsSumSq p ∧ ∀ x : ℝ, 0 < p.eval x := by
  let b := p.coeff 1
  let c := p.coeff 0
  let k := c - b ^ 2 / 4
  have hlead : p.coeff 2 = 1 := by
    rw [← hd, coeff_natDegree, hm.leadingCoeff]
  have hshape : p = X ^ 2 + C b * X + C c := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hd]
    norm_num [Finset.sum_range_succ, hlead, b, c]
    ring
  have heval (x : ℝ) : p.eval x = (x + b / 2) ^ 2 + k := by
    rw [hshape]
    simp only [eval_add, eval_pow, eval_X, eval_C, eval_mul]
    dsimp [k]
    ring
  have hk : 0 < k := by
    by_contra! h
    have hs := Real.sq_sqrt (show 0 ≤ -k by linarith)
    exact hn (-b / 2 + Real.sqrt (-k)) (by rw [heval]; linear_combination hs)
  have hp : p = (X + C (b / 2)) ^ 2 + C (Real.sqrt k) ^ 2 := by
    apply Polynomial.funext
    intro x
    rw [heval]
    simp only [eval_add, eval_pow, eval_X, eval_C, Real.sq_sqrt hk.le]
  constructor
  · rw [hp, pow_two, pow_two]
    exact (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
  · intro x
    rw [heval]
    positivity

/-- Exercise 4(c): a real polynomial nonnegative on the entire real line
is a sum of squares of real polynomials. -/
theorem real_sum_sq_of_eval_nonneg (p : ℝ[X]) (h : ∀ x : ℝ, 0 ≤ p.eval x) : IsSumSq p := by
  classical
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases h0 : n = 0
    · have hC := eq_C_of_natDegree_eq_zero (hd.trans h0)
      rw [hC] at h ⊢
      have hp := h 0
      rw [eval_C] at hp
      rw [← Real.sq_sqrt hp, map_pow, pow_two]
      exact IsSumSq.mul_self _
    have hne : p ≠ 0 := by
      intro hp
      simp [hp] at hd
      exact h0 hd.symm
    by_cases hroot : ∃ x : ℝ, p.eval x = 0
    · obtain ⟨x, hx⟩ := hroot
      have hmin : IsLocalMin p.eval x :=
        Eventually.of_forall fun y => by
          change p.eval x ≤ p.eval y
          rw [hx]
          exact h y
      have hder : p.derivative.IsRoot x := by
        rw [IsRoot.def, ← p.deriv]
        exact hmin.deriv_eq_zero
      have hmult := (one_lt_rootMultiplicity_iff_isRoot hne).mpr ⟨hx, hder⟩
      have hdvd : (X - C x) ^ 2 ∣ p :=
        (le_rootMultiplicity_iff hne).mp hmult
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q ≠ 0 := by intro h'; exact hne (by simp [hq, h'])
      have hqD : q.natDegree < n := by
        rw [← hd, hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero x)) hq0,
          natDegree_pow, natDegree_X_sub_C]
        omega
      have hqpos (y : ℝ) (hy : y ≠ x) : 0 ≤ q.eval y := by
        have hp := h y
        rw [hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hp
        exact nonneg_of_mul_nonneg_right hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
      have hqnonneg (y : ℝ) : 0 ≤ q.eval y := by
        by_cases hy : y = x
        · subst y
          have ht : Tendsto q.eval (𝓝[≠] x) (𝓝 (q.eval x)) :=
            q.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          apply ge_of_tendsto ht
          filter_upwards [self_mem_nhdsWithin (s := ({x} : Set ℝ)ᶜ)] with z hz
          exact hqpos z (by simpa using hz)
        · exact hqpos y hy
      rw [hq, pow_two]
      exact (IsSumSq.mul_self _).mul (ih q.natDegree hqD q hqnonneg rfl)
    · obtain ⟨g, hg, hgi, q, hq⟩ := exists_monic_irreducible_factor p
        (not_isUnit_of_natDegree_pos p (by omega))
      have hgroot (x : ℝ) : g.eval x ≠ 0 := by
        intro hg0
        exact hroot ⟨x, by simp [hq, hg0]⟩
      have hgD : g.natDegree = 2 := by
        have hlo := hgi.natDegree_pos
        have hhi := hgi.natDegree_le_two
        by_contra h'
        have h1 : g.natDegree = 1 := by omega
        have hg1 : g.coeff 1 = 1 := by rw [← h1, coeff_natDegree, hg.leadingCoeff]
        have hlin : g = X + C (g.coeff 0) := by
          conv_lhs => rw [g.as_sum_range_C_mul_X_pow, h1]
          norm_num [Finset.sum_range_succ, hg1]
          ring
        exact hgroot (-(g.coeff 0)) (by rw [hlin]; simp)
      obtain ⟨hgs, hgp⟩ := positive_quadratic_sum_sq hg hgD hgroot
      have hq0 : q ≠ 0 := by intro h'; exact hne (by simp [hq, h'])
      have hqD : q.natDegree < n := by
        rw [← hd, hq, natDegree_mul hg.ne_zero hq0, hgD]
        omega
      have hqpos (x : ℝ) : 0 ≤ q.eval x := by
        have hp := h x
        rw [hq, eval_mul] at hp
        exact nonneg_of_mul_nonneg_right hp (hgp x)
      rw [hq]
      exact hgs.mul (ih q.natDegree hqD q hqpos rfl)

end Spivak.Calculus.Chapter26.Exercises

end

section

open Complex Polynomial
open scoped ComplexConjugate

namespace Spivak.Calculus.Chapter26.Exercises

private theorem I_pow_odd_square {n : ℕ} (hn : Odd n) : (I : ℂ) ^ (n * n) = I := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1) * (2 * k + 1) = 4 * (k ^ 2 + k) + 1 by ring,
    pow_succ, pow_mul, I_pow_four, one_pow, one_mul]

private theorem odd_axis_direction {n : ℕ} (hn : Odd n) {c : ℂ} (hc : c ≠ 0) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ 0 < c.re * (v ^ n).re + c.im * (v ^ n).im := by
  rcases lt_trichotomy 0 c.re with h | h | h
  · exact ⟨1, norm_one, by simpa⟩
  · have hi : c.im ≠ 0 := by
      intro hz
      exact hc (Complex.ext (by simpa using h.symm) (by simpa using hz))
    rcases lt_or_gt_of_ne hi with hn' | hp'
    · refine ⟨-(I ^ n), by simp [norm_pow], ?_⟩
      rw [hn.neg_pow, ← pow_mul, I_pow_odd_square hn]
      simpa using neg_pos.mpr hn'
    · refine ⟨I ^ n, by simp [norm_pow], ?_⟩
      rw [← pow_mul, I_pow_odd_square hn]
      simpa
  · refine ⟨-1, by simp, ?_⟩
    rw [hn.neg_pow, one_pow]
    simpa using neg_pos.mpr h

/-- Exercise 6(d). For odd degree and nonzero constant, a point on one of
the four coordinate rays has smaller modulus than the value at the origin. -/
theorem odd_monomial_not_minimized_at_zero {n : ℕ} (hn : Odd n) {c : ℂ} (hc : c ≠ 0) :
    ∃ z : ℂ, ‖z ^ n - c‖ < ‖c‖ := by
  have hn0 : n ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℕ)) hn
  obtain ⟨v, hv, hd⟩ := odd_axis_direction hn hc
  let d := c.re * (v ^ n).re + c.im * (v ^ n).im
  let δ := min d 1 / 2
  have hδ : 0 < δ := half_pos (lt_min hd zero_lt_one)
  have hδlt : δ < d := (half_lt_self (lt_min hd zero_lt_one)).trans_le (min_le_left _ _)
  have hδle : δ ≤ 1 := (half_lt_self (lt_min hd zero_lt_one)).le.trans (min_le_right _ _)
  have htpos : 0 < δ ^ n := pow_pos hδ _
  have htδ : δ ^ n ≤ δ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [pow_succ]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ hδ.le hδle (n := k)) hδ.le
  have htlt : δ ^ n < d := htδ.trans_lt hδlt
  have hvn : Complex.normSq (v ^ n) = 1 := by rw [normSq_eq_norm_sq, norm_pow, hv, one_pow, one_pow]
  have hvn' : (v ^ n).re ^ 2 + (v ^ n).im ^ 2 = 1 := by simpa [normSq_apply, pow_two] using hvn
  refine ⟨(δ : ℂ) * v, ?_⟩
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [Complex.sq_norm, Complex.sq_norm, mul_pow, ← Complex.ofReal_pow]
  have he : normSq ((δ ^ n : ℝ) * v ^ n - c) =
      normSq c + δ ^ n * δ ^ n - 2 * δ ^ n * d := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero, d]
    linear_combination (δ ^ n) ^ 2 * hvn'
  rw [he]
  exact (sub_lt_iff_lt_add).mpr (by
    have hmul := mul_lt_mul_of_pos_left htlt htpos
    have hpos := mul_pos htpos hd
    linarith)

private theorem smaller_modulus_monomial_at_nonzero {n : ℕ} (hn : 0 < n)
    {c z₀ : ℂ} (hz : z₀ ≠ 0) (hα : z₀ ^ n - c ≠ 0) :
    ∃ z : ℂ, ‖z ^ n - c‖ < ‖z₀ ^ n - c‖ := by
  let p : ℂ[X] := X ^ n - C c
  let α := z₀ ^ n - c
  let g := taylor z₀ p - C α
  have hg0 : g.coeff 0 = 0 := by
    change (taylor z₀ p - C α).coeff 0 = 0
    rw [coeff_sub, taylor_coeff_zero, coeff_C_zero]
    simp [p, α]
  have hg1 : g.coeff 1 ≠ 0 := by
    rw [show g.coeff 1 = (n : ℂ) * z₀ ^ (n - 1) by
      change (taylor z₀ p - C α).coeff 1 = _
      rw [coeff_sub, taylor_coeff_one]
      simp [p, derivative_X_pow]]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz)
  have hd : X ^ 1 ∣ g := X_pow_dvd_iff.mpr fun k hk => by
    obtain rfl : k = 0 := by omega
    exact hg0
  obtain ⟨q, hq⟩ := hd
  have hq0 : q.eval 0 ≠ 0 := by
    have he : g.coeff 1 = q.coeff 0 := by
      conv_lhs => rw [hq, mul_comm]
      simpa only [zero_add] using (coeff_mul_X_pow (p := q) (n := 1) (d := 0))
    rwa [he, coeff_zero_eq_eval_zero] at hg1
  have hform (z : ℂ) : (z + z₀) ^ n - c = α + z ^ 1 * q.eval z := by
    have he := congrArg (Polynomial.eval z) hq
    simpa only [g, p, eval_sub, taylor_eval, eval_C, eval_mul, eval_pow, eval_X, sub_eq_iff_eq_add',
      add_comm] using he
  have hγ : (-α / q.eval 0) ^ 1 * q.eval 0 = -α := by rw [pow_one, div_mul_cancel₀ _ hq0]
  obtain ⟨z, hz'⟩ := smaller_modulus_of_factored_displacement hα hform hγ
  exact ⟨z + z₀, hz'⟩

/-- Exercises 6(c–d): odd roots exist by elementary minimum-modulus descent. -/
theorem elementary_odd_complex_root {n : ℕ} (hn : Odd n) (c : ℂ) :
    ∃ z : ℂ, z ^ n = c := by
  have hn' : 0 < n := by obtain ⟨k, rfl⟩ := hn; omega
  by_cases hc : c = 0
  · exact ⟨0, (zero_pow hn'.ne').trans hc.symm⟩
  · obtain ⟨z₀, hz₀⟩ := (X ^ n - C c : ℂ[X]).exists_forall_norm_le
    simp only [eval_sub, eval_pow, eval_X, eval_C] at hz₀
    have hne : z₀ ≠ 0 := by
      intro h
      obtain ⟨z, hz⟩ := odd_monomial_not_minimized_at_zero hn hc
      have hmin := hz₀ z
      rw [h, zero_pow hn'.ne', zero_sub, norm_neg] at hmin
      exact (not_lt_of_ge hmin) hz
    refine ⟨z₀, ?_⟩
    by_contra h
    obtain ⟨z, hz⟩ := smaller_modulus_monomial_at_nonzero hn' hne (sub_ne_zero.mpr h)
    exact (not_lt_of_ge (hz₀ z)) hz

/-- Together with the elementary square-root construction, the odd case
gives elementary existence of complex roots for every positive degree. -/
theorem elementary_complex_root (n : ℕ) (hn : 0 < n) (c : ℂ) :
    ∃ z : ℂ, z ^ n = c :=
  roots_reduce_to_odd (fun _ ho c => elementary_odd_complex_root ho c) n hn c

end Spivak.Calculus.Chapter26.Exercises

end

section

open Polynomial Complex
open scoped BigOperators Polynomial

namespace Spivak.Calculus.Chapter26.Exercises

/-- Exercise 7(a): the logarithmic derivative of a product of powers of linear
factors, at points where none of the factors vanish. -/
theorem logarithmic_derivative_factored {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℂ) (m : ι → ℕ) (z : ℂ)
    (hz : ∀ i ∈ s, z ≠ w i) :
    (Polynomial.derivative (∏ i ∈ s, (X - C (w i)) ^ m i)).eval z =
      (∏ i ∈ s, (z - w i) ^ m i) * (∑ i ∈ s, (m i : ℂ) / (z - w i)) := by
  rw [derivative_prod_finset, eval_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul s (fun j => (z - w j) ^ m j) hi]
  simp only [eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C,
    derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  cases hm : m i with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ]
    field_simp [sub_ne_zero.mpr (hz i hi)]

/-- Exercise 7(b): the weighted sum of reciprocals cannot vanish when
all roots lie in the same open half-plane through the evaluation point.
The half-plane is given by positivity of the real part after a rotation
or complex rescaling. -/
theorem weighted_reciprocals_ne_zero_of_half_plane {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (z a : ℂ) (w : ι → ℂ) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (ha : ∀ i ∈ s, 0 < (a * (z - w i)).re) :
    (∑ i ∈ s, (m i : ℂ) / (z - w i)) ≠ 0 := by
  intro hzero
  have hpos : ∀ i ∈ s, 0 < (a⁻¹ * ((m i : ℂ) / (z - w i))).re := by
    intro i hi
    have hne : a * (z - w i) ≠ 0 := by
      intro h
      have hh := ha i hi
      rw [h, zero_re] at hh
      exact (lt_irrefl (0 : ℝ)) hh
    rw [div_eq_mul_inv, mul_left_comm, ← mul_inv, mul_re]
    simp only [natCast_re, natCast_im, zero_mul, sub_zero, inv_re]
    exact mul_pos (by exact_mod_cast hm i hi)
      (div_pos (ha i hi) (normSq_pos.mpr hne))
  have hsum := Finset.sum_pos hpos hs
  have he := congrArg Complex.re (congrArg (fun x : ℂ => a⁻¹ * x) hzero)
  change reAddGroupHom (a⁻¹ * ∑ i ∈ s, (m i : ℂ) / (z - w i)) = reAddGroupHom (a⁻¹ * 0) at he
  rw [Finset.mul_sum, map_sum] at he
  apply hsum.ne'
  simpa only [mul_zero, map_zero] using he

/-- Exercise 7(c), the Gauss–Lucas theorem: all critical points of a
nonconstant polynomial belong to the convex hull of its complex roots. -/
theorem critical_points_in_convex_hull {p : ℂ[X]} (hp : 0 < p.degree) {z : ℂ}
    (hz : p.derivative.eval z = 0) : z ∈ convexHull ℝ (p.rootSet ℂ) := by
  apply rootSet_derivative_subset_convexHull_rootSet hp
  rw [mem_rootSet, coe_aeval_eq_eval]
  refine ⟨fun h => ?_, hz⟩
  rw [← natDegree_pos_iff_degree_pos, natDegree_eq_zero_of_derivative_eq_zero h] at hp
  exact (lt_irrefl _ hp)

end Spivak.Calculus.Chapter26.Exercises

end

section

open Complex

namespace Spivak.Calculus.Chapter26.Exercises

/-- The complex expression for the successive derivatives of the reciprocal
of one plus the square, obtained from its two simple poles. -/
noncomputable def reciprocalQuadraticDerivative (n : ℕ) (z : ℂ) : ℂ :=
  ((-1 : ℂ) ^ n * (n.factorial : ℂ) / (2 * I)) *
    ((z - I) ^ (-(n : ℤ) - 1) - (z + I) ^ (-(n : ℤ) - 1))

/-- The partial fractions used in Exercise 10(a). -/
theorem reciprocal_quadratic_partial_fractions (x : ℝ) :
    reciprocalQuadraticDerivative 0 (x : ℂ) = ((1 / (1 + x ^ 2) : ℝ) : ℂ) := by
  have hm : (x : ℂ) - I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num [Complex.sub_im] at hi
  have hp : (x : ℂ) + I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num [Complex.add_im] at hi
  have hh : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + x ^ 2 ≠ 0 by positivity)
  simp only [reciprocalQuadraticDerivative, pow_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, Nat.cast_zero, neg_zero, zero_sub, zpow_neg_one,
    ofReal_div, ofReal_one, ofReal_add, ofReal_pow]
  field_simp [I_ne_zero, hm, hp, hh]
  linear_combination 2 * I * I_sq

private theorem reciprocalQuadraticDerivative_step (n : ℕ) (x : ℝ) :
    HasDerivAt (reciprocalQuadraticDerivative n) (reciprocalQuadraticDerivative (n + 1) x) (x : ℂ) := by
  let m : ℤ := -(n : ℤ) - 1
  have hm : (x : ℂ) - I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num [Complex.sub_im] at hi
  have hp : (x : ℂ) + I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num [Complex.add_im] at hi
  have hs := (hasDerivAt_zpow m ((x : ℂ) - I) (Or.inl hm)).comp (x : ℂ)
    ((hasDerivAt_id (x : ℂ)).sub_const I)
  have ha := (hasDerivAt_zpow m ((x : ℂ) + I) (Or.inl hp)).comp (x : ℂ)
    ((hasDerivAt_id (x : ℂ)).add_const I)
  convert (hs.sub ha).const_mul ((-1 : ℂ) ^ n * (n.factorial : ℂ) / (2 * I)) using 1
  simp only [reciprocalQuadraticDerivative, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  push_cast [m]
  ring_nf

/-- Exercise 10(a): the explicit partial-fraction formula for every real
derivative of the reciprocal quadratic. -/
theorem iteratedDeriv_reciprocal_quadratic (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ => 1 / (1 + t ^ 2)) x =
      (reciprocalQuadraticDerivative n (x : ℂ)).re := by
  induction n generalizing x with
  | zero =>
      rw [iteratedDeriv_zero, reciprocal_quadratic_partial_fractions, ofReal_re]
  | succ n ih =>
      rw [iteratedDeriv_succ, show iteratedDeriv n (fun t : ℝ => 1 / (1 + t ^ 2)) =
        fun t : ℝ => (reciprocalQuadraticDerivative n (t : ℂ)).re by funext y; exact ih y]
      exact (reciprocalQuadraticDerivative_step n x).real_of_complex.deriv

/-- Exercise 10(b): all the positive-order derivatives of arctangent at zero. -/
theorem iteratedDeriv_arctan_at_zero (n : ℕ) :
    iteratedDeriv (n + 1) Real.arctan 0 = (reciprocalQuadraticDerivative n 0).re := by
  rw [iteratedDeriv_succ', Real.deriv_arctan]
  simpa using iteratedDeriv_reciprocal_quadratic n 0

private theorem reciprocalQuadraticDerivative_at_zero (n : ℕ) :
    reciprocalQuadraticDerivative n 0 =
      ((-1 : ℂ) ^ n * (n.factorial : ℂ) / (2 * I)) *
        (I ^ (n + 1) - (-I) ^ (n + 1)) := by
  unfold reciprocalQuadraticDerivative
  rw [zero_sub, zero_add, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega]
  simp only [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_I, neg_neg]

/-- Every positive even-order derivative of arctangent vanishes at zero. -/
theorem iteratedDeriv_arctan_even_at_zero (n : ℕ) :
    iteratedDeriv (2 * n + 2) Real.arctan 0 = 0 := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, iteratedDeriv_arctan_at_zero,
    reciprocalQuadraticDerivative_at_zero]
  have he : (-I) ^ ((2 * n + 1) + 1) = I ^ ((2 * n + 1) + 1) := by
    rw [show (2 * n + 1) + 1 = 2 * (n + 1) by omega, pow_mul, pow_mul, neg_sq]
  rw [he, sub_self, mul_zero, zero_re]

/-- At zero the odd-order derivatives of arctangent have alternating sign and factorial magnitude. -/
theorem iteratedDeriv_arctan_odd_at_zero (n : ℕ) :
    iteratedDeriv (2 * n + 1) Real.arctan 0 = (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) := by
  rw [iteratedDeriv_arctan_at_zero, reciprocalQuadraticDerivative_at_zero]
  have he : (-I) ^ (2 * n + 1) = -(I ^ (2 * n + 1)) := by
    rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq, mul_neg]
  rw [he, pow_succ I, pow_mul I 2 n, I_sq, pow_mul (-1 : ℂ) 2 n, neg_one_sq, one_pow, one_mul]
  have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have heq : (↑(2 * n).factorial / (2 * I) *
      ((-1 : ℂ) ^ n * I - -((-1 : ℂ) ^ n * I))) =
      (-1 : ℂ) ^ n * (↑(2 * n).factorial : ℂ) := by
    field_simp [hI, I_ne_zero]
    ring
  rw [heq, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

end Spivak.Calculus.Chapter26.Exercises

end
