import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Mathlib.Topology.Instances.RealVectorSpace

/-! # Spivak, Calculus, Chapter 18: The Logarithm and Exponential Functions

The logarithm as an integral, its exponential inverse, real powers,
a flat smooth function, and selected exercises.
-/

section
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace Spivak.Calculus.Chapter18

/-- Spivak's logarithm as the oriented integral of the reciprocal. -/
noncomputable def integralLog (x : ℝ) : ℝ := ∫ t in (1:ℝ)..x, 1/t

theorem integralLog_eq_log {x : ℝ} (hx : 0 < x) : integralLog x = Real.log x := by
  simpa [integralLog, one_div] using
    (integral_inv_of_pos (a := (1:ℝ)) (b := x) zero_lt_one hx)

theorem integralLog_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt integralLog (1/x) x := by
  have hcont : ContinuousOn (fun t : ℝ => 1/t) (uIcc 1 x) := by
    apply continuousOn_const.div continuousOn_id
    intro t ht
    have hp : 0 < t := (lt_min zero_lt_one hx).trans_le ht.1
    exact hp.ne'
  have hxcont : ContinuousAt (fun t : ℝ => 1/t) x :=
    continuousAt_const.div continuousAt_id hx.ne'
  exact integral_hasDerivAt_right hcont.intervalIntegrable
    (by
      have hm : Measurable (fun t : ℝ => 1/t) := by fun_prop
      exact hm.aestronglyMeasurable.stronglyMeasurableAtFilter) hxcont

/-- On its positive domain, the log derivative follows from the FTC. -/
theorem log_derivative_from_integral {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.log x⁻¹ x := by
  have he : Real.log =ᶠ[𝓝 x] integralLog := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (integralLog_eq_log hy).symm
  simpa only [one_div] using (integralLog_derivative hx).congr_of_eventuallyEq he

/-- Strict increase and surjectivity on the positive domain justify inversion. -/
theorem log_bijection : BijOn Real.log (Ioi 0) univ := by
  refine ⟨fun _ _ => mem_univ _, Real.strictMonoOn_log.injOn, ?_⟩
  intro y _
  exact ⟨Real.exp y, Real.exp_pos y, Real.log_exp y⟩

/-- The logarithm is unbounded in both directions on its positive domain. -/
theorem logarithm_endpoint_limits :
    Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot ∧ Tendsto Real.log atTop atTop :=
  ⟨Real.tendsto_log_nhdsGT_zero, Real.tendsto_log_atTop⟩

/-- Theorem 1, using the book's argument that the derivatives agree. -/
theorem log_product {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x*y) = Real.log x + Real.log y := by
  let F := fun t : ℝ => Real.log (t*y)
  let D := fun t : ℝ => F t - Real.log t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt D 0 t := by
    have h₁ := (log_derivative_from_integral (mul_pos ht hy)).comp t ((hasDerivAt_id t).mul_const y)
    convert h₁.sub (log_derivative_from_integral ht) using 1
    field_simp
    ring
  have he := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx (by simp : (1:ℝ) ∈ Ioi 0)
  dsimp [D, F] at he
  simp only [one_mul, Real.log_one, sub_zero] at he
  linarith only [he]

/-- Corollary 1 to Theorem 1. -/
theorem log_natural_power {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.log (x^n) = n * Real.log x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, log_product (pow_pos hx n) hx, ih, Nat.cast_succ]; ring

/-- Corollary 2 to Theorem 1. -/
theorem log_quotient {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x/y) = Real.log x - Real.log y := by
  have h := log_product (div_pos hx hy) hy
  rw [div_mul_cancel₀ _ hy.ne'] at h
  linarith

/-- Theorem 2 follows by differentiating the inverse of logarithm. -/
theorem exp_derivative (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x := by
  have h := (log_derivative_from_integral (Real.exp_pos x)).of_local_left_inverse
    Real.continuous_exp.continuousAt (inv_ne_zero (Real.exp_pos x).ne')
    (Eventually.of_forall Real.log_exp)
  simpa only [inv_inv] using h

/-- Theorem 3 follows from the logarithm product rule and inversion. -/
theorem exp_addition (x y : ℝ) : Real.exp (x+y) = Real.exp x*Real.exp y := by
  apply Real.strictMonoOn_log.injOn (Real.exp_pos _) (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  rw [Real.log_exp, log_product (Real.exp_pos _) (Real.exp_pos _), Real.log_exp, Real.log_exp]

/-- Mathlib real powers agree with Spivak's exponential definition on
positive bases. -/
theorem positive_power_definition {a : ℝ} (ha : 0 < a) (b : ℝ) :
    a^b = Real.exp (b * Real.log a) := by
  rw [Real.rpow_def_of_pos ha, mul_comm]

/-- Theorem 4, the laws of real exponents for positive bases. -/
theorem real_power_laws {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (a^b)^c = a^(b*c) ∧ a^(1:ℝ) = a ∧ a^(b+c) = a^b*a^c :=
  ⟨(Real.rpow_mul ha.le b c).symm, Real.rpow_one a, Real.rpow_add ha b c⟩

/-- The identification of the exponential with powers of Euler's number. -/
theorem exp_one_real_power (x : ℝ) : (Real.exp 1)^x = Real.exp x := by
  rw [positive_power_definition (Real.exp_pos 1), Real.log_exp, mul_one]

/-- Derivative of an exponential with arbitrary positive base. -/
theorem exponential_base_derivative {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ => a^t) (a^x * Real.log a) x := by
  simp only [positive_power_definition ha]
  simpa using (exp_derivative (x*Real.log a)).comp x ((hasDerivAt_id x).mul_const (Real.log a))

/-- Theorem 5, following Spivak's quotient argument. -/
theorem exp_ode_unique {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f x) x) :
    ∀ x, f x = f 0 * Real.exp x := by
  let g := fun x => f x / Real.exp x
  have hg (x : ℝ) : HasDerivAt g 0 x := by
    convert (hf x).div (exp_derivative x) (Real.exp_pos x).ne' using 1
    ring
  intro x
  have h := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) x 0
  dsimp [g] at h
  simp only [Real.exp_zero, div_one] at h
  exact (div_eq_iff (Real.exp_pos x).ne').mp h

/-- Theorem 6, expressed as an at-top filter limit. -/
theorem exponential_outgrows_powers (n : ℕ) :
    Tendsto (fun x : ℝ => Real.exp x / x^n) atTop atTop :=
  Real.tendsto_exp_div_pow_atTop n

end Spivak.Calculus.Chapter18
end

section
open scoped ContDiff
open Function Polynomial Filter Topology

namespace Spivak.Calculus.Chapter18

/-- The chapter's smooth function that is flat at the origin. -/
noncomputable def flatExponential (x : ℝ) : ℝ :=
  expNegInvGlue (x ^ 2)

@[simp] theorem flatExponential_zero : flatExponential 0 = 0 := by
  simp [flatExponential, expNegInvGlue.zero]

theorem flatExponential_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    flatExponential x = Real.exp (-1 / x ^ 2) := by
  have hp : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  simp [flatExponential, expNegInvGlue, hp.not_ge, div_eq_mul_inv]

theorem flatExponential_smooth : ContDiff ℝ ∞ flatExponential := by
  exact expNegInvGlue.contDiff.comp (contDiff_id.pow 2)

private theorem glue_polynomial_iteratedDeriv_zero (n : ℕ) (p : Polynomial ℝ) :
    iteratedDeriv n (fun x : ℝ => p.eval x⁻¹ * expNegInvGlue x) 0 = 0 := by
  induction n generalizing p with
  | zero => simp [expNegInvGlue.zero]
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have he : deriv (fun x : ℝ => p.eval x⁻¹ * expNegInvGlue x) =
        fun x : ℝ => (X^2 * (p - derivative p)).eval x⁻¹ * expNegInvGlue x := by
      funext x
      exact (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x).deriv
    rw [he]
    exact ih _

private theorem glue_iteratedDeriv_zero (n : ℕ) : iteratedDeriv n expNegInvGlue 0 = 0 := by
  simpa only [eval_one, one_mul] using glue_polynomial_iteratedDeriv_zero n 1

/-- Every derivative, including order zero, vanishes at the origin. -/
theorem flatExponential_iteratedDeriv_zero (n : ℕ) :
    iteratedDeriv n flatExponential 0 = 0 := by
  change iteratedDeriv n (expNegInvGlue ∘ (fun x : ℝ => x^2)) 0 = 0
  have hg : ContDiffAt ℝ ∞ expNegInvGlue ((fun x : ℝ => x^2) 0) :=
    expNegInvGlue.contDiff.contDiffAt
  have hf : ContDiffAt ℝ ∞ (fun x : ℝ => x^2) 0 := (contDiff_id.pow 2).contDiffAt
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition (f := fun x : ℝ => x^2) (x := 0) hg hf (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤) : (n : WithTop ℕ∞) ≤ ∞)]
  apply Finset.sum_eq_zero
  intro c _
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp [glue_iteratedDeriv_zero]

/-- The function is not analytic at zero, despite being smooth there. -/
theorem flatExponential_not_analyticAt_zero : ¬ AnalyticAt ℝ flatExponential 0 := by
  intro h
  have htop : analyticOrderAt flatExponential 0 = ⊤ := by
    have hall (n : ℕ) : (n : ℕ∞) ≤ analyticOrderAt flatExponential 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h).2
        (fun i _ => flatExponential_iteratedDeriv_zero i)
    by_contra hne
    lift analyticOrderAt flatExponential 0 to ℕ using hne with m hm
    have hn := hall (m + 1)
    exact (Nat.not_succ_le_self m) (by exact_mod_cast hn)
  have hz := analyticOrderAt_eq_top.mp htop
  have hf : ∀ᶠ y in 𝓝[≠] (0 : ℝ), flatExponential y = 0 :=
    hz.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ y in 𝓝[≠] (0 : ℝ), y ∈ ({0} : Set ℝ)ᶜ := self_mem_nhdsWithin
  obtain ⟨y, hy, hne⟩ := (hf.and hmem).exists
  have hy' : y ≠ 0 := hne
  rw [flatExponential_of_ne_zero hy'] at hy
  exact (Real.exp_ne_zero _) hy

/-- Away from zero the derivative is the usual chain-rule expression. -/
theorem flatExponential_hasDerivAt_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt flatExponential (Real.exp (-1 / x^2) * (2 / x^3)) x := by
  have hsq : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    simpa using (hasDerivAt_id x).pow 2
  have hdiv := (hasDerivAt_const x (-1 : ℝ)).div hsq (pow_ne_zero 2 hx)
  have hd : HasDerivAt (fun y : ℝ => -1 / y^2) (2/x^3) x := by
    convert hdiv using 1
    field_simp
    ring
  have he : flatExponential =ᶠ[nhds x] (fun y => Real.exp (-1 / y^2)) := by
    have hn : ∀ᶠ y in nhds x, y ≠ 0 := isOpen_ne.mem_nhds hx
    exact hn.mono fun y hy => flatExponential_of_ne_zero hy
  exact hd.exp.congr_of_eventuallyEq he

end Spivak.Calculus.Chapter18
end

section
open Filter Set Real MeasureTheory intervalIntegral
open scoped Topology Interval

namespace Spivak.Calculus.Chapter18.Exercises

/-- Exercise 1(i), the triple composition of the exponential. -/
theorem exercise1_triple_exponential (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (exp (exp t)))
      (exp (exp (exp x)) * (exp (exp x) * exp x)) x := by
  have hd : HasDerivAt (fun t => exp (exp t)) (exp (exp x) * exp x) x :=
    (hasDerivAt_exp (exp x)).comp x (hasDerivAt_exp x)
  exact (hasDerivAt_exp (exp (exp x))).comp x hd

/-- Exercise 1(iv), the exponential of a variable-upper-limit integral. -/
theorem exercise1_gaussian_primitive (x : ℝ) :
    HasDerivAt (fun u : ℝ => exp (∫ t in (0 : ℝ)..u, exp (-t^2)))
      (exp (∫ t in (0 : ℝ)..x, exp (-t^2)) * exp (-x^2)) x := by
  have hc : Continuous (fun t : ℝ => exp (-t^2)) := by fun_prop
  exact (hasDerivAt_exp _).comp x (integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)

/-- Exercise 1(iii), on the positive-base domain. -/
theorem exercise1_sine_power {x : ℝ} (hx : 0 < sin x) :
    HasDerivAt (fun t : ℝ => (sin t) ^ sin (sin t))
      (cos x * sin (sin x) * sin x ^ (sin (sin x)-1) +
        (cos (sin x)*cos x) * sin x ^ sin (sin x) * log (sin x)) x :=
  (Real.hasDerivAt_sin x).rpow ((Real.hasDerivAt_sin (sin x)).comp x (Real.hasDerivAt_sin x)) hx

/-- Exercise 1(ix), on the positive-base domain. -/
theorem exercise1_log_self_power {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => (log t) ^ (log t))
      (x⁻¹ * log x * log x ^ (log x-1) + x⁻¹ * log x ^ log x * log (log x)) x :=
  (hasDerivAt_log (by linarith : x ≠ 0)).rpow (hasDerivAt_log (by linarith)) (Real.log_pos hx)

/-- Exercise 1(x), the derivative of the self power. -/
theorem exercise1_self_power {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ t) (x ^ x * (1 + log x)) x := by
  apply (((hasDerivAt_id x).rpow (hasDerivAt_id x) hx).congr_deriv)
  simp only [id_eq, one_mul]
  have hprod : x * x ^ (x-1) = x ^ x := by
    calc
      x * x ^ (x-1) = x ^ (1 : ℝ) * x ^ (x-1) := by rw [Real.rpow_one]
      _ = x ^ x := by rw [← Real.rpow_add hx]; congr 1; ring
  rw [hprod]
  ring

/-- Exercises 2(a) and 19(b). -/
theorem logarithmic_derivative {f : ℝ → ℝ} {x d : ℝ}
    (hd : HasDerivAt f d x) (hn : f x ≠ 0) :
    HasDerivAt (fun t => log (f t)) (d / f x) x := by
  simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_log hn).comp x hd

theorem log_abs_derivative {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t => log |t|) (1/x) x := by
  simpa [Real.log_abs, one_div] using hasDerivAt_log hx

theorem logarithmic_abs_derivative {f : ℝ → ℝ} {x d : ℝ}
    (hd : HasDerivAt f d x) (hn : f x ≠ 0) :
    HasDerivAt (fun t => log |f t|) (d / f x) x := by
  simpa only [Real.log_abs] using logarithmic_derivative hd hn

/-- Exercise 3, with explicit integrability of the logarithmic derivative. -/
theorem integral_logarithmic_derivative {f d : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (d x) x)
    (hp : ∀ x ∈ uIcc a b, 0 < f x)
    (hi : IntervalIntegrable (fun x => d x / f x) volume a b) :
    (∫ x in a..b, d x / f x) = log (f b) - log (f a) :=
  integral_eq_sub_of_hasDerivAt (fun x hx => logarithmic_derivative (hd x hx) (hp x hx).ne') hi

/-- Exercise 7(a,b), the hyperbolic Pythagorean identities. -/
theorem hyperbolic_square_identities (x : ℝ) :
    cosh x ^ 2 - sinh x ^ 2 = 1 ∧ tanh x ^ 2 + 1 / cosh x ^ 2 = 1 := by
  refine ⟨cosh_sq_sub_sinh_sq x, ?_⟩
  rw [tanh_eq_sinh_div_cosh]
  field_simp [cosh_pos x |>.ne']
  linarith [cosh_sq_sub_sinh_sq x]

/-- Exercise 7(c,d), with the second angle in the first cosine factor. -/
theorem hyperbolic_addition (x y : ℝ) :
    sinh (x+y) = sinh x * cosh y + cosh x * sinh y ∧
    cosh (x+y) = cosh x * cosh y + sinh x * sinh y :=
  ⟨sinh_add x y, cosh_add x y⟩

/-- Exercise 7(e–g). -/
theorem hyperbolic_derivatives (x : ℝ) :
    HasDerivAt sinh (cosh x) x ∧ HasDerivAt cosh (sinh x) x ∧
    HasDerivAt tanh (1 / cosh x ^ 2) x := by
  refine ⟨hasDerivAt_sinh x, hasDerivAt_cosh x, ?_⟩
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [show tanh = (fun t => sinh t / cosh t) from funext fun t => tanh_eq_sinh_div_cosh t]
  simpa only [← sq, cosh_sq_sub_sinh_sq] using
    (show HasDerivAt (fun t => sinh t / cosh t) _ x from h)

/-- Exercises 8(a,b). -/
theorem hyperbolic_inverse_compositions (x : ℝ) (hx : 1 ≤ x) :
    sinh (arcosh x) = √(x^2-1) ∧ cosh (arsinh x) = √(1+x^2) :=
  ⟨sinh_arcosh hx, cosh_arsinh x⟩

/-- Exercises 8(c,d). -/
theorem hasDerivAt_arsinh_sqrt (x : ℝ) :
    HasDerivAt arsinh (1 / √(1+x^2)) x := by
  simpa only [one_div] using hasDerivAt_arsinh x

theorem hasDerivAt_arcosh_sqrt {x : ℝ} (hx : 1 < x) :
    HasDerivAt arcosh (1 / √(x^2-1)) x := by
  simpa only [one_div] using hasDerivAt_arcosh hx

/-- Exercise 8(e), by differentiating the logarithmic formula. -/
theorem hasDerivAt_artanh_open {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt artanh (1 / (1-x^2)) x := by
  have hp : 0 < (1 : ℝ)+x := by linarith [hx.1]
  have hq : 0 < (1 : ℝ)-x := sub_pos.mpr hx.2
  have hd := ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) hq.ne'
  have hd' : HasDerivAt (fun t : ℝ => (1+t)/(1-t)) (2/(1-x)^2) x := by
    convert hd using 1
    simp only [id_eq]
    ring
  have hg := (logarithmic_derivative hd' (div_pos hp hq).ne').const_mul (1/2)
  have he : artanh =ᶠ[𝓝 x] (fun u => 1/2*log ((1+u)/(1-u))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    exact artanh_eq_half_log (Ioo_subset_Icc_self hu)
  apply (hg.congr_of_eventuallyEq he).congr_deriv
  change 1/2 * ((2/(1-x)^2) / ((1+x)/(1-x))) = 1/(1-x^2)
  have hs : 1-x^2 ≠ 0 := by
    have hh := mul_pos hp hq
    nlinarith
  field_simp
  ring

/-- Exercise 9(a), stated on the principal domains. -/
theorem hyperbolic_inverse_logarithms (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    arsinh x = log (x + √(1 + x^2)) ∧
    artanh x = 1/2 * log ((1+x)/(1-x)) :=
  ⟨rfl, artanh_eq_half_log (Ioo_subset_Icc_self hx)⟩

theorem arcosh_logarithm (x : ℝ) : arcosh x = log (x + √(x^2-1)) := rfl

/-- Exercise 9(b), the inverse hyperbolic sine antiderivative. -/
theorem integral_arsinh_kernel (a b : ℝ) :
    (∫ x in a..b, 1 / √(1+x^2)) = arsinh b - arsinh a := by
  have hc : Continuous (fun x : ℝ => 1 / √(1+x^2)) :=
    continuous_const.div (by fun_prop) (fun x => (sqrt_pos.2 (by positivity)).ne')
  exact integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_arsinh_sqrt x)
    (hc.intervalIntegrable a b)

/-- Exercise 12(a). -/
theorem vanishing_small_base_power {a : ℝ} (ha : 0 < a) (h₁ : a < 1) :
    Tendsto (fun x : ℝ => a ^ x) atTop (𝓝 0) :=
  tendsto_rpow_atTop_of_base_lt_one a (by linarith) h₁

/-- Exercise 12(c). -/
theorem log_power_div_id_limit (n : ℕ) :
    Tendsto (fun x : ℝ => log x ^ n / x) atTop (𝓝 0) := by
  simpa only [one_mul, add_zero] using
    tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero

/-- Exercise 12(b), by taking the reciprocal of 12(c). -/
theorem id_div_log_power_limit (n : ℕ) :
    Tendsto (fun x : ℝ => x / log x ^ n) atTop atTop := by
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < log x ^ n / x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) _) (by linarith)
  have h := (tendsto_nhdsWithin_iff.mpr ⟨log_power_div_id_limit n, hpos⟩ :
      Tendsto (fun x : ℝ => log x ^ n / x) atTop (𝓝[>] 0))
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h

/-- Exercise 12(d), by the reciprocal substitution. -/
theorem id_mul_log_power_at_zero (n : ℕ) :
    Tendsto (fun x : ℝ => x * log x ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h := ((log_power_div_id_limit n).comp tendsto_inv_nhdsGT_zero).const_mul ((-1 : ℝ)^n)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards with x
  change (-1 : ℝ)^n * (log x⁻¹ ^ n / x⁻¹) = x * log x ^ n
  rw [Real.log_inv, _root_.neg_pow (log x) n, div_inv_eq_mul]
  have hs : (-1 : ℝ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  calc
    (-1 : ℝ)^n * (((-1)^n * log x ^ n) * x) =
        ((-1)^n * (-1)^n) * (x * log x ^ n) := by ring
    _ = _ := by rw [hs, one_mul]

/-- Exercise 12(e), using the positive-base definition of real exponentiation. -/
theorem self_power_at_zero : Tendsto (fun x : ℝ => x ^ x) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.continuous_exp.tendsto 0).comp (by
    simpa only [pow_one] using id_mul_log_power_at_zero 1)
  rw [Real.exp_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change exp (x * log x) = x ^ x
  rw [Real.rpow_def_of_pos (show 0 < x from hx), mul_comm]

/-- Exercise 16(a), the differentiability of the logarithm at one. -/
theorem log_one_add_div_limit :
    Tendsto (fun y : ℝ => log (1+y) / y) (𝓝[≠] 0) (𝓝 1) := by
  simpa only [log_one, sub_zero, inv_one, smul_eq_mul, div_eq_mul_inv, mul_comm, add_comm] using
    (hasDerivAt_log (x := 1) one_ne_zero).tendsto_slope_zero

/-- Exercise 16(b). -/
theorem mul_log_one_add_inv_limit :
    Tendsto (fun x : ℝ => x * log (1 + 1/x)) atTop (𝓝 1) :=
  tendsto_mul_log_one_add_div_atTop 1

/-- Exercise 16(c,d), covering arbitrary real parameters. -/
theorem exponential_compounding_limit (a : ℝ) :
    Tendsto (fun x : ℝ => (1+a/x)^x) atTop (𝓝 (exp a)) :=
  tendsto_one_add_div_rpow_exp a

/-- Exercise 16(e), the difference quotient for the base-b exponential. -/
theorem log_limit_via_power {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => x * (b ^ (1/x) - 1)) atTop (𝓝 (log b)) := by
  have hd := (hasDerivAt_id (0 : ℝ)).const_rpow hb
  have h := hd.tendsto_slope_zero_right.comp tendsto_inv_atTop_nhdsGT_zero
  simpa only [id_eq, rpow_zero, one_mul, inv_inv, zero_add, smul_eq_mul, one_div,
    Function.comp_def, mul_one] using h

end Spivak.Calculus.Chapter18.Exercises
end

section
open Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter18.Exercises

private theorem integratingFactor_derivative {f g : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f (f x*d) x) (hg : HasDerivAt g d x) :
    HasDerivAt (fun t => f t*Real.exp (-g t)) 0 x := by
  have h := hf.mul ((Real.hasDerivAt_exp (-g x)).comp x hg.neg)
  convert h using 1
  simp only [Function.comp_apply, Pi.neg_apply]
  ring

/-- Exercise 20(d). An integrating factor solves the variable-coefficient equation. -/
theorem exercise20d {f g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f x*deriv g x) x) :
    ∃ k : ℝ, ∀ x ∈ Ioo a b, f x = k*Real.exp (g x) := by
  have h (x : ℝ) (hx : x ∈ Ioo a b) :=
    integratingFactor_derivative (hf x hx) (hg x hx).hasDerivAt
  obtain ⟨k,hk⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo a b).isPreconnected
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv)
  refine ⟨k, fun x hx => ?_⟩
  have he := hk x hx
  rw [Real.exp_neg] at he
  exact (div_eq_iff (Real.exp_pos _).ne').mp (by simpa [div_eq_mul_inv] using he)

/-- Exercise 20(b,c), including solutions which vanish. -/
theorem exercise20bc {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (c*f x) x) :
    ∃ k : ℝ, ∀ x ∈ Ioo a b, f x = k*Real.exp (c*x) := by
  have hg (x : ℝ) : HasDerivAt (fun t : ℝ => c*t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  apply exercise20d (g := fun t => c*t) (fun x _ => (hg x).differentiableAt)
  intro x hx
  rw [(hg x).deriv, mul_comm]
  exact hf x hx

/-- Exercise 21(a). Exponential evolution from the initial amount. -/
theorem exercise21a {A : ℝ → ℝ} {c : ℝ}
    (hA : ∀ t, HasDerivAt A (c*A t) t) (t : ℝ) :
    A t = A 0*Real.exp (c*t) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => c*t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have he (x : ℝ) := integratingFactor_derivative
    (show HasDerivAt A (A x*c) x by rw [mul_comm]; exact hA x) (hd x)
  have h := is_const_of_deriv_eq_zero (fun x => (he x).differentiableAt)
    (fun x => (he x).deriv) t 0
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at h
  exact (div_eq_iff (Real.exp_pos _).ne').mp (by simpa [div_eq_mul_inv] using h)

/-- Exercise 21(b). For a negative decay rate the half-life is positive. -/
theorem exercise21b {A : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (hA : ∀ t, HasDerivAt A (c*A t) t) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t, A (t+τ) = A t/2 := by
  refine ⟨Real.log (1/2)/c, div_pos_of_neg_of_neg (Real.log_neg (by norm_num) (by norm_num)) hc,
    fun t => ?_⟩
  rw [exercise21a hA, exercise21a hA t, mul_add, Real.exp_add]
  have hcancel : c * (Real.log (1/2) / c) = Real.log (1/2) := by field_simp [hc.ne]
  rw [hcancel, Real.exp_log (by norm_num), div_eq_mul_inv]
  ring

/-- Exercise 22. Cooling relative to the ambient temperature. -/
theorem exercise22 {T : ℝ → ℝ} {c M : ℝ}
    (hT : ∀ t, HasDerivAt T (c*(T t-M)) t) (t : ℝ) :
    T t = M+(T 0-M)*Real.exp (c*t) := by
  have h := exercise21a (A := fun t => T t-M) (fun t => (hT t).sub_const M) t
  linarith only [h]

private theorem primitive_derivative {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x :=
  integral_hasDerivAt_right (hf.intervalIntegrable a x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- Exercise 23. The homogeneous Volterra integral equation has only the zero solution. -/
theorem exercise23 {f : ℝ → ℝ} (hi : ∀ a b, IntervalIntegrable f volume a b)
    (h : ∀ x, f x = ∫ t in 0..x, f t) : f = 0 := by
  have he := funext h
  have hcont : Continuous f := he.symm ▸ continuous_primitive hi 0
  have hd (x : ℝ) : HasDerivAt f (1*f x) x := by
    rw [one_mul]
    exact (primitive_derivative hcont 0 x).congr_of_eventuallyEq (Eventually.of_forall h)
  have hz : f 0 = 0 := by simpa using h 0
  funext x
  rw [exercise21a hd, hz, zero_mul]
  rfl

/-- Exercise 24(i). Evaluating at the integration base point rules out a solution. -/
theorem exercise24i : ¬ ∃ f : ℝ → ℝ, ∀ x, (∫ t in 0..x, f t) = Real.exp x := by
  rintro ⟨f,h⟩
  simpa using h 0

/-- Exercise 26. The derivative equation with a fixed integral term forces the
function to be constant. Every constant satisfies the equation. -/
theorem exercise26 {f : ℝ → ℝ} :
    (∀ t, HasDerivAt f (f t - ∫ x in (0:ℝ)..1, f x) t) ↔
      ∃ C : ℝ, f = fun _ => C := by
  constructor
  · intro hf
    let C := ∫ x in (0:ℝ)..1, f x
    let K := f 0 - C
    have h (t : ℝ) : f t = C + K * Real.exp t := by
      have hd (x : ℝ) : HasDerivAt (fun t => f t-C) (1*(f x-C)) x := by
        rw [one_mul]
        exact (hf x).sub_const C
      have he := exercise21a hd t
      simp only [one_mul] at he
      linarith only [he]
    have heq : f = fun t => C + K*Real.exp t := funext h
    have hC : C = C + K*(Real.exp 1-1) := by
      change (∫ x in (0:ℝ)..1, f x) = _
      rw [heq]
      have hc : IntervalIntegrable (fun _ : ℝ => C) volume 0 1 := intervalIntegral.intervalIntegrable_const
      have hk : IntervalIntegrable (fun t => K * Real.exp t) volume 0 1 :=
        (continuous_const.mul Real.continuous_exp).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hc hk]
      simp [intervalIntegral.integral_const_mul, integral_exp]
    have hz : K*(Real.exp 1-1) = 0 := by linarith only [hC]
    have hpos : (1:ℝ) < Real.exp 1 := by simp
    have hk : K = 0 := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hpos.ne')
    exact ⟨C, by simpa only [hk, zero_mul, add_zero] using heq⟩
  · rintro ⟨C,rfl⟩ t
    simpa using hasDerivAt_const t C

/-- Exercise 28(a,b). The integrating-factor proof handles every real constant
and in particular does not require the initial bound to be strictly positive. -/
theorem exercise28ab {f g : ℝ → ℝ} {a b C : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hg₀ : ∀ x ∈ Icc a b, 0 ≤ g x)
    (h : ∀ x ∈ Icc a b, f x ≤ C + ∫ t in a..x, f t*g t)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x ≤ C * Real.exp (∫ t in a..x, g t) := by
  let H := fun x => C + ∫ t in a..x, f t*g t
  let G := fun x => ∫ t in a..x, g t
  let W := fun x => H x*Real.exp (-G x)
  have hH (t : ℝ) : HasDerivAt H (f t*g t) t :=
    (primitive_derivative (hf.mul hg) a t).const_add C
  have hG (t : ℝ) : HasDerivAt G (g t) t := primitive_derivative hg a t
  have hW (t : ℝ) : HasDerivAt W ((f t-H t)*g t*Real.exp (-G t)) t := by
    convert (hH t).mul ((Real.hasDerivAt_exp (-G t)).comp t (hG t).neg) using 1
    simp only [Function.comp_apply, Pi.neg_apply]
    ring
  have hwc : Continuous W := continuous_iff_continuousAt.mpr (fun t => (hW t).continuousAt)
  have hanti : AntitoneOn W (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hwc.continuousOn
      (fun t _ => (hW t).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hW t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h t (Ioo_subset_Icc_self ht)))
        (hg₀ t (Ioo_subset_Icc_self ht))) (Real.exp_nonneg _)
  have hw : W x ≤ W a := hanti ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1
  have hwa : W a = C := by simp [W,H,G]
  rw [hwa] at hw
  change H x * Real.exp (-G x) ≤ C at hw
  rw [Real.exp_neg, ← div_eq_mul_inv] at hw
  exact (h x hx).trans ((div_le_iff₀ (Real.exp_pos _)).mp hw)

/-- Exercise 28(c). Zero initial data for a homogeneous scalar ODE. -/
theorem exercise28c {f g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ x, HasDerivAt f (g x*f x) x) (h0 : f 0 = 0) : f = 0 := by
  let G := fun x => ∫ t in (0:ℝ)..x, g t
  have h (x : ℝ) := integratingFactor_derivative
    (show HasDerivAt f (f x*g x) x by rw [mul_comm]; exact hf x)
    (show HasDerivAt G (g x) x from primitive_derivative hg 0 x)
  funext x
  have he := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) x 0
  simpa [h0, (Real.exp_pos (-G x)).ne'] using he

/-- Exercise 29(a). The polynomial through degree n lies below exp on the nonnegative ray. -/
theorem exercise29a {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), x^i / (i.factorial : ℝ)) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx (n+1)

/-- Exercise 29(b). The single term of degree n+1 gives a linear lower bound
on the ratio, which tends to infinity. -/
theorem exercise29b (n : ℕ) :
    Tendsto (fun x : ℝ => Real.exp x / x^n) atTop atTop := by
  have h : Tendsto (fun x : ℝ => x / ((n+1).factorial : ℝ)) atTop atTop :=
    (tendsto_id (α := ℝ)).atTop_div_const (by positivity)
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  apply (le_div_iff₀ (pow_pos hx _)).mpr
  have he : x / ((n+1).factorial : ℝ)*x^n = x^(n+1)/((n+1).factorial : ℝ) := by
    rw [pow_succ]
    ring
  rw [he]
  exact Real.pow_div_factorial_le_exp x hx.le (n+1)

/-- Exercise 32(d), positive direction. -/
theorem exercise32d :
    Tendsto (fun x : ℝ => (1 + 1/x)^x) atTop (𝓝 (Real.exp 1)) :=
  Real.tendsto_one_add_div_rpow_exp 1

/-- Exercise 34(a). The derivative determining the shape of log x / x. -/
theorem exercise34a {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.log y / y) ((1-Real.log x)/x^2) x := by
  have h := (Real.hasDerivAt_log hx.ne').div (hasDerivAt_id x) hx.ne'
  convert h using 1
  simp [hx.ne']

/-- Exercise 35(a). The convexity and concavity statements, in their strict forms. -/
theorem exercise35a :
    StrictConvexOn ℝ univ Real.exp ∧ StrictConcaveOn ℝ (Ioi 0) Real.log :=
  ⟨strictConvexOn_exp, strictConcaveOn_log_Ioi⟩

/-- Exercise 35(b). The non-strict inequality includes equality for equal inputs. -/
theorem exercise35b {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ^ w i ≤ ∑ i ∈ s, w i*z i :=
  Real.geom_mean_le_arith_mean_weighted s w z hw hs hz

/-- The strict version of Exercise 35(b) holds precisely when the inputs differ. -/
theorem exercise35b_strict_iff {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hs : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, 0 ≤ z i) :
    (∏ i ∈ s, z i ^ w i < ∑ i ∈ s, w i*z i) ↔ ∃ j ∈ s, ∃ k ∈ s, z j ≠ z k :=
  Real.geom_mean_lt_arith_mean_weighted_iff_of_pos s w z hw hs hz

end Spivak.Calculus.Chapter18.Exercises
end

section
open Real Set Filter
open scoped Topology BigOperators

namespace Spivak.Calculus.Chapter18.Exercises

private theorem ode_exp_unique {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f x) x) (x : ℝ) :
    f x = f 0 * exp x := by
  have hd (t : ℝ) : HasDerivAt (fun y => f y * exp (-y)) 0 t := by
    have h := (hf t).mul ((hasDerivAt_neg t).exp)
    convert h using 1
    ring
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) x 0
  simp only [neg_zero, exp_zero, mul_one, exp_neg] at he
  have h : f x / exp x = f 0 := by rwa [div_eq_mul_inv]
  have h' := (div_eq_iff (exp_pos x).ne').mp h
  exact h'

/-- Exercise 37. The differential and multiplicative equations together
select the exponential function or the zero function. -/
theorem exercise37 {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f x) x) (hm : ∀ x y, f (x+y) = f x * f y) :
    f = exp ∨ f = 0 := by
  have h₀ := hm 0 0
  rw [zero_add] at h₀
  have h : f 0 * (f 0 - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with hz | ho
  · right
    funext x
    simpa [hz] using ode_exp_unique hf x
  · left
    funext x
    simpa [sub_eq_zero.mp ho] using ode_exp_unique hf x

private theorem additive_continuous_linear {f : ℝ → ℝ}
    (hc : Continuous f) (ha : ∀ x y, f (x+y) = f x + f y) (x : ℝ) :
    f x = x * f 1 := by
  let F : ℝ →+ ℝ := AddMonoidHom.mk' f ha
  let L := F.toRealLinearMap hc
  have h := L.map_smul x (1 : ℝ)
  simpa only [smul_eq_mul, mul_one, L, AddMonoidHom.coe_toRealLinearMap, F] using h

/-- Exercise 38. Continuous multiplicative solutions of the additive
functional equation are zero or powers of their value at one. -/
theorem exercise38 {f : ℝ → ℝ} (hc : Continuous f)
    (hm : ∀ x y, f (x+y) = f x * f y) :
    f = 0 ∨ ∀ x, f x = f 1 ^ x := by
  by_cases hz : f 0 = 0
  · left
    funext x
    simpa [hz] using hm x 0
  · right
    have h₀ : f 0 = 1 := by
      have h := hm 0 0
      rw [zero_add] at h
      have he : f 0 * (f 0 - 1) = 0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hz)
    have hn (x : ℝ) : f x ≠ 0 := by
      intro hx
      have he := hm x (-x)
      rw [add_neg_cancel, h₀, hx, zero_mul] at he
      norm_num at he
    have hp (x : ℝ) : 0 < f x := by
      have he := hm (x/2) (x/2)
      rw [add_halves] at he
      rw [he, ← pow_two]
      exact sq_pos_of_ne_zero (hn _)
    have hl : Continuous (fun x => log (f x)) := hc.log hn
    have ha (x y : ℝ) : log (f (x+y)) = log (f x) + log (f y) := by
      rw [hm, log_mul (hn _) (hn _)]
    intro x
    have h := additive_continuous_linear hl ha x
    rw [← exp_log (hp x), h, rpow_def_of_pos (hp 1), mul_comm]

/-- Exercise 39. A continuous logarithmic character on the positive reals
is a multiple of the natural logarithm (the multiplier may be zero). -/
theorem exercise39 {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    (ha : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y)
    {x : ℝ} (hx : 0 < x) : f x = f (exp 1) * log x := by
  have hg : Continuous (fun y => f (exp y)) :=
    continuousOn_univ.mp (hc.comp continuous_exp.continuousOn (fun y _ => exp_pos y))
  have hadd (u v : ℝ) : f (exp (u+v)) = f (exp u) + f (exp v) := by
    rw [exp_add, ha _ _ (exp_pos _) (exp_pos _)]
  simpa only [exp_log hx, mul_comm] using additive_continuous_linear hg hadd (log x)

/-- Exercise 42(a). A real characteristic root supplies an exponential
solution of the corresponding homogeneous differential equation. -/
theorem exercise42a {n : ℕ} (a : ℕ → ℝ) (α : ℝ)
    (ha : (∑ k ∈ Finset.range (n+1), a k * α^k) = 0) (x : ℝ) :
    (∑ k ∈ Finset.range (n+1), a k * iteratedDeriv k (fun t => exp (α*t)) x) = 0 := by
  have h (k : ℕ) : iteratedDeriv k (fun t => exp (α*t)) = fun t => α^k * exp (α*t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have hd := ((((hasDerivAt_id t).const_mul α).exp).const_mul (α^k))
      convert hd.deriv using 1
      simp only [pow_succ, id_eq]
      ring
  simp_rw [h, ← mul_assoc, ← Finset.sum_mul, ha, zero_mul]

/-- Exercise 42(d). Finite linear combinations of smooth solutions
remain solutions of the same linear homogeneous equation. -/
theorem exercise42d {ι : Type*} (I : Finset ι) {n : ℕ}
    (a : ℕ → ℝ) (c : ι → ℝ) (f : ι → ℝ → ℝ)
    (hs : ∀ i ∈ I, ContDiff ℝ n (f i))
    (h : ∀ i ∈ I, ∀ x : ℝ,
      (∑ k ∈ Finset.range (n+1), a k * iteratedDeriv k (f i) x) = 0)
    (x : ℝ) :
    (∑ k ∈ Finset.range (n+1), a k *
      iteratedDeriv k (fun t => ∑ i ∈ I, c i * f i t) x) = 0 := by
  have hd (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      iteratedDeriv k (fun t => ∑ i ∈ I, c i * f i t) x =
        ∑ i ∈ I, c i * iteratedDeriv k (f i) x := by
    have hs' (i : ι) (hi : i ∈ I) : ContDiffAt ℝ (k : ℕ) (fun t => c i * f i t) x := by
      have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hc : ContDiff ℝ (k : ℕ) (f i) := (hs i hi).of_le (by exact_mod_cast hk')
      exact (contDiff_const.mul hc).contDiffAt
    rw [iteratedDeriv_fun_sum (f := fun i t => c i * f i t) hs']
    apply Finset.sum_congr rfl
    intro i _
    exact iteratedDeriv_const_mul_field (n := k) (c i) (f i)
  calc
    _ = ∑ k ∈ Finset.range (n+1), ∑ i ∈ I,
        c i * (a k * iteratedDeriv k (f i) x) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hd k hk, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i ∈ I, c i * ∑ k ∈ Finset.range (n+1), a k * iteratedDeriv k (f i) x := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun i hi => by rw [h i hi x, mul_zero]

/-- Exercise 43(a). The second-order equation preserves the difference
of the squares of the position and its derivative. -/
theorem exercise43_energy {f v : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, HasDerivAt v (f x) x) (x : ℝ) :
    f x^2 - v x^2 = f 0^2 - v 0^2 := by
  have hd (t : ℝ) : HasDerivAt (fun y => f y^2 - v y^2) 0 t := by
    convert ((hf t).pow 2).sub ((hv t).pow 2) using 1
    norm_num
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) x 0

/-- Exercise 44(a). Solve the second-order equation by applying the
first-order result to the sum and difference of the two unknowns. -/
theorem exercise44a {f v : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, HasDerivAt v (f x) x) (x : ℝ) :
    f x = ((f 0 + v 0)/2) * exp x + ((f 0 - v 0)/2) * exp (-x) := by
  have hp (t : ℝ) : HasDerivAt (fun y => f y + v y) (f t + v t) t := by
    convert (hf t).add (hv t) using 1
    ring
  have hm (t : ℝ) : HasDerivAt (fun y => f (-y) - v (-y)) (f (-t)-v (-t)) t := by
    convert ((hf (-t)).sub (hv (-t))).comp t (hasDerivAt_neg t) using 1
    ring
  have h₁ := ode_exp_unique hp x
  have h₂ := ode_exp_unique hm (-x)
  simp only [neg_neg, neg_zero] at h₂
  linarith only [h₁,h₂]

/-- Exercise 43. Zero initial data give the zero solution. -/
theorem exercise43_zero_solution {f v : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, HasDerivAt v (f x) x)
    (hf₀ : f 0 = 0) (hv₀ : v 0 = 0) : f = 0 := by
  funext x
  simpa only [hf₀, hv₀, zero_add, sub_self, zero_div, zero_mul] using exercise44a hf hv x

/-- Exercise 44(b). The same solution expressed in the hyperbolic basis. -/
theorem exercise44b {f v : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, HasDerivAt v (f x) x) (x : ℝ) :
    f x = v 0 * sinh x + f 0 * cosh x := by
  rw [exercise44a hf hv x, sinh_eq, cosh_eq]
  ring

/-- Exercise 46(a). A nonzero solution of the first-order equation
does not vanish anywhere. -/
theorem exercise46a {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f x) x) (hne : ∃ x, f x ≠ 0) (x : ℝ) :
    f x ≠ 0 := by
  obtain ⟨y,hy⟩ := hne
  have h₀ : f 0 ≠ 0 := by
    intro h
    exact hy (by simp [ode_exp_unique hf y, h])
  rw [ode_exp_unique hf x]
  exact mul_ne_zero h₀ (exp_pos x).ne'

/-- Exercise 46(b–d). The normalized solution is multiplicative under
addition and has a differentiable inverse on the positive half-line. -/
theorem exercise46_normalized {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f x) x) (hf₀ : f 0 = 1) :
    Function.Injective f ∧ (∀ x y, f (x+y) = f x * f y) ∧
      (∀ x, log (f x) = x) ∧
      ∀ y, 0 < y → f (log y) = y ∧ HasDerivAt log (1/y) y := by
  have h : f = exp := funext fun x => by simpa only [hf₀, one_mul] using ode_exp_unique hf x
  subst f
  exact ⟨exp_injective, exp_add, log_exp, fun y hy => ⟨exp_log hy,
    by simpa only [one_div] using hasDerivAt_log hy.ne'⟩⟩

/-- Exercise 47(b). Adding a slower growing summand does not change
the asymptotic leading term. -/
theorem exercise47b {f g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hfg : Tendsto (fun x => f x / g x) atTop atTop) :
    Tendsto (fun x => (f x+g x)/f x) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x => g x / f x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hfg
  have hposg := hg.eventually_gt_atTop (0 : ℝ)
  have hposfg := hfg.eventually_gt_atTop (0 : ℝ)
  have hh : Tendsto (fun x => 1 + g x / f x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hinv
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [hposg, hposfg] with x hx hy
  have hf : 0 < f x := (div_pos_iff_of_pos_right hx).mp hy
  rw [add_div, div_self hf.ne']

end Spivak.Calculus.Chapter18.Exercises
end
