import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Selected results from Chapter 6 of Boyce, DiPrima, and Meade. -/

open Filter Set MeasureTheory Asymptotics
open scoped Topology Interval

namespace Boyce.Chapter06

/-- The real unilateral Laplace transform. Integrability is tracked separately. -/
noncomputable def laplace (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-s*t) * f t

abbrev LaplaceIntegrable (f : ℝ → ℝ) (s : ℝ) : Prop :=
  IntegrableOn (fun t ↦ Real.exp (-s*t) * f t) (Ioi 0)

theorem laplace_of_exponential_order {f : ℝ → ℝ} {a s : ℝ}
    (hl : LocallyIntegrableOn f (Ici 0))
    (hf : f =O[atTop] fun t ↦ Real.exp (a*t)) (h : a < s) :
    LaplaceIntegrable f s :=
  (integrableOn_exp_neg_mul_of_isBigO_exp hl hf h).mono_set Ioi_subset_Ici_self

theorem laplace_as_improper_integral {f : ℝ → ℝ} {s : ℝ} (hf : LaplaceIntegrable f s) :
    Tendsto (fun b ↦ ∫ t in 0..b, Real.exp (-s*t) * f t) atTop (𝓝 (laplace f s)) :=
  intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id

theorem laplace_add {f g : ℝ → ℝ} {s : ℝ}
    (hf : LaplaceIntegrable f s) (hg : LaplaceIntegrable g s) :
    laplace (fun t ↦ f t + g t) s = laplace f s + laplace g s := by
  simp only [laplace, mul_add]
  exact integral_add hf hg

theorem laplace_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    laplace (fun t ↦ c * f t) s = c * laplace f s := by
  unfold laplace
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ by ring

theorem laplace_frequency_shift (f : ℝ → ℝ) (a s : ℝ) :
    laplace (fun t ↦ Real.exp (a*t) * f t) s = laplace f (s-a) := by
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ by
    change Real.exp (-s*t) * (Real.exp (a*t) * f t) = Real.exp (-(s-a)*t) * f t
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

theorem laplace_one {s : ℝ} (hs : 0 < s) : laplace (fun _ ↦ 1) s = 1/s := by
  simpa [laplace] using integral_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hs) 0

theorem laplace_exponential {a s : ℝ} (hs : a < s) :
    laplace (fun t ↦ Real.exp (a*t)) s = 1/(s-a) := by
  have h := laplace_frequency_shift (fun _ ↦ 1) a s
  simpa only [mul_one] using h.trans (laplace_one (sub_pos.mpr hs))

/-- The step is taken on the open half-line. Its endpoint value does not affect the integral. -/
noncomputable def step (c : ℝ) : ℝ → ℝ := (Ioi c).indicator (fun _ ↦ 1)

theorem laplace_step {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    laplace (step c) s = Real.exp (-s*c) / s := by
  have h : (fun t ↦ Real.exp (-s*t) * step c t) =
      (Ioi c).indicator (fun t ↦ Real.exp (-s*t)) := by
    funext t
    by_cases ht : t ∈ Ioi c <;> simp [step, ht]
  rw [laplace, h, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hc)]
  simpa using integral_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hs) c

/-- Delay a causal input by c, with the endpoint immaterial to the transform. -/
noncomputable def delay (c : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (Ioi c).indicator (fun t ↦ f (t-c))

theorem laplace_delay {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) (s : ℝ) :
    laplace (delay c f) s = Real.exp (-s*c) * laplace f s := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-s*t) * f t
  have A : MeasurableEmbedding (fun t : ℝ ↦ t + (-c)) :=
    (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hm := A.setIntegral_map (μ := volume) F (Ioi (0 : ℝ))
  rw [map_add_right_eq_self] at hm
  have hp : (fun t : ℝ ↦ t + (-c)) ⁻¹' Ioi (0 : ℝ) = Ioi c := by
    ext t
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hp] at hm
  have hw : (fun t ↦ Real.exp (-s*t) * delay c f t) =
      (Ioi c).indicator (fun t ↦ Real.exp (-s*c) * F (t + (-c))) := by
    funext t
    by_cases ht : t ∈ Ioi c
    · simp only [delay, indicator_of_mem ht, F, ← sub_eq_add_neg]
      rw [← mul_assoc, ← Real.exp_add, show -s*c + -s*(t-c) = -s*t by ring]
    · simp [delay, ht]
  rw [laplace, hw, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hc), integral_const_mul, ← hm]
  rfl

/-- Unit impulse as a point mass, including an impulse at zero. -/
theorem laplace_dirac (c s : ℝ) :
    (∫ t, Real.exp (-s*t) ∂Measure.dirac c) = Real.exp (-s*c) :=
  integral_dirac _ _

theorem laplace_derivative {f f' : ℝ → ℝ} {s : ℝ}
    (hd : ∀ t ∈ Ici 0, HasDerivAt f (f' t) t)
    (hf : LaplaceIntegrable f s) (hf' : LaplaceIntegrable f' s) :
    laplace f' s = s * laplace f s - f 0 := by
  have hder (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivAt (fun x ↦ Real.exp (-s*x) * f x)
        (Real.exp (-s*t) * f' t - s * (Real.exp (-s*t) * f t)) t := by
    have h := (((hasDerivAt_id t).const_mul (-s)).exp).mul (hd t ht)
    change HasDerivAt (fun x ↦ Real.exp (-s*x) * f x) _ t at h
    convert h using 1
    simp only [id_eq]
    ring
  have hi : IntegrableOn (fun t ↦ Real.exp (-s*t) * f' t -
      s * (Real.exp (-s*t) * f t)) (Ioi 0) := hf'.sub (hf.const_mul s)
  have hz := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun t (ht : t ∈ Ioi 0) ↦ hder t ht.out.le) hi hf
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hder hi hz
  rw [integral_sub hf' (hf.const_mul s), integral_const_mul] at h
  simp only [mul_zero, Real.exp_zero, one_mul, zero_sub] at h
  unfold laplace
  linarith

theorem laplace_second_derivative {f f' f'' : ℝ → ℝ} {s : ℝ}
    (hd : ∀ t ∈ Ici 0, HasDerivAt f (f' t) t)
    (hd' : ∀ t ∈ Ici 0, HasDerivAt f' (f'' t) t)
    (hf : LaplaceIntegrable f s) (hf' : LaplaceIntegrable f' s)
    (hf'' : LaplaceIntegrable f'' s) :
    laplace f'' s = s^2 * laplace f s - s * f 0 - f' 0 := by
  rw [laplace_derivative hd' hf' hf'', laplace_derivative hd hf hf']
  ring

theorem laplace_integrable_const_mul {f : ℝ → ℝ} {s : ℝ}
    (hf : LaplaceIntegrable f s) (c : ℝ) : LaplaceIntegrable (fun t ↦ c * f t) s := by
  have he : (fun t ↦ Real.exp (-s*t) * (c * f t)) =
      fun t ↦ c * (Real.exp (-s*t) * f t) := by
    funext t
    ring
  show IntegrableOn (fun t ↦ Real.exp (-s*t) * (c * f t)) (Ioi 0)
  rw [he]
  exact hf.const_mul c

theorem laplace_integrable_add {f g : ℝ → ℝ} {s : ℝ}
    (hf : LaplaceIntegrable f s) (hg : LaplaceIntegrable g s) :
    LaplaceIntegrable (fun t ↦ f t + g t) s := by
  have he : (fun t ↦ Real.exp (-s*t) * (f t + g t)) =
      (fun t ↦ Real.exp (-s*t) * f t) + (fun t ↦ Real.exp (-s*t) * g t) := by
    funext t
    exact mul_add _ _ _
  show IntegrableOn (fun t ↦ Real.exp (-s*t) * (f t + g t)) (Ioi 0)
  rw [he]
  exact hf.add hg

/-- Transform the initial-value equation y'' + a y' + b y = g. -/
theorem laplace_second_order_equation {f f' f'' g : ℝ → ℝ} {a b s : ℝ}
    (hd : ∀ t ∈ Ici 0, HasDerivAt f (f' t) t)
    (hd' : ∀ t ∈ Ici 0, HasDerivAt f' (f'' t) t)
    (hf : LaplaceIntegrable f s) (hf' : LaplaceIntegrable f' s)
    (hf'' : LaplaceIntegrable f'' s) (he : ∀ t > 0, f'' t + a * f' t + b * f t = g t) :
    (s^2 + a*s + b) * laplace f s = laplace g s + (s+a)*f 0 + f' 0 := by
  have hc : laplace (fun t ↦ f'' t + a * f' t + b * f t) s = laplace g s := by
    unfold laplace
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact congrArg (fun w ↦ Real.exp (-s*t) * w) (he t ht)
  rw [laplace_add (laplace_integrable_add hf'' (laplace_integrable_const_mul hf' a))
      (laplace_integrable_const_mul hf b),
    laplace_add hf'' (laplace_integrable_const_mul hf' a),
    laplace_const_mul, laplace_const_mul,
    laplace_second_derivative hd hd' hf hf' hf'', laplace_derivative hd hf hf'] at hc
  linear_combination hc

/-- Real causal convolution at positive times (the value at zero is zero). -/
noncomputable def causalConvolution (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in 0..t, f u * g (t-u)

theorem laplace_convolution {f g : ℝ → ℝ} {s : ℝ}
    (hf : LaplaceIntegrable f s) (hg : LaplaceIntegrable g s) :
    laplace (causalConvolution f g) s = laplace f s * laplace g s := by
  have hc := integral_posConvolution hf hg (ContinuousLinearMap.mul ℝ ℝ)
  change (∫ x in Ioi (0 : ℝ), ∫ t in 0..x,
    (Real.exp (-s*t) * f t) * (Real.exp (-s*(x-t)) * g (x-t))) =
    (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * f x) *
      (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * g x) at hc
  unfold laplace causalConvolution
  rw [← hc]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  change Real.exp (-s*x) * (∫ t in 0..x, f t * g (x-t)) =
    ∫ t in 0..x, (Real.exp (-s*t) * f t) * (Real.exp (-s*(x-t)) * g (x-t))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change Real.exp (-s*x) * (f t * g (x-t)) =
    (Real.exp (-s*t) * f t) * (Real.exp (-s*(x-t)) * g (x-t))
  rw [show (Real.exp (-s*t) * f t) * (Real.exp (-s*(x-t)) * g (x-t)) =
    (Real.exp (-s*t) * Real.exp (-s*(x-t))) * (f t * g (x-t)) by ring,
    ← Real.exp_add, show -s*t + -s*(x-t) = -s*x by ring]

end Boyce.Chapter06
