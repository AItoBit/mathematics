import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected results from Chapter 2 of Boyce, DiPrima, and Meade. -/

open Filter Set MeasureTheory
open scoped Topology Interval NNReal

namespace Boyce.Chapter02

theorem primitive_derivative {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in a..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem integrating_factor_identity {p q y A : ℝ → ℝ} {t : ℝ}
    (hA : HasDerivAt A (p t) t) (hy : HasDerivAt y (q t - p t * y t) t) :
    HasDerivAt (fun s ↦ Real.exp (A s) * y s) (Real.exp (A t) * q t) t := by
  convert hA.exp.mul hy using 1
  ring

/-- Continuous coefficients give a unique solution on the entire real line. -/
theorem linear_ivp_global {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (t₀ y₀ : ℝ) :
    ∃! y : ℝ → ℝ, y t₀ = y₀ ∧ ∀ t, HasDerivAt y (q t - p t * y t) t := by
  let A : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, p s
  have hA (t : ℝ) : HasDerivAt A (p t) t := primitive_derivative hp t₀ t
  let g : ℝ → ℝ := fun t ↦ Real.exp (A t) * q t
  have hg : Continuous g := (Real.continuous_exp.comp
    (continuous_iff_continuousAt.mpr fun t ↦ (hA t).continuousAt)).mul hq
  let B : ℝ → ℝ := fun t ↦ y₀ + ∫ s in t₀..t, g s
  have hB (t : ℝ) : HasDerivAt B (g t) t := (primitive_derivative hg t₀ t).const_add y₀
  let y : ℝ → ℝ := fun t ↦ Real.exp (-A t) * B t
  have hy₀ : y t₀ = y₀ := by simp [y, B, A]
  have hy (t : ℝ) : HasDerivAt y (q t - p t * y t) t := by
    change HasDerivAt (fun t ↦ Real.exp (-A t) * B t) _ t
    convert ((hA t).neg.exp).mul (hB t) using 1
    dsimp [g, y]
    rw [show Real.exp (-A t) * (Real.exp (A t) * q t) = q t by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] ]
    ring
  refine ⟨y, ⟨hy₀, hy⟩, ?_⟩
  intro z hz
  let w : ℝ → ℝ := fun t ↦ Real.exp (A t) * (z t - y t)
  have hw (t : ℝ) : HasDerivAt w 0 t := by
    have h := (hA t).exp.mul ((hz.2 t).sub (hy t))
    change HasDerivAt w _ t at h
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  funext t
  have ht := is_const_of_deriv_eq_zero (fun s ↦ (hw s).differentiableAt)
    (fun s ↦ (hw s).deriv) t t₀
  have hz' : Real.exp (A t) * (z t - y t) = 0 := by
    simpa [w, hz.1, hy₀] using ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (Real.exp_ne_zero _))

/-- Chain-rule step in separation of variables, with the primitive supplied. -/
theorem separation_identity {f H y : ℝ → ℝ} {t : ℝ} {g : ℝ → ℝ}
    (hH : HasDerivAt H (g (y t)) (y t)) (hy : HasDerivAt y (f t / g (y t)) t)
    (hg : g (y t) ≠ 0) :
    HasDerivAt (fun s ↦ H (y s)) (f t) t := by
  have hh := hH.comp t hy
  change HasDerivAt (fun s ↦ H (y s)) _ t at hh
  convert hh using 1
  field_simp

/-- The equal-inflow and equal-outflow tank example, with volume 100 and inlet concentration 1/4. -/
theorem salt_mixing_solution (r q₀ : ℝ) :
    (25 + (q₀ - 25) * Real.exp (-(r / 100) * 0)) = q₀ ∧
      ∀ t, HasDerivAt (fun s ↦ 25 + (q₀ - 25) * Real.exp (-(r / 100) * s))
        (r / 4 - r / 100 * (25 + (q₀ - 25) * Real.exp (-(r / 100) * t))) t := by
  refine ⟨by simp, fun t ↦ ?_⟩
  have hexp := ((hasDerivAt_id t).const_mul (-(r / 100))).exp
  have ht := (hexp.const_mul (q₀ - 25)).const_add 25
  change HasDerivAt (fun s ↦ 25 + (q₀ - 25) * Real.exp (-(r / 100) * s)) _ t at ht
  convert ht using 1
  simp only [id_eq]
  ring

theorem continuously_compounded_balance (r s₀ t : ℝ) :
    HasDerivAt (fun u ↦ s₀ * Real.exp (r * u)) (r * (s₀ * Real.exp (r * t))) t := by
  have ht := (((hasDerivAt_id t).const_mul r).exp).const_mul s₀
  change HasDerivAt (fun u ↦ s₀ * Real.exp (r * u)) _ t at ht
  convert ht using 1
  simp only [id_eq]
  ring

theorem solution_integral_equation {v : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (v t (y t)) t) (hc : Continuous (fun t ↦ v t (y t)))
    (t₀ t : ℝ) :
    y t = y t₀ + ∫ s in t₀..t, v s (y s) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hy s)
    (hc.intervalIntegrable t₀ t)]
  ring

theorem integral_equation_solution {v : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {t₀ y₀ : ℝ}
    (hc : Continuous (fun t ↦ v t (y t)))
    (h : ∀ t, y t = y₀ + ∫ s in t₀..t, v s (y s)) :
    y t₀ = y₀ ∧ ∀ t, HasDerivAt y (v t (y t)) t := by
  refine ⟨by simpa using h t₀, ?_⟩
  intro t
  have he : y = fun t ↦ y₀ + ∫ s in t₀..t, v s (y s) := funext h
  have hderiv := (primitive_derivative hc t₀ t).const_add y₀
  change HasDerivAt (fun t ↦ y₀ + ∫ s in t₀..t, v s (y s)) _ t at hderiv
  rw [← he] at hderiv
  exact hderiv

theorem picard_lindelof_existence {f : ℝ → ℝ → ℝ} {a b x₀ : ℝ}
    {t₀ : Icc a b} {r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ r 0 L K) :
    ∃ y : ℝ → ℝ, y t₀ = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t :=
  hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem nonlinear_local_uniqueness {v : ℝ → ℝ → ℝ} {y z : ℝ → ℝ}
    {t₀ : ℝ} {K : ℝ≥0} {S : ℝ → Set ℝ}
    (hv : ∀ᶠ t in 𝓝 t₀, LipschitzOnWith K (v t) (S t))
    (hy : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (v t (y t)) t ∧ y t ∈ S t)
    (hz : ∀ᶠ t in 𝓝 t₀, HasDerivAt z (v t (z t)) t ∧ z t ∈ S t)
    (h₀ : y t₀ = z t₀) :
    y =ᶠ[𝓝 t₀] z :=
  ODE_solution_unique_of_eventually hv hy hz h₀

theorem logistic_equilibria {r K p : ℝ} (hr : r ≠ 0) (hK : K ≠ 0) :
    r * p * (1 - p / K) = 0 ↔ p = 0 ∨ p = K := by
  rw [mul_eq_zero, mul_eq_zero, or_iff_right_of_imp (fun h ↦ (hr h).elim)]
  have he : 1 - p / K = 0 ↔ p = K := by
    rw [sub_eq_zero, eq_comm, div_eq_iff hK, one_mul]
  rw [he]

theorem logistic_positive_between {r K p : ℝ} (hr : 0 < r) (hp : 0 < p) (hpK : p < K) :
    0 < r * p * (1 - p / K) :=
  mul_pos (mul_pos hr hp) (sub_pos.mpr ((div_lt_one (hp.trans hpK)).mpr hpK))

theorem logistic_negative_above {r K p : ℝ} (hr : 0 < r) (hK : 0 < K) (hp : K < p) :
    r * p * (1 - p / K) < 0 :=
  mul_neg_of_pos_of_neg (mul_pos hr (hK.trans hp))
    (sub_neg.mpr ((one_lt_div hK).mpr hp))

/-- An exact differential vanishes along a solution curve. -/
theorem exact_equation_derivative {Φ : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    {y : ℝ → ℝ} {t w : ℝ} (hΦ : HasFDerivAt Φ L (t, y t))
    (hy : HasDerivAt y w t) (h : L (1, w) = 0) :
    HasDerivAt (fun s ↦ Φ (s, y s)) 0 t := by
  have hh := hΦ.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hy)
  rw [h] at hh
  exact hh

/-- Forward Euler with equally spaced time nodes. -/
noncomputable def euler (f : ℝ → ℝ → ℝ) (t₀ h y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | n + 1 => let y := euler f t₀ h y₀ n; y + h * f (t₀ + n * h) y

theorem euler_initial (f : ℝ → ℝ → ℝ) (t₀ h y₀ : ℝ) :
    euler f t₀ h y₀ 0 = y₀ := rfl

theorem euler_linear (a t₀ h y₀ : ℝ) (n : ℕ) :
    euler (fun _ y ↦ a * y) t₀ h y₀ n = (1 + h * a)^n * y₀ := by
  induction n with
  | zero => simp [euler]
  | succ n ih =>
    rw [euler, ih, pow_succ]
    ring

theorem affine_difference_closed_form {a b : ℝ} (ha : a ≠ 1) {y : ℕ → ℝ}
    (h : ∀ n, y (n + 1) = a * y n + b) (n : ℕ) :
    y n = b / (1 - a) + (y 0 - b / (1 - a)) * a^n := by
  have hd : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have he : a * (b / (1 - a)) + b = b / (1 - a) := by field_simp; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih, pow_succ]
    linear_combination he

theorem additive_difference_closed_form {b : ℝ} {y : ℕ → ℝ}
    (h : ∀ n, y (n + 1) = y n + b) (n : ℕ) :
    y n = y 0 + (n : ℝ) * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih, Nat.cast_succ]
    ring

end Boyce.Chapter02
