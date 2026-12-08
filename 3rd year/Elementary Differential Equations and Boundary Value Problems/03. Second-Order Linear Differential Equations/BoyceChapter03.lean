import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Selected results from Chapter 3 of Boyce, DiPrima, and Meade. -/

open Filter Set MeasureTheory
open scoped Interval Topology

namespace Boyce.Chapter03

/-- The equation y'' + p y' + q y = g, with velocity stored explicitly. -/
def Solves (p q g y v : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt y (v t) t) ∧
  (∀ t, HasDerivAt v (g t - p t * v t - q t * y t) t)

noncomputable def wronskian (y₁ v₁ y₂ v₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₁ t * v₂ t - v₁ t * y₂ t

theorem superposition {p q g₁ g₂ y₁ v₁ y₂ v₂ : ℝ → ℝ}
    (h₁ : Solves p q g₁ y₁ v₁) (h₂ : Solves p q g₂ y₂ v₂) (a b : ℝ) :
    Solves p q (fun t ↦ a * g₁ t + b * g₂ t)
      (fun t ↦ a * y₁ t + b * y₂ t) (fun t ↦ a * v₁ t + b * v₂ t) := by
  refine ⟨fun t ↦ ((h₁.1 t).const_mul a).add ((h₂.1 t).const_mul b), fun t ↦ ?_⟩
  convert ((h₁.2 t).const_mul a).add ((h₂.2 t).const_mul b) using 1
  ring

theorem difference_of_particular_solutions {p q g y₁ v₁ y₂ v₂ : ℝ → ℝ}
    (h₁ : Solves p q g y₁ v₁) (h₂ : Solves p q g y₂ v₂) :
    Solves p q (fun _ ↦ 0) (fun t ↦ y₁ t - y₂ t) (fun t ↦ v₁ t - v₂ t) := by
  refine ⟨fun t ↦ (h₁.1 t).sub (h₂.1 t), fun t ↦ ?_⟩
  convert (h₁.2 t).sub (h₂.2 t) using 1
  ring

theorem characteristic_root_solution {p q r : ℝ} (hr : r^2 + p*r + q = 0) :
    Solves (fun _ ↦ p) (fun _ ↦ q) (fun _ ↦ 0)
      (fun t ↦ Real.exp (r*t)) (fun t ↦ r * Real.exp (r*t)) := by
  have he (t : ℝ) : HasDerivAt (fun s ↦ Real.exp (r*s)) (r * Real.exp (r*t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
  refine ⟨he, fun t ↦ ?_⟩
  convert (he t).const_mul r using 1
  linear_combination -Real.exp (r*t) * hr

theorem repeated_root_solution {p q r : ℝ}
    (hr : r^2 + p*r + q = 0) (hd : 2*r + p = 0) :
    Solves (fun _ ↦ p) (fun _ ↦ q) (fun _ ↦ 0)
      (fun t ↦ t * Real.exp (r*t)) (fun t ↦ (1+r*t) * Real.exp (r*t)) := by
  have he (t : ℝ) : HasDerivAt (fun s ↦ Real.exp (r*s)) (r * Real.exp (r*t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
  constructor
  · intro t
    have ht := (hasDerivAt_id t).mul (he t)
    change HasDerivAt (fun t ↦ t * Real.exp (r*t)) _ t at ht
    convert ht using 1
    simp only [id_eq]
    ring
  · intro t
    have h := (((hasDerivAt_id t).const_mul r).const_add 1).mul (he t)
    change HasDerivAt (fun t ↦ (1+r*t) * Real.exp (r*t)) _ t at h
    convert h using 1
    simp only [id_eq]
    linear_combination -t * Real.exp (r*t) * hr - Real.exp (r*t) * hd

theorem wronskian_initial_coefficients {x₁ v₁ x₂ v₂ x v : ℝ}
    (h : x₁ * v₂ - v₁ * x₂ ≠ 0) :
    ∃ a b : ℝ, a*x₁ + b*x₂ = x ∧ a*v₁ + b*v₂ = v := by
  refine ⟨(x*v₂-v*x₂)/(x₁*v₂-v₁*x₂), (x₁*v-v₁*x)/(x₁*v₂-v₁*x₂), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring

theorem abel_derivative {p q y₁ v₁ y₂ v₂ : ℝ → ℝ}
    (h₁ : Solves p q (fun _ ↦ 0) y₁ v₁) (h₂ : Solves p q (fun _ ↦ 0) y₂ v₂) (t : ℝ) :
    HasDerivAt (wronskian y₁ v₁ y₂ v₂) (-p t * wronskian y₁ v₁ y₂ v₂ t) t := by
  have h := ((h₁.1 t).mul (h₂.2 t)).sub ((h₁.2 t).mul (h₂.1 t))
  change HasDerivAt (wronskian y₁ v₁ y₂ v₂) _ t at h
  convert h using 1
  unfold wronskian
  ring

/-- Abel's identity on the real line with a supplied antiderivative of p. -/
theorem abel_identity {p q A y₁ v₁ y₂ v₂ : ℝ → ℝ}
    (hA : ∀ t, HasDerivAt A (p t) t)
    (h₁ : Solves p q (fun _ ↦ 0) y₁ v₁) (h₂ : Solves p q (fun _ ↦ 0) y₂ v₂) (s t : ℝ) :
    wronskian y₁ v₁ y₂ v₂ t =
      Real.exp (A s - A t) * wronskian y₁ v₁ y₂ v₂ s := by
  let W := wronskian y₁ v₁ y₂ v₂
  let F : ℝ → ℝ := fun u ↦ Real.exp (A u) * W u
  have hF (u : ℝ) : HasDerivAt F 0 u := by
    have h := (hA u).exp.mul (abel_derivative h₁ h₂ u)
    change HasDerivAt F _ u at h
    convert h using 1
    change 0 = Real.exp (A u) * p u * W u + Real.exp (A u) * (-p u * W u)
    ring
  have he := is_const_of_deriv_eq_zero (fun u ↦ (hF u).differentiableAt)
    (fun u ↦ (hF u).deriv) t s
  change Real.exp (A t) * W t = Real.exp (A s) * W s at he
  change W t = Real.exp (A s - A t) * W s
  rw [Real.exp_sub, div_mul_eq_mul_div, eq_div_iff (Real.exp_ne_zero _)]
  simpa [mul_comm] using he

theorem wronskian_zero_iff {p q A y₁ v₁ y₂ v₂ : ℝ → ℝ}
    (hA : ∀ t, HasDerivAt A (p t) t)
    (h₁ : Solves p q (fun _ ↦ 0) y₁ v₁) (h₂ : Solves p q (fun _ ↦ 0) y₂ v₂)
    (s t : ℝ) :
    wronskian y₁ v₁ y₂ v₂ t = 0 ↔ wronskian y₁ v₁ y₂ v₂ s = 0 := by
  rw [abel_identity hA h₁ h₂ s t, mul_eq_zero]
  simp [Real.exp_ne_zero]

theorem variation_of_parameters {p q g y₁ v₁ y₂ v₂ u₁ u₂ : ℝ → ℝ}
    (h₁ : Solves p q (fun _ ↦ 0) y₁ v₁) (h₂ : Solves p q (fun _ ↦ 0) y₂ v₂)
    (hW : ∀ t, wronskian y₁ v₁ y₂ v₂ t ≠ 0)
    (hu₁ : ∀ t, HasDerivAt u₁ (-(y₂ t * g t) / wronskian y₁ v₁ y₂ v₂ t) t)
    (hu₂ : ∀ t, HasDerivAt u₂ (y₁ t * g t / wronskian y₁ v₁ y₂ v₂ t) t) :
    Solves p q g (fun t ↦ u₁ t * y₁ t + u₂ t * y₂ t)
      (fun t ↦ u₁ t * v₁ t + u₂ t * v₂ t) := by
  constructor
  · intro t
    convert ((hu₁ t).mul (h₁.1 t)).add ((hu₂ t).mul (h₂.1 t)) using 1
    field_simp [hW t]
    ring
  · intro t
    convert ((hu₁ t).mul (h₁.2 t)).add ((hu₂ t).mul (h₂.2 t)) using 1
    field_simp [hW t]
    unfold wronskian
    ring

theorem variation_of_parameters_integral {p q g y₁ v₁ y₂ v₂ : ℝ → ℝ}
    (h₁ : Solves p q (fun _ ↦ 0) y₁ v₁) (h₂ : Solves p q (fun _ ↦ 0) y₂ v₂)
    (hg : Continuous g) (hW : ∀ t, wronskian y₁ v₁ y₂ v₂ t ≠ 0) (t₀ : ℝ) :
    let u₁ := fun t ↦ ∫ s in t₀..t, -(y₂ s * g s) / wronskian y₁ v₁ y₂ v₂ s
    let u₂ := fun t ↦ ∫ s in t₀..t, y₁ s * g s / wronskian y₁ v₁ y₂ v₂ s
    Solves p q g (fun t ↦ u₁ t * y₁ t + u₂ t * y₂ t)
      (fun t ↦ u₁ t * v₁ t + u₂ t * v₂ t) := by
  have hc₁ : Continuous y₁ := continuous_iff_continuousAt.mpr fun t ↦ (h₁.1 t).continuousAt
  have hc₂ : Continuous y₂ := continuous_iff_continuousAt.mpr fun t ↦ (h₂.1 t).continuousAt
  have hcW : Continuous (wronskian y₁ v₁ y₂ v₂) :=
    continuous_iff_continuousAt.mpr fun t ↦ (abel_derivative h₁ h₂ t).continuousAt
  have hd {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
      HasDerivAt (fun u ↦ ∫ s in t₀..u, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t₀ t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact variation_of_parameters h₁ h₂ hW
    (hd ((hc₂.mul hg).neg.div hcW hW)) (hd ((hc₁.mul hg).div hcW hW))

theorem undamped_cosine (ω : ℝ) :
    Solves (fun _ ↦ 0) (fun _ ↦ ω^2) (fun _ ↦ 0)
      (fun t ↦ Real.cos (ω*t)) (fun t ↦ -ω * Real.sin (ω*t)) := by
  have h (t : ℝ) := (hasDerivAt_id t).const_mul ω
  constructor
  · intro t
    simpa [mul_comm] using (h t).cos
  · intro t
    have hs := (h t).sin.const_mul (-ω)
    change HasDerivAt (fun t ↦ -ω * Real.sin (ω*t)) _ t at hs
    convert hs using 1
    simp only [id_eq]
    ring

theorem undamped_sine (ω : ℝ) :
    Solves (fun _ ↦ 0) (fun _ ↦ ω^2) (fun _ ↦ 0)
      (fun t ↦ Real.sin (ω*t)) (fun t ↦ ω * Real.cos (ω*t)) := by
  have h (t : ℝ) := (hasDerivAt_id t).const_mul ω
  constructor
  · intro t
    simpa [mul_comm] using (h t).sin
  · intro t
    have hs := (h t).cos.const_mul ω
    change HasDerivAt (fun t ↦ ω * Real.cos (ω*t)) _ t at hs
    convert hs using 1
    simp only [id_eq]
    ring

/-- Exponential modulation produces the damped sine and cosine solution families. -/
theorem exponential_modulation {y v : ℝ → ℝ} {ω : ℝ}
    (hy : Solves (fun _ ↦ 0) (fun _ ↦ ω^2) (fun _ ↦ 0) y v) (d : ℝ) :
    Solves (fun _ ↦ -2*d) (fun _ ↦ d^2 + ω^2) (fun _ ↦ 0)
      (fun t ↦ Real.exp (d*t) * y t)
      (fun t ↦ Real.exp (d*t) * (d*y t + v t)) := by
  have he (t : ℝ) : HasDerivAt (fun s ↦ Real.exp (d*s)) (d * Real.exp (d*t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul d).exp
  constructor
  · intro t
    convert (he t).mul (hy.1 t) using 1
    ring
  · intro t
    convert (he t).mul (((hy.1 t).const_mul d).add (hy.2 t)) using 1
    simp only [Pi.add_apply]
    ring

/-- A constant trial solution for a constant-coefficient forced equation. -/
theorem constant_forcing_solution {p q g : ℝ} (hq : q ≠ 0) :
    Solves (fun _ ↦ p) (fun _ ↦ q) (fun _ ↦ g) (fun _ ↦ g/q) (fun _ ↦ 0) := by
  refine ⟨fun t ↦ hasDerivAt_const t _, fun t ↦ ?_⟩
  convert (hasDerivAt_const t (0 : ℝ)) using 1
  field_simp; ring

/-- The normalized undamped resonance example y'' + y = cos t. -/
theorem resonant_solution :
    Solves (fun _ ↦ 0) (fun _ ↦ 1) Real.cos
      (fun t ↦ t * Real.sin t / 2) (fun t ↦ (Real.sin t + t * Real.cos t) / 2) := by
  constructor
  · intro t
    have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_sin t)).div_const 2
    change HasDerivAt (fun t ↦ t * Real.sin t / 2) _ t at h
    convert h using 1
    simp only [id_eq]
    ring
  · intro t
    have h := ((Real.hasDerivAt_sin t).add
      ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).div_const 2
    change HasDerivAt (fun t ↦ (Real.sin t + t * Real.cos t) / 2) _ t at h
    convert h using 1
    simp only [id_eq]
    ring

end Boyce.Chapter03
