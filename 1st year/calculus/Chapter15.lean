import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-! # Spivak, Calculus, Chapter 15: The Trigonometric Functions

Derivatives, the circular-sector characterization, oscillator uniqueness,
addition formulas, and selected exercises.
-/

open Real Set Function

namespace Spivak.Calculus.Chapter15

noncomputable def secant (x : ℝ) : ℝ := (Real.cos x)⁻¹
noncomputable def cosecant (x : ℝ) : ℝ := (Real.sin x)⁻¹
noncomputable def cotangent (x : ℝ) : ℝ := Real.cos x / Real.sin x

/-- Theorem 1, with the globally valid derivative formulas. -/
theorem trigonometric_derivatives (x : ℝ) :
    HasDerivAt Real.cos (-Real.sin x) x ∧ HasDerivAt Real.sin (Real.cos x) x :=
  ⟨Real.hasDerivAt_cos x, Real.hasDerivAt_sin x⟩

/-- Theorem 2 at points where cosine is nonzero. -/
theorem secant_tangent_derivatives {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt secant (secant x * Real.tan x) x ∧
      HasDerivAt Real.tan (secant x ^ 2) x := by
  constructor
  · have h := (Real.hasDerivAt_cos x).inv hx
    convert h using 1
    unfold secant
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  · convert Real.hasDerivAt_tan hx using 1
    simp [secant, inv_pow, one_div]

/-- Theorem 2 at points where sine is nonzero. -/
theorem cosecant_cotangent_derivatives {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt cosecant (-cosecant x * cotangent x) x ∧
      HasDerivAt cotangent (-cosecant x ^ 2) x := by
  constructor
  · have h := (Real.hasDerivAt_sin x).inv hx
    convert h using 1
    unfold cosecant cotangent
    field_simp
  · have h := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx
    convert h using 1
    unfold cosecant
    have hp := Real.sin_sq_add_cos_sq x
    field_simp
    nlinarith only [hp]

/-- The textbook's description of the poles of secant and tangent. -/
theorem cosine_nonzero_off_poles {x : ℝ}
    (hx : ∀ k : ℤ, x ≠ (k : ℝ)*π + π/2) : Real.cos x ≠ 0 := by
  apply Real.cos_ne_zero_iff.mpr
  intro k
  convert hx k using 1
  ring

/-- The textbook's description of the poles of cosecant and cotangent. -/
theorem sine_nonzero_off_poles {x : ℝ}
    (hx : ∀ k : ℤ, x ≠ (k : ℝ)*π) : Real.sin x ≠ 0 :=
  Real.sin_ne_zero_iff.mpr fun k => (hx k).symm

/-- The inverse sine and cosine derivatives on their proper open domains. -/
theorem inverse_sine_cosine_derivatives {x : ℝ} (h₁ : -1 < x) (h₂ : x < 1) :
    HasDerivAt Real.arcsin (1 / √(1 - x^2)) x ∧
      HasDerivAt Real.arccos (-(1 / √(1 - x^2))) x :=
  ⟨Real.hasDerivAt_arcsin h₁.ne' h₂.ne, Real.hasDerivAt_arccos h₁.ne' h₂.ne⟩

/-- The inverse tangent portion of Theorem 3. -/
theorem inverse_tangent_derivative (x : ℝ) :
    HasDerivAt Real.arctan (1 / (1+x^2)) x := Real.hasDerivAt_arctan x

/-- The energy argument used in Theorem 4. -/
theorem oscillator_energy_constant {f v : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, HasDerivAt v (-f x) x) (x y : ℝ) :
    v x^2 + f x^2 = v y^2 + f y^2 := by
  have he (t : ℝ) : HasDerivAt (fun z => v z^2 + f z^2) 0 t := by
    convert ((hv t).pow 2).add ((hf t).pow 2) using 1
    norm_num
    ring
  exact is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) x y

/-- Theorem 4. The differential equation and its initial data determine
the solution by conservation of the energy of the difference. -/
theorem harmonic_oscillator_unique {f v : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, HasDerivAt v (-f x) x) (x : ℝ) :
    f x = v 0 * Real.sin x + f 0 * Real.cos x := by
  let g : ℝ → ℝ := fun t => f t - (v 0 * Real.sin t + f 0 * Real.cos t)
  let w : ℝ → ℝ := fun t => v t - (v 0 * Real.cos t - f 0 * Real.sin t)
  have hg (t : ℝ) : HasDerivAt g (w t) t := by
    convert (hf t).sub (((Real.hasDerivAt_sin t).const_mul (v 0)).add
      ((Real.hasDerivAt_cos t).const_mul (f 0))) using 1
    dsimp [w]
    ring
  have hw (t : ℝ) : HasDerivAt w (-g t) t := by
    convert (hv t).sub (((Real.hasDerivAt_cos t).const_mul (v 0)).sub
      ((Real.hasDerivAt_sin t).const_mul (f 0))) using 1
    dsimp [g]
    ring
  have hz := oscillator_energy_constant hg hw x 0
  have hg₀ : g 0 = 0 := by simp [g]
  have hw₀ : w 0 = 0 := by simp [w]
  rw [hg₀, hw₀] at hz
  have hx : g x = 0 := by nlinarith [sq_nonneg (w x), sq_nonneg (g x)]
  dsimp [g] at hx
  linarith

/-- Theorem 4 stated using the iterated derivative and explicit initial data. -/
theorem harmonic_oscillator_initial_values {f : ℝ → ℝ} {a b : ℝ}
    (hf : Differentiable ℝ f) (hv : Differentiable ℝ (deriv f))
    (hode : ∀ x, deriv (deriv f) x + f x = 0)
    (ha : f 0 = a) (hb : deriv f 0 = b) :
    f = fun x => b * Real.sin x + a * Real.cos x := by
  have hsecond (x : ℝ) : HasDerivAt (deriv f) (-f x) x := by
    have he : deriv (deriv f) x = -f x := by linarith [hode x]
    exact he ▸ (hv x).hasDerivAt
  funext x
  simpa only [ha, hb] using
    harmonic_oscillator_unique (fun t => (hf t).hasDerivAt) hsecond x

/-- The sine addition formula derived from the oscillator uniqueness theorem. -/
theorem sine_add_from_oscillator (x y : ℝ) :
    Real.sin (x+y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y := by
  have hf (t : ℝ) : HasDerivAt (fun z => Real.sin (z+y)) (Real.cos (t+y)) t :=
    (Real.hasDerivAt_sin (t+y)).comp_add_const t y
  have hv (t : ℝ) : HasDerivAt (fun z => Real.cos (z+y)) (-Real.sin (t+y)) t :=
    (Real.hasDerivAt_cos (t+y)).comp_add_const t y
  simpa [mul_comm] using harmonic_oscillator_unique hf hv x

/-- The cosine addition formula derived from the oscillator uniqueness theorem. -/
theorem cosine_add_from_oscillator (x y : ℝ) :
    Real.cos (x+y) = Real.cos x * Real.cos y - Real.sin x * Real.sin y := by
  have hf (t : ℝ) : HasDerivAt (fun z => Real.cos (z+y)) (-Real.sin (t+y)) t :=
    (Real.hasDerivAt_cos (t+y)).comp_add_const t y
  have hv (t : ℝ) : HasDerivAt (fun z => -Real.sin (z+y)) (-Real.cos (t+y)) t :=
    ((Real.hasDerivAt_sin (t+y)).comp_add_const t y).neg
  have h := harmonic_oscillator_unique hf hv x
  simp only [zero_add] at h
  linarith only [h, show (-Real.sin y) * Real.sin x + Real.cos y * Real.cos x =
    Real.cos x * Real.cos y - Real.sin x * Real.sin y by ring]

/-- Exercise 30(a). A nontrivial oscillator cannot have both initial data zero. -/
theorem oscillator_nonzero_initial_data {f v : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, HasDerivAt v (-f x) x)
    (hn : ∃ x, f x ≠ 0) : f 0 ≠ 0 ∨ v 0 ≠ 0 := by
  by_contra! hz
  obtain ⟨x,hx⟩ := hn
  have he := oscillator_energy_constant hf hv x 0
  rw [hz.1, hz.2] at he
  exact hx (by nlinarith [sq_nonneg (v x), sq_nonneg (f x)])

/-- Exercise 30(b). A nonzero solution and its derivative produce a solution
with initial data 0 and 1, without using the sine function. -/
theorem normalize_oscillator {f v : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, HasDerivAt v (-f x) x)
    (hn : ∃ x, f x ≠ 0) :
    ∃ s w : ℝ → ℝ, (∀ x, HasDerivAt s (w x) x) ∧
      (∀ x, HasDerivAt w (-s x) x) ∧ s 0 = 0 ∧ w 0 = 1 := by
  let E := f 0^2 + v 0^2
  have hE : E ≠ 0 := by
    rcases oscillator_nonzero_initial_data hf hv hn with h|h
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'
  let s := fun x => (v 0 * f x - f 0 * v x) / E
  let w := fun x => (v 0 * v x + f 0 * f x) / E
  refine ⟨s,w,?_,?_,?_,?_⟩
  · intro x
    convert (((hf x).const_mul (v 0)).sub ((hv x).const_mul (f 0))).div_const E using 1
    dsimp [w]
    ring
  · intro x
    convert (((hv x).const_mul (v 0)).add ((hf x).const_mul (f 0))).div_const E using 1
    dsimp [s]
    ring
  · simp [s, mul_comm]
  · have he : v 0 * v 0 + f 0 * f 0 = E := by dsimp [E]; ring
    simp [w, he, hE]

/-- Exercise 30(f). Periodicity derived from Theorem 5 and the values at (2π). -/
theorem sine_cosine_periodic (x : ℝ) :
    Real.sin (x + 2*π) = Real.sin x ∧ Real.cos (x + 2*π) = Real.cos x := by
  rw [sine_add_from_oscillator, cosine_add_from_oscillator]
  simp

end Spivak.Calculus.Chapter15

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace Spivak.Calculus.Chapter15.Area

/-- The signed triangle plus circular segment in Spivak's area construction. -/
noncomputable def sectorArea (x : ℝ) : ℝ :=
  x * Real.sqrt (1 - x^2) / 2 + ∫ t in x..1, Real.sqrt (1 - t^2)

private theorem semicircle_primitive_deriv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => (t * Real.sqrt (1-t^2) + Real.arcsin t) / 2)
      (Real.sqrt (1-x^2)) x := by
  have hpos : 0 < 1-x^2 := by nlinarith only [mul_pos (sub_pos.mpr hx.2) (show 0 < (1:ℝ)+x by linarith [hx.1])]
  have hs := Real.sqrt_pos.2 hpos
  have hp := ((hasDerivAt_id x).pow 2).const_sub (1:ℝ)
  have hsq := (Real.hasDerivAt_sqrt hpos.ne').comp x hp
  have hs' : HasDerivAt (fun t : ℝ => Real.sqrt (1-t^2)) (-x / Real.sqrt (1-x^2)) x := by
    convert hsq using 1
    dsimp [id]
    norm_num
    field_simp
  have har := Real.hasDerivAt_arcsin (ne_of_gt hx.1) (ne_of_lt hx.2)
  have h := (((hasDerivAt_id x).mul hs').add har).div_const 2
  convert h using 1
  dsimp [id]
  have hsq' := Real.sq_sqrt hpos.le
  field_simp
  nlinarith only [hsq']

/-- Evaluation of the geometric area on the whole closed diameter. -/
theorem sectorArea_eq_arccos_half {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    sectorArea x = Real.arccos x / 2 := by
  have hcont : Continuous (fun t : ℝ => (t * Real.sqrt (1-t^2) + Real.arcsin t) / 2) := by fun_prop
  have hi : Continuous (fun t : ℝ => Real.sqrt (1-t^2)) := by fun_prop
  have hint := integral_eq_sub_of_hasDerivAt_of_le hx.2 hcont.continuousOn
    (fun y hy => semicircle_primitive_deriv ⟨hx.1.trans_lt hy.1, hy.2⟩)
    (hi.intervalIntegrable x 1)
  rw [sectorArea, hint, Real.arccos_eq_pi_div_two_sub_arcsin]
  simp
  ring

/-- On the interior of the diameter the sector area is strictly decreasing
at the stated derivative. -/
theorem sectorArea_deriv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt sectorArea (-1 / (2 * Real.sqrt (1-x^2))) x := by
  have h := ((Real.hasDerivAt_arccos (ne_of_gt hx.1) (ne_of_lt hx.2)).div_const 2)
  have he : sectorArea =ᶠ[nhds x] (fun t => Real.arccos t / 2) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact sectorArea_eq_arccos_half (Ioo_subset_Icc_self ht)
  convert h.congr_of_eventuallyEq he using 1
  ring

theorem strictAntiOn_sectorArea : StrictAntiOn sectorArea (Icc (-1) 1) := by
  intro x hx y hy hxy
  rw [sectorArea_eq_arccos_half hx, sectorArea_eq_arccos_half hy]
  exact div_lt_div_of_pos_right (Real.strictAntiOn_arccos hx hy hxy) (by norm_num)

/-- Spivak's area equation uniquely selects the cosine on the upper semicircle. -/
theorem cosine_unique_sector {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    ∃! x : ℝ, x ∈ Icc (-1) 1 ∧ sectorArea x = θ / 2 := by
  have hx : Real.cos θ ∈ Icc (-1) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have he : sectorArea (Real.cos θ) = θ / 2 := by
    rw [sectorArea_eq_arccos_half hx, Real.arccos_cos hθ.1 hθ.2]
  exact ⟨Real.cos θ, ⟨hx, he⟩, fun y hy => strictAntiOn_sectorArea.injOn hy.1 hx (hy.2.trans he.symm)⟩

theorem sine_upper_semicircle {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    Real.sin θ = Real.sqrt (1 - Real.cos θ ^ 2) := by
  rw [← Real.arccos_cos hθ.1 hθ.2, Real.sin_arccos, Real.cos_arccos
    (Real.neg_one_le_cos θ) (Real.cos_le_one θ)]

/-- The reciprocal-square-root integral gives the inverse sine on its open domain. -/
theorem arcsin_eq_integral {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.arcsin x = ∫ t in 0..x, 1 / Real.sqrt (1 - t^2) := by
  have hsub : uIcc (0 : ℝ) x ⊆ Ioo (-1) 1 := by
    intro t ht
    exact ⟨lt_of_lt_of_le (lt_min (by norm_num) hx.1) ht.1,
      lt_of_le_of_lt ht.2 (max_lt (by norm_num) hx.2)⟩
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1-t^2)) (uIcc 0 x) := by
    apply continuousOn_const.div (by fun_prop)
    intro t ht
    exact (Real.sqrt_pos.2 (by
      have ht' := hsub ht
      nlinarith only [mul_pos (sub_pos.mpr ht'.2) (show 0 < (1:ℝ)+t by linarith [ht'.1])])).ne'
  symm
  simpa using integral_eq_sub_of_hasDerivAt
    (fun t ht => Real.hasDerivAt_arcsin (ne_of_gt (hsub ht).1) (ne_of_lt (hsub ht).2))
    hcont.intervalIntegrable

theorem arccos_eq_pi_half_sub_integral {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.arccos x = Real.pi / 2 - (∫ t in 0..x, 1 / Real.sqrt (1 - t^2)) := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, arcsin_eq_integral hx]

theorem arctan_eq_integral (x : ℝ) :
    Real.arctan x = ∫ t in 0..x, 1 / (1+t^2) := by
  symm
  simp [one_div, integral_inv_one_add_sq]

/-- The endpoint singularities of the reciprocal-square-root integrand
are integrable. The change of variables by arcsine sends the open
diameter into a bounded interval. -/
theorem arcsin_integrand_integrable :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1-t^2)) (Icc (-1 : ℝ) 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  have hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivWithinAt Real.arcsin
      (1 / Real.sqrt (1-t^2)) (Ioo (-1 : ℝ) 1) t :=
    fun t ht => (Real.hasDerivAt_arcsin (ne_of_gt ht.1) (ne_of_lt ht.2)).hasDerivWithinAt
  have hsub : Real.arcsin '' Ioo (-1 : ℝ) 1 ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨Real.neg_pi_div_two_le_arcsin t, Real.arcsin_le_pi_div_two t⟩
  have hk : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Real.arcsin '' Ioo (-1 : ℝ) 1) :=
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne) :
      IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-(Real.pi / 2)) (Real.pi / 2))).mono_set hsub
  simpa [smul_eq_mul] using
    (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioo hd (Real.monotone_arcsin.monotoneOn _) (fun _ => (1 : ℝ))).mp hk

/-- The arcsine integral formula on the closed diameter, including the two
integrable singular endpoints. The integral is Mathlib's interval integral. -/
theorem arcsin_eq_integral_closed {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Real.arcsin x = ∫ t in 0..x, 1 / Real.sqrt (1-t^2) := by
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (-1) 1 := by
    intro y hy
    exact ⟨(le_min (by norm_num) hx.1).trans hy.1, hy.2.trans (max_le (by norm_num) hx.2)⟩
  have hi := (arcsin_integrand_integrable.mono_set hsub).intervalIntegrable
  have hd (t : ℝ) (ht : t ∈ Ioo (min 0 x) (max 0 x)) :
      HasDerivWithinAt Real.arcsin (1 / Real.sqrt (1-t^2)) (Ioi t) t := by
    exact (Real.hasDerivAt_arcsin
      (ne_of_gt ((le_min (by norm_num) hx.1).trans_lt ht.1))
      (ne_of_lt (ht.2.trans_le (max_le (by norm_num) hx.2)))).hasDerivWithinAt
  symm
  simpa using integral_eq_sub_of_hasDeriv_right Real.continuous_arcsin.continuousOn hd hi

theorem arccos_eq_pi_half_sub_integral_closed {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Real.arccos x = Real.pi / 2 - (∫ t in 0..x, 1 / Real.sqrt (1-t^2)) := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, arcsin_eq_integral_closed hx]

end Spivak.Calculus.Chapter15.Area

open Real Set MeasureTheory intervalIntegral Filter
open scoped Topology

namespace Spivak.Calculus.Chapter15.Exercises

/-- Exercise 1(i). -/
theorem exercise1_i (x : ℝ) :
    HasDerivAt (fun y => arctan (arctan (arctan y)))
      ((1 / (1 + arctan (arctan x)^2)) *
        ((1 / (1 + arctan x^2)) * (1 / (1 + x^2)))) x := by
  have h := (hasDerivAt_arctan (arctan x)).comp x (hasDerivAt_arctan x)
  exact (hasDerivAt_arctan (arctan (arctan x))).comp x h

/-- Exercise 1(ii), at interior points of both inverse-trigonometric domains. -/
theorem exercise1_ii (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : arctan (arccos x) ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => arcsin (arctan (arccos y)))
      ((1 / √(1 - arctan (arccos x)^2)) *
        ((1 / (1 + arccos x^2)) * (-(1 / √(1 - x^2))))) x := by
  have h := (hasDerivAt_arctan (arccos x)).comp x (hasDerivAt_arccos hx.1.ne' hx.2.ne)
  exact (hasDerivAt_arcsin hy.1.ne' hy.2.ne).comp x h

/-- Exercise 1(iii). -/
theorem exercise1_iii (x : ℝ) (hx : cos x ≠ 0) :
    HasDerivAt (fun y => arctan (tan y * arctan y))
      ((1 / (1 + (tan x * arctan x)^2)) *
        ((1 / cos x^2) * arctan x + tan x * (1 / (1 + x^2)))) x := by
  simpa [add_comm, mul_comm] using
    (hasDerivAt_arctan (tan x * arctan x)).comp x
      ((hasDerivAt_tan hx).mul (hasDerivAt_arctan x))

/-- Exercise 1(iv), away from the cusp at zero. -/
theorem exercise1_iv (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => arcsin (1 / √(1+y^2)))
      ((1 / √(1 - (1 / √(1+x^2))^2)) *
        (-(2*x / (2*√(1+x^2))) / (√(1+x^2))^2)) x := by
  have hsq : 0 < x^2 := sq_pos_of_ne_zero hx
  have hp : (0:ℝ) < 1+x^2 := by positivity
  have hs : 1 < √(1+x^2) := by
    have h := Real.sq_sqrt hp.le
    nlinarith [Real.sqrt_nonneg (1+x^2)]
  have harg : (1:ℝ)/√(1+x^2) ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity),
      (div_lt_iff₀ (by positivity)).2 (by simpa using hs)⟩
  have hd₀ : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have hd₁ := hd₀.sqrt hp.ne'
  have hd₂ : HasDerivAt (fun y : ℝ => 1 / √(1+y^2))
      (-(2*x / (2*√(1+x^2))) / (√(1+x^2))^2) x := by
    simpa using hd₁.inv (show √(1+x^2) ≠ 0 by positivity)
  exact (hasDerivAt_arcsin harg.1.ne' harg.2.ne).comp x hd₂

/-- Exercise 4(b): parity and the stationary point of the graph. -/
theorem exercise4_b (x : ℝ) :
    sin ((-x)^2) = sin (x^2) ∧
      HasDerivAt (fun y : ℝ => sin (y^2)) (cos (x^2) * (2*x)) x := by
  refine ⟨by rw [neg_sq], ?_⟩
  simpa using (hasDerivAt_sin (x^2)).comp x ((hasDerivAt_id x).pow 2)

/-- Exercise 6. -/
theorem exercise6 (x y : ℝ) :
    cos (x+y) = cos x * cos y - sin x * sin y :=
  cos_add x y

/-- Exercise 7(a). -/
theorem exercise7_a (x : ℝ) :
    sin (2*x) = 2*sin x*cos x ∧ cos (2*x) = cos x^2-sin x^2 ∧
    sin (3*x) = 3*sin x-4*sin x^3 ∧ cos (3*x) = 4*cos x^3-3*cos x :=
  ⟨sin_two_mul x, by rw [cos_two_mul]; nlinarith [sin_sq_add_cos_sq x], sin_three_mul x, cos_three_mul x⟩

/-- Exercise 7(b). -/
theorem exercise7_b :
    sin (π/4) = √2/2 ∧ cos (π/4) = √2/2 ∧ tan (π/4) = 1 ∧
    sin (π/6) = 1/2 ∧ cos (π/6) = √3/2 :=
  ⟨sin_pi_div_four, cos_pi_div_four, tan_pi_div_four, sin_pi_div_six, cos_pi_div_six⟩

/-- Exercise 8(a). -/
theorem exercise8_a (A B x : ℝ) :
    A * sin (x+B) = (A*cos B)*sin x + (A*sin B)*cos x := by
  rw [sin_add]
  ring

/-- Exercise 8(b). The amplitude is allowed to be signed. -/
theorem exercise8_b (a b : ℝ) :
    ∃ A B : ℝ, ∀ x : ℝ, a*sin x+b*cos x = A*sin (x+B) := by
  by_cases ha : a = 0
  · exact ⟨b, π/2, fun x => by simp [ha, sin_add_pi_div_two]⟩
  · let r := √(1+(b/a)^2)
    have hr : r ≠ 0 := by dsimp [r]; positivity
    refine ⟨a*r, arctan (b/a), fun x => ?_⟩
    rw [exercise8_a, cos_arctan, sin_arctan]
    change a*sin x+b*cos x = (a*r*(1/r))*sin x + (a*r*((b/a)/r))*cos x
    field_simp

/-- Exercise 9(a), expressed using the excluded tangent poles. -/
theorem exercise9_a (x y : ℝ)
    (hx : ∀ k : ℤ, x ≠ (2 * k + 1) * π / 2)
    (hy : ∀ k : ℤ, y ≠ (2 * k + 1) * π / 2)
    (_hxy : ∀ k : ℤ, x+y ≠ (2 * k + 1) * π / 2) :
    tan (x+y) = (tan x + tan y)/(1-tan x*tan y) :=
  tan_add' ⟨hx,hy⟩

/-- Exercise 9(b) in the principal branch. -/
theorem exercise9_b (x y : ℝ) (h : x*y < 1) :
    arctan x + arctan y = arctan ((x+y)/(1-x*y)) :=
  arctan_add h

/-- Exercise 10. The sum of the inverse sines must stay in the principal interval. -/
theorem exercise10 (a b : ℝ) (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hs : arcsin a + arcsin b ∈ Icc (-(π/2)) (π/2)) :
    arcsin a + arcsin b = arcsin (a*√(1-b^2) + b*√(1-a^2)) := by
  have h := arcsin_sin' hs
  rw [sin_add, sin_arcsin ha.1 ha.2, sin_arcsin hb.1 hb.2, cos_arcsin, cos_arcsin] at h
  simpa [mul_comm] using h.symm

/-- Exercise 11. Product-to-sum identities for arbitrary real frequencies. -/
theorem exercise11 (m n x : ℝ) :
    sin (m*x)*sin (n*x) = (cos ((m-n)*x)-cos ((m+n)*x))/2 ∧
    sin (m*x)*cos (n*x) = (sin ((m+n)*x)+sin ((m-n)*x))/2 ∧
    cos (m*x)*cos (n*x) = (cos ((m+n)*x)+cos ((m-n)*x))/2 := by
  rw [add_mul, sub_mul, cos_add, cos_sub, sin_add, sin_sub]
  constructor
  · ring
  · constructor <;> ring

private theorem cos_integrable (r a b : ℝ) :
    IntervalIntegrable (fun x => cos (r*x)) volume a b :=
  (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b

private theorem sin_integrable (r a b : ℝ) :
    IntervalIntegrable (fun x => sin (r*x)) volume a b :=
  (continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b

private theorem integral_cos_integer (k : ℤ) :
    (∫ x in -π..π, cos ((k:ℝ)*x)) = if k = 0 then 2*π else 0 := by
  split_ifs with hk
  · subst k
    simp [intervalIntegral.integral_const]
    ring
  · have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    have hd (x : ℝ) : HasDerivAt (fun y => sin ((k:ℝ)*y)/k) (cos ((k:ℝ)*x)) x := by
      have h := ((hasDerivAt_sin ((k:ℝ)*x)).comp x ((hasDerivAt_id x).const_mul (k:ℝ))).div_const (k:ℝ)
      simpa [hkr, Function.comp_def] using h
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (cos_integrable _ _ _)]
    simp [mul_neg, sin_int_mul_pi]

private theorem integral_sin_integer (k : ℤ) :
    (∫ x in -π..π, sin ((k:ℝ)*x)) = 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  · have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    have hd (x : ℝ) : HasDerivAt (fun y => -cos ((k:ℝ)*y)/k) (sin ((k:ℝ)*x)) x := by
      have h := (((hasDerivAt_cos ((k:ℝ)*x)).comp x ((hasDerivAt_id x).const_mul (k:ℝ))).neg).div_const (k:ℝ)
      simpa [hkr, Function.comp_def] using h
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (sin_integrable _ _ _)]
    simp [mul_neg, cos_neg]

/-- Exercise 12: sine orthogonality for positive natural frequencies. -/
theorem exercise12_sin (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∫ x in -π..π, sin ((m:ℝ)*x)*sin ((n:ℝ)*x)) = if m=n then π else 0 := by
  simp_rw [(exercise11 _ _ _).1]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (cos_integrable _ _ _) (cos_integrable _ _ _)]
  have hsub := integral_cos_integer ((m:ℤ)-(n:ℤ))
  have hadd := integral_cos_integer ((m:ℤ)+(n:ℤ))
  have hh : (m:ℤ)+(n:ℤ) ≠ 0 := by omega
  rw [if_neg hh] at hadd
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at hsub hadd
  rw [hsub, hadd]
  have hmn : ((m:ℤ)-(n:ℤ)=0) ↔ m=n := by
    rw [sub_eq_zero]
    exact Int.natCast_inj
  rw [if_congr hmn rfl rfl]
  split_ifs <;> ring

/-- Exercise 12: cosine orthogonality for positive natural frequencies. -/
theorem exercise12_cos (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∫ x in -π..π, cos ((m:ℝ)*x)*cos ((n:ℝ)*x)) = if m=n then π else 0 := by
  simp_rw [(exercise11 _ _ _).2.2]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (cos_integrable _ _ _) (cos_integrable _ _ _)]
  have hsub := integral_cos_integer ((m:ℤ)-(n:ℤ))
  have hadd := integral_cos_integer ((m:ℤ)+(n:ℤ))
  have hh : (m:ℤ)+(n:ℤ) ≠ 0 := by omega
  rw [if_neg hh] at hadd
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at hsub hadd
  rw [hsub, hadd]
  have hmn : ((m:ℤ)-(n:ℤ)=0) ↔ m=n := by
    rw [sub_eq_zero]
    exact Int.natCast_inj
  rw [if_congr hmn rfl rfl]
  split_ifs <;> ring

/-- Exercise 12: sine-cosine orthogonality, including zero frequencies. -/
theorem exercise12_mixed (m n : ℕ) :
    (∫ x in -π..π, sin ((m:ℝ)*x)*cos ((n:ℝ)*x)) = 0 := by
  simp_rw [(exercise11 _ _ _).2.1]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (sin_integrable _ _ _) (sin_integrable _ _ _)]
  have hsub := integral_sin_integer ((m:ℤ)-(n:ℤ))
  have hadd := integral_sin_integer ((m:ℤ)+(n:ℤ))
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at hsub hadd
  rw [hsub, hadd]
  norm_num

/-- Exercise 13(a). Least squares against one basis function of squared
norm `π`. Taking that basis to be a sine or cosine gives the Fourier
coefficient from the exercise. -/
theorem exercise13_a {f u : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x => f x^2) volume (-π) π)
    (hfu : IntervalIntegrable (fun x => f x * u x) volume (-π) π)
    (hu : IntervalIntegrable (fun x => u x^2) volume (-π) π)
    (hnorm : (∫ x in -π..π, u x^2) = π) :
    IsMinOn (fun c => ∫ x in -π..π, (f x-c*u x)^2) univ
      ((∫ x in -π..π, f x*u x)/π) := by
  let A := ∫ x in -π..π, f x*u x
  let E := ∫ x in -π..π, f x^2
  have heq (c : ℝ) : (∫ x in -π..π, (f x-c*u x)^2) = E - 2*c*A + c^2*π := by
    have h : (fun x => (f x-c*u x)^2) =
        fun x => f x^2 - (2*c)*(f x*u x) + c^2*(u x^2) := by
      funext x
      ring
    rw [h, intervalIntegral.integral_add (hf.sub (hfu.const_mul (2*c))) (hu.const_mul (c^2)),
      intervalIntegral.integral_sub hf (hfu.const_mul (2*c)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hnorm]
  intro c _
  change (∫ x in -π..π, (f x-(A/π)*u x)^2) ≤ ∫ x in -π..π, (f x-c*u x)^2
  rw [heq, heq]
  have h : π*(A/π)^2 - 2*(A/π)*A + (π*(c-A/π)^2) = π*c^2 - 2*c*A := by
    field_simp [pi_ne_zero]
    ring
  nlinarith only [h, mul_nonneg pi_pos.le (sq_nonneg (c-A/π))]

end Spivak.Calculus.Chapter15.Exercises

open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

namespace Spivak.Calculus.Chapter15.Exercises

theorem exercise14_sum_to_product (x y : ℝ) :
    sin x + sin y = 2 * sin ((x+y)/2) * cos ((x-y)/2) ∧
    sin x - sin y = 2 * sin ((x-y)/2) * cos ((x+y)/2) ∧
    cos x + cos y = 2 * cos ((x+y)/2) * cos ((x-y)/2) ∧
    cos x - cos y = -2 * sin ((x+y)/2) * sin ((x-y)/2) :=
  ⟨Real.sin_add_sin x y, Real.sin_sub_sin x y, Real.cos_add_cos x y, Real.cos_sub_cos x y⟩

theorem exercise15a_squared (x : ℝ) :
    sin x ^ 2 = (1 - cos (2*x))/2 ∧ cos x ^ 2 = (1 + cos (2*x))/2 := by
  rw [Real.cos_two_mul]
  constructor <;> nlinarith [Real.sin_sq_add_cos_sq x]

theorem exercise15b_half_angle {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ π/2) :
    cos (x/2) = √((1+cos x)/2) ∧ sin (x/2) = √((1-cos x)/2) := by
  have hp := Real.pi_pos
  have hc : 0 ≤ cos (x/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hs : 0 ≤ sin (x/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h := exercise15a_squared (x/2)
  rw [show 2 * (x/2) = x by ring] at h
  constructor
  · rw [← h.2, Real.sqrt_sq hc]
  · rw [← h.1, Real.sqrt_sq hs]

theorem exercise15c_integrals (a b : ℝ) :
    (∫ x in a..b, sin x ^ 2) = (b-a)/2 - (sin (2*b)-sin (2*a))/4 ∧
    (∫ x in a..b, cos x ^ 2) = (b-a)/2 + (sin (2*b)-sin (2*a))/4 := by
  rw [integral_sin_sq, integral_cos_sq, Real.sin_two_mul, Real.sin_two_mul]
  constructor <;> ring

theorem exercise16_arctan (x : ℝ) :
    sin (arctan x) = x / √(1+x^2) ∧ cos (arctan x) = 1 / √(1+x^2) :=
  ⟨Real.sin_arctan x, Real.cos_arctan x⟩

/-- Tangent half-angle formulas away from the poles. -/
theorem exercise17_tangent_half_angle {u : ℝ} (h : cos (u/2) ≠ 0) :
    sin u = 2 * tan (u/2) / (1 + tan (u/2)^2) ∧
    cos u = (1 - tan (u/2)^2) / (1 + tan (u/2)^2) := by
  -- Isolate the identities at twice a free angle to keep the half-angle fixed.
  have aux (v : ℝ) (hv : cos v ≠ 0) :
      sin (2*v) = 2 * tan v / (1+tan v^2) ∧
      cos (2*v) = (1-tan v^2)/(1+tan v^2) := by
    have h₁ : cos v ^ 2 + sin v ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq v]
    have h₂ : 1 + (sin v / cos v)^2 = 1 / cos v ^ 2 := by
      field_simp
      linarith
    rw [Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos, h₂]
    constructor
    all_goals field_simp
    all_goals ring_nf
    all_goals nlinarith
  simpa only [show 2 * (u/2) = u by ring] using aux (u/2) h

theorem exercise18a_phase (x : ℝ) : sin (x + π/2) = cos x := by
  rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

theorem exercise18b_principal_branches {x : ℝ} :
    (x ∈ Icc 0 π → arcsin (cos x) = π/2 - x) ∧
    (x ∈ Icc (-(π/2)) (π/2) → arccos (sin x) = π/2 - x) := by
  constructor
  · intro h
    rw [← Real.sin_pi_div_two_sub, Real.arcsin_sin] <;> linarith [h.1, h.2]
  · intro h
    rw [← Real.cos_pi_div_two_sub, Real.arccos_cos] <;> linarith [h.1, h.2]

theorem exercise19a_quarter_pi :
    (∫ t in (0:ℝ)..1, 1/(1+t^2)) = π/4 := by
  rw [integral_one_div_one_add_sq, Real.arctan_one, Real.arctan_zero, sub_zero]

theorem exercise19b_half_pi :
    Tendsto (fun b : ℝ => ∫ t in (0:ℝ)..b, 1/(1+t^2)) atTop (𝓝 (π/2)) := by
  simpa only [integral_one_div_one_add_sq, Real.arctan_zero, sub_zero] using
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

theorem exercise27b_sin_div_limit :
    Tendsto (fun x : ℝ => sin x / x) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  simpa [slope_fun_def_field] using (Real.hasDerivAt_sin (0:ℝ)).tendsto_slope

theorem exercise27c_cos_div_limit :
    Tendsto (fun x : ℝ => (1-cos x) / x) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have h := (Real.hasDerivAt_cos (0:ℝ)).tendsto_slope.neg
  simpa only [slope_fun_def_field, Real.cos_zero, sub_zero, ← neg_div, neg_sub, Real.sin_zero, neg_zero] using h

theorem exercise20_reciprocal_argument :
    Tendsto (fun x : ℝ => x * sin (1/x)) atTop (𝓝 1) := by
  have hi : Tendsto (fun x : ℝ => 1/x) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [one_div] using (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id).inv_tendsto_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simpa using (one_div_pos.mpr hx).ne'
  apply (exercise27b_sin_div_limit.comp hi).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change sin (1/x) / (1/x) = x * sin (1/x)
  field_simp

noncomputable def sinDegrees (x : ℝ) : ℝ := sin (π/180*x)
noncomputable def cosDegrees (x : ℝ) : ℝ := cos (π/180*x)

theorem exercise21a_degrees (x : ℝ) :
    HasDerivAt sinDegrees (π/180 * cosDegrees x) x ∧
    HasDerivAt cosDegrees (-(π/180 * sinDegrees x)) x := by
  have h := (hasDerivAt_id x).const_mul (π/180)
  constructor
  · simpa [sinDegrees, cosDegrees, mul_comm] using
      (Real.hasDerivAt_sin (π/180*x)).comp x h
  · simpa [sinDegrees, cosDegrees, mul_comm, neg_mul] using
      (Real.hasDerivAt_cos (π/180*x)).comp x h

theorem exercise21b_degrees_limit :
    Tendsto (fun x : ℝ => sinDegrees x / x) (𝓝[≠] (0:ℝ)) (𝓝 (π/180)) := by
  simpa [slope_fun_def_field, sinDegrees, cosDegrees] using
    (exercise21a_degrees 0).1.tendsto_slope

theorem exercise25_strict_sine_bound {x y : ℝ} (h : x ≠ y) :
    |sin x-sin y| < |x-y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := Real.abs_sin_lt_abs (div_ne_zero (sub_ne_zero.mpr h) two_ne_zero)
  have h₂ : |cos ((x+y)/2)| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  calc
    2 * |sin ((x-y)/2)| * |cos ((x+y)/2)| ≤ 2 * |sin ((x-y)/2)| :=
      mul_le_of_le_one_right (by positivity) h₂
    _ < |x-y| := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁
      linarith

theorem exercise27a_sector_inequalities {x : ℝ} (h₀ : 0 < x) (h₁ : x < π/4) :
    sin x/2 < x/2 ∧ x/2 < sin x/(2*cos x) := by
  have hp := Real.pi_pos
  have hx : x < π/2 := by linarith
  have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx⟩
  have ht := Real.lt_tan h₀ hx
  rw [Real.tan_eq_sin_div_cos] at ht
  constructor
  · linarith [Real.sin_lt h₀]
  · apply (lt_div_iff₀ (by positivity : 0 < 2*cos x)).2
    have hh := (lt_div_iff₀ hc).1 ht
    nlinarith


/-- The same angle parametrization generates distinct solutions by adding full turns. -/
theorem exercise22_unit_circle {x y : ℝ} (h : x^2 + y^2 = 1) :
    ∃ θ : ℝ, Function.Injective (fun n : ℤ => θ + n*(2*π)) ∧
      ∀ n : ℤ, cos (θ+n*(2*π)) = x ∧ sin (θ+n*(2*π)) = y := by
  have hx : x^2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hxmin : -1 ≤ x := by nlinarith
  have hxmax : x ≤ 1 := by nlinarith
  have hy : √(1-x^2) = |y| := by rw [show 1-x^2 = y^2 by linarith, Real.sqrt_sq_eq_abs]
  have hw : ∀ θ : ℝ, cos θ = x → sin θ = y →
      Function.Injective (fun n : ℤ => θ + n*(2*π)) ∧
      ∀ n : ℤ, cos (θ+n*(2*π)) = x ∧ sin (θ+n*(2*π)) = y := by
    intro θ hc hs
    constructor
    · intro m n hmn
      have hp : 0 < 2*π := by positivity
      have he : (m:ℝ) = n := by
        change θ+(m:ℝ)*(2*π) = θ+(n:ℝ)*(2*π) at hmn
        exact mul_right_cancel₀ hp.ne' (add_left_cancel hmn)
      exact_mod_cast he
    · intro n
      simp only [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, hc, hs, and_self]
  by_cases hnon : 0 ≤ y
  · exact ⟨arccos x, hw _ (Real.cos_arccos hxmin hxmax) (by
      rw [Real.sin_arccos, hy, abs_of_nonneg hnon])⟩
  · exact ⟨-arccos x, hw _ (by rw [Real.cos_neg, Real.cos_arccos hxmin hxmax]) (by
      rw [Real.sin_neg, Real.sin_arccos, hy, abs_of_neg (lt_of_not_ge hnon), neg_neg])⟩

/-- For secant on `[0, π]` with the pole removed, the domain of the inverse
is the union of the two closed rays. The witness is the inverse formula. -/
theorem exercise24_secant_range (y : ℝ) :
    (∃ x ∈ Icc 0 π, cos x ≠ 0 ∧ (cos x)⁻¹ = y) ↔ 1 ≤ |y| := by
  constructor
  · rintro ⟨x, _, hx, rfl⟩
    rw [abs_inv]
    exact (one_le_inv₀ (abs_pos.mpr hx)).2
      (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  · intro hy
    have h₀ : y ≠ 0 := by intro he; subst y; norm_num at hy
    have h₁ : |y⁻¹| ≤ 1 := by
      rw [abs_inv]
      exact (inv_le_one₀ (abs_pos.mpr h₀)).2 hy
    refine ⟨arccos y⁻¹, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    rw [Real.cos_arccos (abs_le.mp h₁).1 (abs_le.mp h₁).2, inv_inv]
    exact ⟨inv_ne_zero h₀, rfl⟩

theorem exercise27b_pointwise {x : ℝ} (h₀ : 0 < x) (h₁ : x < π/4) :
    cos x < sin x/x ∧ sin x/x < 1 := by
  have h := exercise27a_sector_inequalities h₀ h₁
  have hp := Real.pi_pos
  have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  constructor
  · apply (lt_div_iff₀ h₀).2
    have ht := (lt_div_iff₀ (by positivity : 0<2*cos x)).1 h.2
    nlinarith
  · exact (div_lt_iff₀ h₀).2 (by linarith [h.1])

/-- Exercise 26(a), using the elementary cosine antiderivative. -/
theorem exercise26a_high_frequency (a b : ℝ) :
    Tendsto (fun lam : ℝ => ∫ x in a..b, sin (lam*x)) atTop (𝓝 0) := by
  have hbounded : ∀ᶠ lam in (atTop : Filter ℝ), |cos (lam*a) - cos (lam*b)| ≤ 2 :=
    Eventually.of_forall fun lam => by
      apply abs_le.mpr
      constructor <;> linarith [Real.neg_one_le_cos (lam*a), Real.cos_le_one (lam*a),
        Real.neg_one_le_cos (lam*b), Real.cos_le_one (lam*b)]
  have h := bdd_le_mul_tendsto_zero' 2 hbounded
    (show Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) from
      (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id).inv_tendsto_atTop)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
  have hd (x : ℝ) : HasDerivAt (fun t => -cos (lam*t)/lam) (sin (lam*x)) x := by
    have hh := ((Real.hasDerivAt_cos (lam*x)).comp x ((hasDerivAt_id x).const_mul lam)).neg.div_const lam
    convert hh using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (show IntervalIntegrable (fun x => sin (lam*x)) volume a b from
      (show Continuous (fun x => sin (lam*x)) by fun_prop).intervalIntegrable a b)]
  ring

end Spivak.Calculus.Chapter15.Exercises
