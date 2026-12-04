import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Spivak, Calculus, Chapter 17: Planetary Motion

Angular momentum, conic orbits, period ratios, and the converse
inverse-square theorem. The forward conic theorem assumes nonradial motion.
-/

open Set MeasureTheory intervalIntegral

namespace Spivak.Calculus.Chapter17

/-- The oriented determinant of two planar vectors. -/
def planeDet (p q : ℝ × ℝ) : ℝ := p.1*q.2-p.2*q.1

noncomputable def radialUnit (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)
noncomputable def angularUnit (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)

theorem radialUnit_derivative (θ : ℝ) :
    HasDerivAt radialUnit (angularUnit θ) θ :=
  (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)

theorem angularUnit_derivative (θ : ℝ) :
    HasDerivAt angularUnit (-radialUnit θ) θ :=
  (Real.hasDerivAt_sin θ).neg.prodMk (Real.hasDerivAt_cos θ)

theorem determinant_radial_angular (θ : ℝ) :
    planeDet (radialUnit θ) (angularUnit θ) = 1 := by
  unfold planeDet radialUnit angularUnit
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem deriv_fst_of_deriv {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun x => (f x).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf

private theorem deriv_snd_of_deriv {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun x => (f x).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf

/-- Differentiating the determinant gives the torque identity. -/
theorem angular_momentum_derivative {c v : ℝ → ℝ × ℝ} {a : ℝ × ℝ} {t : ℝ}
    (hc : HasDerivAt c (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun x => planeDet (c x) (v x)) (planeDet (c t) a) t := by
  have hd := ((deriv_fst_of_deriv hc).mul (deriv_snd_of_deriv hv)).sub
    ((deriv_snd_of_deriv hc).mul (deriv_fst_of_deriv hv))
  convert hd using 1
  unfold planeDet
  ring

/-- Outside the origin, the determinant test is equivalent to centrality. -/
theorem zero_determinant_iff_radial {p q : ℝ × ℝ} (hp : p ≠ 0) :
    planeDet p q = 0 ↔ ∃ k : ℝ, q = k • p := by
  constructor
  · intro h
    change p.1*q.2-p.2*q.1 = 0 at h
    by_cases hx : p.1 = 0
    · have hy : p.2 ≠ 0 := by
        intro h'
        apply hp
        exact Prod.ext hx h'
      have hq : q.1 = 0 := by
        rw [hx, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hy
      refine ⟨q.2/p.2, Prod.ext ?_ ?_⟩
      · change q.1 = q.2/p.2*p.1
        simp [hx,hq]
      · change q.2 = q.2/p.2*p.2
        rw [div_mul_cancel₀ _ hy]
    · refine ⟨q.1/p.1, Prod.ext ?_ ?_⟩
      · change q.1 = q.1/p.1*p.1
        rw [div_mul_cancel₀ _ hx]
      · change q.2 = q.1/p.1*p.2
        field_simp
        linarith
  · rintro ⟨k,rfl⟩
    change p.1*(k*p.2)-p.2*(k*p.1) = 0
    ring

/-- Theorem 1. For a twice differentiable trajectory avoiding the origin,
constancy of angular momentum is equivalent to radial acceleration. -/
theorem kepler_second_iff_central {c v a : ℝ → ℝ × ℝ}
    (hc : ∀ t, HasDerivAt c (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hno : ∀ t, c t ≠ 0) :
    (∃ M : ℝ, ∀ t, planeDet (c t) (v t) = M) ↔
      ∀ t, ∃ k : ℝ, a t = k • c t := by
  have hd (t : ℝ) := angular_momentum_derivative (hc t) (hv t)
  constructor
  · rintro ⟨M,hM⟩ t
    have h : (fun x => planeDet (c x) (v x)) = fun _ => M := funext hM
    have hdt := hd t
    rw [h] at hdt
    exact (zero_determinant_iff_radial (hno t)).mp (hdt.unique (hasDerivAt_const t M))
  · intro h
    refine ⟨planeDet (c 0) (v 0), fun t => ?_⟩
    refine is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => ?_) t 0
    rw [(hd x).deriv]
    exact (zero_determinant_iff_radial (hno x)).mpr (h x)

/-- Signed area swept from time zero, using half the determinant as its rate. -/
noncomputable def sweptArea (c v : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, planeDet (c s) (v s) / 2

theorem sweptArea_derivative {c v : ℝ → ℝ × ℝ}
    (hc : Continuous c) (hv : Continuous v) (t : ℝ) :
    HasDerivAt (sweptArea c v) (planeDet (c t) (v t) / 2) t := by
  have hd : Continuous (fun s => planeDet (c s) (v s) / 2) := by
    unfold planeDet
    fun_prop
  exact integral_hasDerivAt_right (hd.intervalIntegrable 0 t)
    (hd.stronglyMeasurableAtFilter _ _) hd.continuousAt

/-- Theorem 1 in equal-areas form: the signed area is proportional to time
exactly when the acceleration is central. -/
theorem equal_areas_iff_central {c v a : ℝ → ℝ × ℝ}
    (hc : ∀ t, HasDerivAt c (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hno : ∀ t, c t ≠ 0) :
    (∃ K : ℝ, ∀ t, sweptArea c v t = K*t) ↔ ∀ t, ∃ k : ℝ, a t = k • c t := by
  have hc' : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt
  have hv' : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  rw [← kepler_second_iff_central hc hv hno]
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨2*K, fun t => ?_⟩
    have hd := sweptArea_derivative hc' hv' t
    rw [show sweptArea c v = fun u => K*u from funext hK] at hd
    have hlin : HasDerivAt (fun u => K*u) K t := by
      simpa using (hasDerivAt_id t).const_mul K
    linarith only [hd.unique hlin]
  · rintro ⟨M,hM⟩
    refine ⟨M/2, fun t => ?_⟩
    simp only [sweptArea, hM, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Polar velocity in radial and angular coordinates. -/
theorem polar_velocity {r θ : ℝ → ℝ} {t dr dθ : ℝ}
    (hr : HasDerivAt r dr t) (hθ : HasDerivAt θ dθ t) :
    HasDerivAt (fun x => r x • radialUnit (θ x))
      (dr • radialUnit (θ t) + (r t*dθ) • angularUnit (θ t)) t := by
  have hcos := (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hsin := (Real.hasDerivAt_sin (θ t)).comp t hθ
  convert (hr.mul hcos).prodMk (hr.mul hsin) using 1
  apply Prod.ext
  · change dr*Real.cos (θ t) + r t*dθ*(-Real.sin (θ t)) =
      dr*Real.cos (θ t) + r t*(-Real.sin (θ t)*dθ)
    ring
  · change dr*Real.sin (θ t) + r t*dθ*Real.cos (θ t) =
      dr*Real.sin (θ t) + r t*(Real.cos (θ t)*dθ)
    ring

theorem polar_angular_momentum (r θ dr dθ : ℝ) :
    planeDet (r • radialUnit θ) (dr • radialUnit θ + (r*dθ) • angularUnit θ) = r^2*dθ := by
  change (r*Real.cos θ)*(dr*Real.sin θ + r*dθ*Real.cos θ) -
    (r*Real.sin θ)*(dr*Real.cos θ + r*dθ*(-Real.sin θ)) = r^2*dθ
  linear_combination r^2*dθ * Real.sin_sq_add_cos_sq θ

/-- The polar-area formula differentiated in time, as in equation (5).
The signed area is the integral in the angular coordinate. -/
theorem swept_area_rate {ρ θ : ℝ → ℝ} {θ₀ t dθ : ℝ}
    (hρ : Continuous ρ) (hθ : HasDerivAt θ dθ t) :
    HasDerivAt (fun x => (∫ φ in θ₀..θ x, (ρ φ)^2) / 2)
      ((ρ (θ t))^2*dθ/2) t := by
  have hc : Continuous (fun φ => (ρ φ)^2) := hρ.pow 2
  exact ((integral_hasDerivAt_right (hc.intervalIntegrable θ₀ (θ t))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).comp t hθ).div_const 2

/-- The polar equation of a focus conic is equivalent to the focus/directrix
distance equation when the eccentricity is positive. The unit normal of the
directrix is `(A/e, B/e)`. -/
theorem polar_conic_focus_directrix {r θ A B ℓ e : ℝ}
    (hr : 0 < r) (he : 0 < e) (hecc : e^2 = A^2+B^2)
    (h : r*(1 + A*Real.cos θ + B*Real.sin θ) = ℓ) :
    (A/e)^2+(B/e)^2 = 1 ∧
      √((r*Real.cos θ)^2+(r*Real.sin θ)^2) =
        e * |ℓ/e - ((A/e)*(r*Real.cos θ) + (B/e)*(r*Real.sin θ))| := by
  have hnorm : (r*Real.cos θ)^2+(r*Real.sin θ)^2 = r^2 := by
    linear_combination r^2 * Real.sin_sq_add_cos_sq θ
  have hline : ℓ/e - ((A/e)*(r*Real.cos θ) + (B/e)*(r*Real.sin θ)) = r/e := by
    field_simp
    linarith only [h]
  constructor
  · field_simp
    nlinarith only [hecc]
  · rw [hnorm, Real.sqrt_sq hr.le, hline, abs_of_pos (div_pos hr he)]
    field_simp

/-- A fixed polar phase corresponds to a fixed unit normal of the directrix.
When eccentricity is zero, the polar equation instead gives a circle. -/
theorem polar_conic_geometry {r θ ℓ ε φ : ℝ}
    (hr : 0 < r) (he : 0 ≤ ε)
    (h : r*(1 + ε*Real.cos (θ-φ)) = ℓ) :
    (ε = 0 ∧ r = ℓ) ∨
    (0 < ε ∧ √((r*Real.cos θ)^2+(r*Real.sin θ)^2) =
      ε * |ℓ/ε - (Real.cos φ*(r*Real.cos θ) + Real.sin φ*(r*Real.sin θ))|) := by
  rcases he.eq_or_lt with hzero | hpos
  · left
    have he' : ε = 0 := hzero.symm
    exact ⟨he', by simpa [he'] using h⟩
  · right
    refine ⟨hpos, ?_⟩
    have hh : r * (1 + (ε*Real.cos φ)*Real.cos θ + (ε*Real.sin φ)*Real.sin θ) = ℓ := by
      rw [Real.cos_sub] at h
      linarith only [h]
    have hsq : ε^2 = (ε*Real.cos φ)^2+(ε*Real.sin φ)^2 := by
      linear_combination -ε^2 * Real.sin_sq_add_cos_sq φ
    have hdist := (polar_conic_focus_directrix hr hpos hsq hh).2
    have hc : ε*Real.cos φ/ε = Real.cos φ := by field_simp
    have hs : ε*Real.sin φ/ε = Real.sin φ := by field_simp
    simpa only [hc, hs] using hdist

end Spivak.Calculus.Chapter17

namespace Spivak.Calculus.Chapter17

/-- Integrating the coordinate acceleration using the angular-momentum
identity gives the velocity components as functions of the angle.
The proof works directly in time, so no global inverse angle is needed. -/
theorem inverseSquare_velocity {r θ ω vx vy : ℝ → ℝ} {H M : ℝ}
    (hM : M ≠ 0) (hr : ∀ t, 0 < r t)
    (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hm : ∀ t, (r t)^2 * ω t = M)
    (hx : ∀ t, HasDerivAt vx (-(H / (r t)^2) * Real.cos (θ t)) t)
    (hy : ∀ t, HasDerivAt vy (-(H / (r t)^2) * Real.sin (θ t)) t) :
    ∃ A B : ℝ, ∀ t,
      vx t = -(H/M) * Real.sin (θ t) + A ∧
      vy t = (H/M) * Real.cos (θ t) + B := by
  let Fx : ℝ → ℝ := fun t => vx t + (H/M) * Real.sin (θ t)
  let Fy : ℝ → ℝ := fun t => vy t - (H/M) * Real.cos (θ t)
  have hc (t : ℝ) : H/M * ω t = H/(r t)^2 := by
    have hn := (hr t).ne'
    field_simp [hn,hM]
    nlinarith only [congrArg (fun z => H * z) (hm t)]
  have hFx (t : ℝ) : HasDerivAt Fx 0 t := by
    have hs := ((Real.hasDerivAt_sin (θ t)).comp t (hθ t)).const_mul (H/M)
    have hd := (hx t).add hs
    convert hd using 1
    dsimp
    rw [mul_left_comm (H/M), hc t]
    ring
  have hFy (t : ℝ) : HasDerivAt Fy 0 t := by
    have hs := ((Real.hasDerivAt_cos (θ t)).comp t (hθ t)).const_mul (H/M)
    have hd := (hy t).sub hs
    convert hd using 1
    dsimp
    rw [mul_left_comm (H/M), hc t]
    ring
  refine ⟨Fx 0, Fy 0, fun t => ⟨?_, ?_⟩⟩
  · have hh := is_const_of_deriv_eq_zero (fun u => (hFx u).differentiableAt)
      (fun u => (hFx u).deriv) t 0
    change vx t + (H/M) * Real.sin (θ t) = Fx 0 at hh
    linarith only [hh]
  · have hh := is_const_of_deriv_eq_zero (fun u => (hFy u).differentiableAt)
      (fun u => (hFy u).deriv) t 0
    change vy t - (H/M) * Real.cos (θ t) = Fy 0 at hh
    linarith only [hh]

/-- Phase-amplitude form of the trigonometric part of the conic equation. -/
theorem conic_phase (p q : ℝ) :
    ∃ e : ℝ, 0 ≤ e ∧ ∃ φ : ℝ, ∀ θ,
      p * Real.cos θ + q * Real.sin θ = e * Real.cos (θ-φ) := by
  let z : ℂ := ⟨p,q⟩
  refine ⟨‖z‖, norm_nonneg z, Complex.arg z, ?_⟩
  intro θ
  have hp : ‖z‖ * Real.cos (Complex.arg z) = p := Complex.norm_mul_cos_arg z
  have hq : ‖z‖ * Real.sin (Complex.arg z) = q := Complex.norm_mul_sin_arg z
  rw [← hp, ← hq, Real.cos_sub]
  ring

/-- Theorem 2 (nonradial case). A trajectory with inverse-square
acceleration lies on a conic with the force center as focus. Here the
conic is represented by its polar equation, with positive semilatus
rectum (M^2/H) and eccentricity (e). The explicit velocity and angle
witnesses rule out spurious solutions from totalized `deriv`. -/
theorem inverseSquare_polar_conic {r θ ω vx vy : ℝ → ℝ} {H M : ℝ}
    (hH : 0 < H) (hM : M ≠ 0) (hr : ∀ t, 0 < r t)
    (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hposx : ∀ t, HasDerivAt (fun s => r s * Real.cos (θ s)) (vx t) t)
    (hposy : ∀ t, HasDerivAt (fun s => r s * Real.sin (θ s)) (vy t) t)
    (hrdiff : ∀ t, DifferentiableAt ℝ r t)
    (hm : ∀ t, (r t)^2 * ω t = M)
    (hx : ∀ t, HasDerivAt vx (-(H / (r t)^2) * Real.cos (θ t)) t)
    (hy : ∀ t, HasDerivAt vy (-(H / (r t)^2) * Real.sin (θ t)) t) :
    ∃ e : ℝ, 0 ≤ e ∧ ∃ φ : ℝ, ∀ t,
      r t * (1 + e * Real.cos (θ t-φ)) = M^2/H := by
  obtain ⟨A,B,hvel⟩ := inverseSquare_velocity hM hr hθ hm hx hy
  obtain ⟨e,he,φ,hphase⟩ := conic_phase (B*M/H) (-A*M/H)
  refine ⟨e,he,φ,fun t => ?_⟩
  have hxd := (hrdiff t).hasDerivAt.mul ((Real.hasDerivAt_cos (θ t)).comp t (hθ t))
  have hyd := (hrdiff t).hasDerivAt.mul ((Real.hasDerivAt_sin (θ t)).comp t (hθ t))
  have hdet : r t * Real.cos (θ t) * vy t - r t * Real.sin (θ t) * vx t = M := by
    rw [(hposx t).unique hxd, (hposy t).unique hyd, ← hm t]
    simp only [Function.comp_apply]
    nlinarith only [congrArg (fun x => (r t)^2 * ω t * x) (Real.sin_sq_add_cos_sq (θ t))]
  rw [(hvel t).1, (hvel t).2] at hdet
  rw [← hphase]
  have hH' := hH.ne'
  field_simp [hH']
  have hp : r t * (H + B*M*Real.cos (θ t) - A*M*Real.sin (θ t)) = M^2 := by
    calc
      r t * (H + B*M*Real.cos (θ t) - A*M*Real.sin (θ t)) =
          M * (r t * Real.cos (θ t) * ((H/M) * Real.cos (θ t) + B) -
               r t * Real.sin (θ t) * (-(H/M) * Real.sin (θ t) + A)) := by
        field_simp
        nlinarith only [congrArg (fun z => r t * H * z)
          (Real.sin_sq_add_cos_sq (θ t))]
      _ = M^2 := by rw [hdet]; ring
  nlinarith only [hp]

/-- Inverse-square acceleration conserves the signed angular momentum.
This supplies the constant (M) in the nonradial orbit theorem. -/
theorem inverseSquare_momentum_conserved {r θ ω vx vy : ℝ → ℝ} {H : ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hposx : ∀ t, HasDerivAt (fun s => r s * Real.cos (θ s)) (vx t) t)
    (hposy : ∀ t, HasDerivAt (fun s => r s * Real.sin (θ s)) (vy t) t)
    (hrdiff : ∀ t, DifferentiableAt ℝ r t)
    (hx : ∀ t, HasDerivAt vx (-(H / (r t)^2) * Real.cos (θ t)) t)
    (hy : ∀ t, HasDerivAt vy (-(H / (r t)^2) * Real.sin (θ t)) t)
    (t₀ : ℝ) : ∀ t, (r t)^2 * ω t = (r t₀)^2 * ω t₀ := by
  let L : ℝ → ℝ := fun t =>
    r t * Real.cos (θ t) * vy t - r t * Real.sin (θ t) * vx t
  have hL (t : ℝ) : HasDerivAt L 0 t := by
    have hd := ((hposx t).mul (hy t)).sub ((hposy t).mul (hx t))
    convert hd using 1
    ring
  have he (t : ℝ) : L t = (r t)^2 * ω t := by
    have hxd := (hrdiff t).hasDerivAt.mul ((Real.hasDerivAt_cos (θ t)).comp t (hθ t))
    have hyd := (hrdiff t).hasDerivAt.mul ((Real.hasDerivAt_sin (θ t)).comp t (hθ t))
    dsimp [L]
    rw [(hposx t).unique hxd, (hposy t).unique hyd]
    simp only [Function.comp_apply]
    nlinarith only [congrArg (fun x => (r t)^2 * ω t * x) (Real.sin_sq_add_cos_sq (θ t))]
  intro t
  rw [← he t, ← he t₀]
  exact is_const_of_deriv_eq_zero (fun u => (hL u).differentiableAt)
    (fun u => (hL u).deriv) t t₀

/-- Theorem 2 stated directly from the inverse-square law. Nonzero
angular momentum at a single time is the nonradial hypothesis. -/
theorem inverseSquare_nonradial_conic {r θ ω vx vy : ℝ → ℝ} {H : ℝ}
    (hH : 0 < H) (hr : ∀ t, 0 < r t)
    (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hposx : ∀ t, HasDerivAt (fun s => r s * Real.cos (θ s)) (vx t) t)
    (hposy : ∀ t, HasDerivAt (fun s => r s * Real.sin (θ s)) (vy t) t)
    (hrdiff : ∀ t, DifferentiableAt ℝ r t)
    (hx : ∀ t, HasDerivAt vx (-(H / (r t)^2) * Real.cos (θ t)) t)
    (hy : ∀ t, HasDerivAt vy (-(H / (r t)^2) * Real.sin (θ t)) t)
    {t₀ : ℝ} (hω : ω t₀ ≠ 0) :
    ∃ e : ℝ, 0 ≤ e ∧ ∃ φ : ℝ, ∀ t,
      r t * (1 + e * Real.cos (θ t-φ)) = ((r t₀)^2 * ω t₀)^2/H :=
  inverseSquare_polar_conic hH (mul_ne_zero (pow_ne_zero _ (hr t₀).ne') hω)
    hr hθ hposx hposy hrdiff (inverseSquare_momentum_conserved hθ hposx hposy hrdiff hx hy t₀)
    hx hy

end Spivak.Calculus.Chapter17

namespace Spivak.Calculus.Chapter17

section PolarAcceleration

variable {r θ r₁ θ₁ r₂ θ₂ : ℝ → ℝ}

/-- The position of a trajectory specified by its radius and polar angle. -/
noncomputable def polarPosition (r θ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (r t * Real.cos (θ t), r t * Real.sin (θ t))

/-- The velocity of the polar trajectory in Cartesian coordinates. -/
noncomputable def polarVelocity (r θ r₁ θ₁ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (r₁ t * Real.cos (θ t) - r t * θ₁ t * Real.sin (θ t),
   r₁ t * Real.sin (θ t) + r t * θ₁ t * Real.cos (θ t))

theorem polarPosition_hasDerivAt {t : ℝ}
    (hr : HasDerivAt r (r₁ t) t) (hθ : HasDerivAt θ (θ₁ t) t) :
    HasDerivAt (polarPosition r θ) (polarVelocity r θ r₁ θ₁ t) t := by
  have hc := (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hs := (Real.hasDerivAt_sin (θ t)).comp t hθ
  convert (hr.mul hc).prodMk (hr.mul hs) using 1
  simp only [polarVelocity, Function.comp_apply, Prod.mk.injEq]
  constructor <;> ring

/-- The radial and transverse components of the acceleration. -/
theorem polarVelocity_hasDerivAt {t : ℝ}
    (hr : HasDerivAt r (r₁ t) t) (hθ : HasDerivAt θ (θ₁ t) t)
    (hr₁ : HasDerivAt r₁ (r₂ t) t) (hθ₁ : HasDerivAt θ₁ (θ₂ t) t) :
    HasDerivAt (polarVelocity r θ r₁ θ₁)
      ((r₂ t - r t * θ₁ t ^ 2) * Real.cos (θ t) -
        (2 * r₁ t * θ₁ t + r t * θ₂ t) * Real.sin (θ t),
       (r₂ t - r t * θ₁ t ^ 2) * Real.sin (θ t) +
        (2 * r₁ t * θ₁ t + r t * θ₂ t) * Real.cos (θ t)) t := by
  have hc := (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hs := (Real.hasDerivAt_sin (θ t)).comp t hθ
  have hprod := hr.mul hθ₁
  convert ((hr₁.mul hc).sub (hprod.mul hs)).prodMk
    ((hr₁.mul hs).add (hprod.mul hc)) using 1
  simp only [Function.comp_apply, Pi.mul_apply, Prod.mk.injEq]
  constructor <;> ring

/-- From the polar conic equation and constant angular momentum, the radial
velocity is proportional to the sine of the polar angle. -/
theorem conic_radial_velocity {ℓ ε M : ℝ} (hℓ : ℓ ≠ 0)
    (hr : ∀ t, HasDerivAt r (r₁ t) t)
    (hθ : ∀ t, HasDerivAt θ (θ₁ t) t)
    (hconic : ∀ t, r t * (1 + ε * Real.cos (θ t)) = ℓ)
    (hmomentum : ∀ t, r t ^ 2 * θ₁ t = M) (t : ℝ) :
    r₁ t = ε * M / ℓ * Real.sin (θ t) := by
  have hc := ((Real.hasDerivAt_cos (θ t)).comp t (hθ t)).const_mul ε
  have hd := (hr t).mul (hc.const_add 1)
  have he : (fun x => r x * (1 + ε * (Real.cos ∘ θ) x)) = fun _ => ℓ := funext hconic
  change HasDerivAt (fun x => r x * (1 + ε * (Real.cos ∘ θ) x)) _ t at hd
  rw [he] at hd
  have hz := hd.unique (hasDerivAt_const t ℓ)
  simp only [Function.comp_apply] at hz
  have hmul : r₁ t * ℓ = ε * M * Real.sin (θ t) := by
    linear_combination r t * hz - r₁ t * hconic t +
      ε * Real.sin (θ t) * hmomentum t
  calc
    r₁ t = (ε * M * Real.sin (θ t)) / ℓ := (eq_div_iff hℓ).mpr hmul
    _ = ε * M / ℓ * Real.sin (θ t) := by ring

/-- Chapter 17, Theorem 4. A polar conic with nonzero radius and constant signed
angular momentum obeys an inverse-square acceleration law. For an ellipse,
`ℓ` is the semilatus rectum and `ε` the eccentricity. -/
theorem ellipse_inverse_square_acceleration {ℓ ε M : ℝ} (hℓ : ℓ ≠ 0)
    (hr₀ : ∀ t, r t ≠ 0)
    (hr : ∀ t, HasDerivAt r (r₁ t) t)
    (hθ : ∀ t, HasDerivAt θ (θ₁ t) t)
    (hr₁ : ∀ t, HasDerivAt r₁ (r₂ t) t)
    (hθ₁ : ∀ t, HasDerivAt θ₁ (θ₂ t) t)
    (hconic : ∀ t, r t * (1 + ε * Real.cos (θ t)) = ℓ)
    (hmomentum : ∀ t, r t ^ 2 * θ₁ t = M) (t : ℝ) :
    HasDerivAt (polarVelocity r θ r₁ θ₁)
      ((-(M^2 / ℓ) / r t^2) * Real.cos (θ t),
       (-(M^2 / ℓ) / r t^2) * Real.sin (θ t)) t := by
  have hvel : r₁ = fun x => ε * M / ℓ * Real.sin (θ x) :=
    funext (conic_radial_velocity hℓ hr hθ hconic hmomentum)
  have hd := ((Real.hasDerivAt_sin (θ t)).comp t (hθ t)).const_mul (ε * M / ℓ)
  have hd' := hr₁ t
  rw [hvel] at hd'
  have hrad₂ : r₂ t = (ε * M / ℓ) * (Real.cos (θ t) * θ₁ t) :=
    hd'.unique hd
  have hm := ((hr t).pow 2).mul (hθ₁ t)
  change HasDerivAt (fun x => r x^2 * θ₁ x) _ t at hm
  rw [funext hmomentum] at hm
  have hz := hm.unique (hasDerivAt_const t M)
  have htrans : 2 * r₁ t * θ₁ t + r t * θ₂ t = 0 := by
    apply (mul_eq_zero.mp (show r t * (2 * r₁ t * θ₁ t + r t * θ₂ t) = 0 by
      norm_num at hz
      linear_combination hz)).resolve_left (hr₀ t)
  have hθexp : θ₁ t = M / r t ^ 2 := by
    apply (eq_div_iff (pow_ne_zero _ (hr₀ t))).mpr
    simpa only [mul_comm] using hmomentum t
  have hrad : r₂ t - r t * θ₁ t ^ 2 = -(M^2 / ℓ) / r t^2 := by
    rw [hrad₂, hθexp]
    field_simp [hr₀ t, hℓ]
    linear_combination M^2 * (hconic t)
  rw [← hrad]
  simpa only [htrans, zero_mul, sub_zero, add_zero] using
    polarVelocity_hasDerivAt (hr t) (hθ t) (hr₁ t) (hθ₁ t)

/-- The acceleration of the position curve itself is the inverse-square
radial vector. The positive force constant is `M²/ℓ` when `ℓ > 0`
and the motion has nonzero angular momentum. -/
theorem ellipse_position_second_derivative {ℓ ε M : ℝ} (hℓ : 0 < ℓ)
    (hr₀ : ∀ t, 0 < r t)
    (hr : ∀ t, HasDerivAt r (r₁ t) t)
    (hθ : ∀ t, HasDerivAt θ (θ₁ t) t)
    (hr₁ : ∀ t, HasDerivAt r₁ (r₂ t) t)
    (hθ₁ : ∀ t, HasDerivAt θ₁ (θ₂ t) t)
    (hconic : ∀ t, r t * (1 + ε * Real.cos (θ t)) = ℓ)
    (hmomentum : ∀ t, r t ^ 2 * θ₁ t = M) (t : ℝ) :
    HasDerivAt (deriv (polarPosition r θ))
      ((-(M^2 / ℓ) / r t^2) * Real.cos (θ t),
       (-(M^2 / ℓ) / r t^2) * Real.sin (θ t)) t := by
  have hvel : deriv (polarPosition r θ) = polarVelocity r θ r₁ θ₁ := by
    funext x
    exact (polarPosition_hasDerivAt (hr x) (hθ x)).deriv
  rw [hvel]
  exact ellipse_inverse_square_acceleration hℓ.ne' (fun x => (hr₀ x).ne')
    hr hθ hr₁ hθ₁ hconic hmomentum t

end PolarAcceleration
end Spivak.Calculus.Chapter17

open Set MeasureTheory intervalIntegral

namespace Spivak.Calculus.Chapter17.Period

/-- Completing the square in the polar focus equation gives the Cartesian ellipse. -/
theorem focus_polar_to_cartesian {r θ e l : ℝ}
    (he : 0 < 1 - e^2) (hf : r * (1 + e * Real.cos θ) = l) :
    (1-e^2) * (r * Real.cos θ + l*e/(1-e^2))^2 +
      (r * Real.sin θ)^2 = l^2/(1-e^2) := by
  have hrad : r^2 = (r*Real.cos θ)^2 + (r*Real.sin θ)^2 := by
    calc
      r^2 = r^2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = _ := by ring
  have hlin : r = l - e * (r * Real.cos θ) := by linarith only [hf]
  have hsq : (l - e * (r * Real.cos θ))^2 =
      (r*Real.cos θ)^2 + (r*Real.sin θ)^2 := hlin ▸ hrad
  have hcomplete :
      (1-e^2) * (r * Real.cos θ + l*e/(1-e^2))^2 +
        (r * Real.sin θ)^2 - l^2/(1-e^2) =
      (r*Real.cos θ)^2 + (r*Real.sin θ)^2 - (l-e*(r*Real.cos θ))^2 := by
    field_simp [he.ne']
    ring
  rw [hsq, sub_self] at hcomplete
  exact sub_eq_zero.mp hcomplete

/-- The focus polar parameter and eccentricity determine the semiaxes. -/
theorem semiaxes_from_polar {l e : ℝ} (hl : 0 < l) (he : 0 < 1-e^2) :
    let a := l / (1-e^2)
    let b := l / Real.sqrt (1-e^2)
    0 < a ∧ 0 < b ∧ b^2 = a*l := by
  dsimp only
  refine ⟨div_pos hl he, div_pos hl (Real.sqrt_pos.2 he), ?_⟩
  rw [div_pow, Real.sq_sqrt he.le]
  ring

/-- The translated focus coordinates lie on the ellipse with the indicated
semimajor and semiminor axes. -/
theorem focus_polar_semiaxis_equation {r θ e l : ℝ} (hl : 0 < l) (he : 0 < 1-e^2)
    (hf : r * (1 + e * Real.cos θ) = l) :
    let a := l/(1-e^2)
    let b := l/Real.sqrt (1-e^2)
    ((r*Real.cos θ+a*e)/a)^2 + ((r*Real.sin θ)/b)^2 = 1 := by
  dsimp only
  have hcenter : l/(1-e^2)*e = l*e/(1-e^2) := by ring
  rw [hcenter, div_pow, div_pow, div_pow, div_pow, Real.sq_sqrt he.le]
  have hh := focus_polar_to_cartesian he hf
  field_simp [hl.ne', he.ne'] at hh ⊢
  linear_combination hh

/-- Area via vertical slices, with the horizontal coordinate scaled by the
semimajor axis. -/
noncomputable def ellipseArea (a b : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (2*a*b) * Real.sqrt (1-x^2)

theorem ellipseArea_eq (a b : ℝ) : ellipseArea a b = Real.pi * a * b := by
  rw [ellipseArea, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  ring

/-- A constant areal velocity integrates to the area swept over one period. -/
theorem sweptArea_eq {A : ℝ → ℝ} {m T : ℝ}
    (hA : ContinuousOn A (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt A (m/2) t)
    (hT : 0 ≤ T) (hzero : A 0 = 0) :
    A T = m*T/2 := by
  have h := integral_eq_sub_of_hasDerivAt_of_le hT hA hderiv
    (intervalIntegral.intervalIntegrable_const : IntervalIntegrable (fun _ => m/2) volume 0 T)
  simp only [intervalIntegral.integral_const, hzero, sub_zero, smul_eq_mul] at h
  rw [← mul_div_assoc, mul_comm T m] at h
  exact h.symm

/-- Angular momentum is twice the ellipse area divided by the period. -/
theorem angularMomentum_of_period {A : ℝ → ℝ} {m T a b : ℝ}
    (hA : ContinuousOn A (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt A (m/2) t)
    (hT : 0 < T) (hzero : A 0 = 0) (hfull : A T = ellipseArea a b) :
    m = 2*Real.pi*a*b/T := by
  have h := sweptArea_eq hA hderiv hT.le hzero
  rw [hfull, ellipseArea_eq] at h
  apply (eq_div_iff hT.ne').2
  linarith only [h]

/-- Chapter 17's conversion from areal momentum to the inverse-square constant. -/
theorem forceConstant_eq {m T a b l : ℝ} (hT : T ≠ 0) (hl : l ≠ 0)
    (haxes : b^2 = a*l) (hperiod : m = 2*Real.pi*a*b/T) :
    m^2/l = 4*Real.pi^2*a^3/T^2 := by
  rw [hperiod, div_pow]
  have h : (2*Real.pi*a*b)^2 = 4*Real.pi^2*a^3*l := by
    calc
      (2*Real.pi*a*b)^2 = (4*Real.pi^2*a^2)*b^2 := by ring
      _ = _ := by rw [haxes]; ring
  rw [h]
  field_simp

/-- For an elliptical orbit, these are the positive periods and semiaxes,
the focal parameter, and the angular momentum after one full sweep. -/
structure EllipticOrbitData where
  a : ℝ
  b : ℝ
  l : ℝ
  T : ℝ
  m : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  l_pos : 0 < l
  T_pos : 0 < T
  axes : b^2 = a*l
  period : m = 2*Real.pi*a*b/T

noncomputable def EllipticOrbitData.forceConstant (o : EllipticOrbitData) : ℝ :=
  o.m^2/o.l

theorem EllipticOrbitData.forceConstant_formula (o : EllipticOrbitData) :
    o.forceConstant = 4*Real.pi^2*o.a^3/o.T^2 :=
  forceConstant_eq o.T_pos.ne' o.l_pos.ne' o.axes o.period

/-- Kepler's third law, in the equivalent constant-ratio formulation:
a single inverse-square constant for a family of elliptical orbits is
equivalent to a single period-squared / semimajor-axis-cubed ratio. -/
theorem keplerThirdLaw_iff_common_forceConstant {ι : Type*} (orbit : ι → EllipticOrbitData) :
    (∃ K : ℝ, 0 < K ∧ ∀ i, (orbit i).T^2/(orbit i).a^3 = K) ↔
    (∃ G : ℝ, 0 < G ∧ ∀ i, (orbit i).forceConstant = G) := by
  have hprod (i : ι) :
      (orbit i).forceConstant * ((orbit i).T^2/(orbit i).a^3) = 4*Real.pi^2 := by
    have ha := (orbit i).a_pos.ne'
    have hT := (orbit i).T_pos.ne'
    rw [EllipticOrbitData.forceConstant_formula]
    field_simp
  constructor
  · rintro ⟨K, hK, hk⟩
    refine ⟨4*Real.pi^2/K, by positivity, fun i => ?_⟩
    apply (eq_div_iff hK.ne').2
    simpa only [hk i] using hprod i
  · rintro ⟨G, hG, hg⟩
    refine ⟨4*Real.pi^2/G, by positivity, fun i => ?_⟩
    apply (eq_div_iff hG.ne').2
    simpa only [hg i, mul_comm G] using hprod i


/-- The acceleration with inverse-square magnitude coefficient `G` and
direction toward the focus. -/
noncomputable def radialInverseSquare (G r θ : ℝ) : ℝ × ℝ :=
  (-G/r^2 * Real.cos θ, -G/r^2 * Real.sin θ)

private theorem radialInverseSquare_injective {r θ : ℝ} (hr : r ≠ 0) :
    Function.Injective (fun G => radialInverseSquare G r θ) := by
  intro G H h
  obtain hc | hs : Real.cos θ ≠ 0 ∨ Real.sin θ ≠ 0 := by
    by_cases hc : Real.cos θ = 0
    · right
      intro hs
      have hh := Real.sin_sq_add_cos_sq θ
      simp [hc, hs] at hh
    · exact Or.inl hc
  · have hc' := congrArg Prod.fst h
    change -G/r^2 * Real.cos θ = -H/r^2 * Real.cos θ at hc'
    have hd := mul_right_cancel₀ hc hc'
    have he := (div_left_inj' (pow_ne_zero 2 hr)).1 hd
    exact neg_injective he
  · have hs' := congrArg Prod.snd h
    change -G/r^2 * Real.sin θ = -H/r^2 * Real.sin θ at hs'
    have hd := mul_right_cancel₀ hs hs'
    have he := (div_left_inj' (pow_ne_zero 2 hr)).1 hd
    exact neg_injective he

/-- In a family of noncollision elliptical orbits with the individual
inverse-square law, Kepler's period ratio is constant precisely when the
same inverse-square law holds for all the accelerations. -/
theorem keplerThirdLaw_iff_common_acceleration {ι : Type*}
    (orbit : ι → EllipticOrbitData) (r θ : ι → ℝ → ℝ)
    (acc : ι → ℝ → ℝ × ℝ)
    (hr : ∀ i : ι, r i 0 ≠ 0)
    (hacc : ∀ i t, acc i t = radialInverseSquare (orbit i).forceConstant (r i t) (θ i t)) :
    (∃ K : ℝ, 0 < K ∧ ∀ i, (orbit i).T^2/(orbit i).a^3 = K) ↔
    (∃ G : ℝ, 0 < G ∧ ∀ i t, acc i t = radialInverseSquare G (r i t) (θ i t)) := by
  rw [keplerThirdLaw_iff_common_forceConstant]
  constructor
  · rintro ⟨G, hG, h⟩
    exact ⟨G, hG, fun i t => (hacc i t).trans (by rw [h i])⟩
  · rintro ⟨G, hG, h⟩
    exact ⟨G, hG, fun i => radialInverseSquare_injective (θ := θ i 0) (hr i)
      ((hacc i 0).symm.trans (h i 0))⟩

end Spivak.Calculus.Chapter17.Period

namespace Spivak.Calculus.Chapter17

/-- The common-acceleration formulation applied to twice differentiable
elliptical trajectories satisfying the polar equation and the period data. -/
theorem keplerThirdLaw_for_elliptic_trajectories {ι : Type*}
    (orbit : ι → Period.EllipticOrbitData)
    (r θ r₁ θ₁ r₂ θ₂ : ι → ℝ → ℝ) (ε : ι → ℝ)
    (hr₀ : ∀ i t, 0 < r i t)
    (hr : ∀ i t, HasDerivAt (r i) (r₁ i t) t)
    (hθ : ∀ i t, HasDerivAt (θ i) (θ₁ i t) t)
    (hr₁ : ∀ i t, HasDerivAt (r₁ i) (r₂ i t) t)
    (hθ₁ : ∀ i t, HasDerivAt (θ₁ i) (θ₂ i t) t)
    (hconic : ∀ i t, r i t * (1 + ε i * Real.cos (θ i t)) = (orbit i).l)
    (hmomentum : ∀ i t, (r i t)^2 * θ₁ i t = (orbit i).m) :
    (∃ K : ℝ, 0 < K ∧ ∀ i, (orbit i).T^2/(orbit i).a^3 = K) ↔
    (∃ G : ℝ, 0 < G ∧ ∀ i t,
      deriv (deriv (polarPosition (r i) (θ i))) t =
        Period.radialInverseSquare G (r i t) (θ i t)) := by
  apply Period.keplerThirdLaw_iff_common_acceleration orbit r θ
    (fun i => deriv (deriv (polarPosition (r i) (θ i))))
    (fun i => (hr₀ i 0).ne')
  intro i t
  exact (ellipse_position_second_derivative (orbit i).l_pos (hr₀ i)
    (hr i) (hθ i) (hr₁ i) (hθ₁ i) (hconic i) (hmomentum i) t).deriv

end Spivak.Calculus.Chapter17
