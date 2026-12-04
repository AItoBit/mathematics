import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic
import calculus.Chapter13

/-! # Spivak, Calculus, Chapter 14: The Fundamental Theorem of Calculus

Fundamental theorems, variable limits, and selected exercises. The auxiliary
oriented interval integral results state their own integrability assumptions.
-/

open Set Filter MeasureTheory intervalIntegral Topology
open scoped Interval

namespace Spivak.Calculus.Chapter14

/-! ## Fundamental theorem for the oriented interval integral

Continuity of the integrand in the first theorem is local. The derivative
within the closed interval includes both endpoints.
-/

/-- First Fundamental Theorem, including the one-sided endpoint interpretation. -/
theorem first_fundamental_within {f : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Icc a b) (hf : IntervalIntegrable f volume a b)
    (hcont : ContinuousWithinAt f (Icc a b) c) :
    HasDerivWithinAt (fun x => ∫ t in a..x, f t) (f c) (Icc a b) c := by
  letI : Fact (c ∈ Icc a b) := ⟨hc⟩
  have hab : a ≤ b := hc.1.trans hc.2
  have hac : IntervalIntegrable f volume a c := hf.mono_set (by
    rw [uIcc_of_le hc.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hc.2)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf
  exact integral_hasDerivWithinAt_right (s := Icc a b) (t := Icc a b) hac
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable self_mem_nhdsWithin) hcont

/-- First Fundamental Theorem at an interior point. -/
theorem first_fundamental {f : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hf : IntervalIntegrable f volume a b)
    (hcont : ContinuousWithinAt f (Icc a b) c) :
    HasDerivAt (fun x => ∫ t in a..x, f t) (f c) c :=
  (first_fundamental_within (Ioo_subset_Icc_self hc) hf hcont).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hc.1 hc.2) Ioo_subset_Icc_self)

/-- Second Fundamental Theorem. The primitive need only be continuous at
the endpoints, and the integrand may be discontinuous. -/
theorem second_fundamental {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt g (f x) x) :
    (∫ x in a..b, f x) = g b - g a :=
  integral_eq_sub_of_hasDerivAt_of_le hab hg hderiv hf

/-- The chapter's corollary for continuous integrands and an antiderivative. -/
theorem continuous_integrand_antiderivative {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (f x) x) :
    (∫ x in a..b, f x) = g b - g a := by
  exact integral_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le hab] using hg) (hf.intervalIntegrable_of_Icc hab)

/-- Differentiation of the primitive of a globally continuous integrand. -/
theorem primitive_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x :=
  integral_hasDerivAt_right (hf.intervalIntegrable a x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- The chain rule for a variable upper limit. -/
theorem variable_upper_limit {f g : ℝ → ℝ} {a x d : ℝ}
    (hf : Continuous f) (hg : HasDerivAt g d x) :
    HasDerivAt (fun y => ∫ t in a..g y, f t) (f (g x) * d) x :=
  (primitive_hasDerivAt hf a (g x)).comp x hg

/-- The chain rule with both integration limits variable. -/
theorem variable_limits {f u v : ℝ → ℝ} {x du dv : ℝ}
    (hf : Continuous f) (hu : HasDerivAt u du x) (hv : HasDerivAt v dv x) :
    HasDerivAt (fun y => ∫ t in u y..v y, f t) (f (v x) * dv - f (u x) * du) x := by
  have h := (variable_upper_limit (a := 0) hf hv).sub
    (variable_upper_limit (a := 0) hf hu)
  have he : (fun y => ∫ t in u y..v y, f t) =
      (fun y => ∫ t in (0:ℝ)..v y, f t) - (fun y => ∫ t in (0:ℝ)..u y, f t) := by
    funext y
    change (∫ t in u y..v y, f t) = (∫ t in (0:ℝ)..v y, f t) - ∫ t in (0:ℝ)..u y, f t
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 (u y))
      (hf.intervalIntegrable (u y) (v y)), add_sub_cancel_left]
  exact he.symm ▸ h

/-- Changing the integrand at one point leaves its primitive unchanged.
Its derivative at that point can therefore differ from the new integrand. -/
theorem singleton_spike_primitive (a c : ℝ) :
    HasDerivAt (fun x => ∫ t in a..x, if t = c then (1:ℝ) else 0) 0 c := by
  have ha : ∀ᵐ t : ℝ ∂volume, t ≠ c := by
    rw [ae_iff]
    simp
  have he : (fun x => ∫ t in a..x, if t = c then (1:ℝ) else 0) = fun _ => 0 := by
    funext x
    calc
      (∫ t in a..x, if t = c then (1:ℝ) else 0) = ∫ _ in a..x, (0:ℝ) :=
        integral_congr_ae (ha.mono fun t ht _ => if_neg ht)
      _ = 0 := by simp
  rw [he]
  exact hasDerivAt_const c 0

end Spivak.Calculus.Chapter14

open Set BoxIntegral
open scoped BoxIntegral

namespace Spivak.Calculus.Chapter14

/-- The second fundamental theorem for the tagged Riemann integral.
The integrand need only be integrable. The antiderivative is continuous at
the endpoints and has the stated derivative in the interior. -/
theorem tagged_riemann_ftc₂ {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt g (f x) x)
    (hf : BoxIntegral.Integrable (⟨fun _ => a, fun _ => b, fun _ => hab⟩ : Box (Fin 1))
      IntegrationParams.Riemann (fun x => f (x 0)) BoxAdditiveMap.volume) :
    BoxIntegral.integral (⟨fun _ => a, fun _ => b, fun _ => hab⟩ : Box (Fin 1))
      IntegrationParams.Riemann (fun x => f (x 0)) BoxAdditiveMap.volume = g b - g a := by
  let I : Box (Fin 1) := ⟨fun _ => a, fun _ => b, fun _ => hab⟩
  let F : (Fin 1 → ℝ) → ℝ := fun x => g (x 0)
  let A : (Fin 1 → ℝ) → (Fin 1 → ℝ) →L[ℝ] ℝ :=
    fun x => f (x 0) • ContinuousLinearMap.proj 0
  let S : Set (Fin 1 → ℝ) := {fun _ => a, fun _ => b}
  have hin (x : Fin 1 → ℝ) (hx : x ∈ Box.Icc I) : x 0 ∈ Icc a b :=
    ⟨hx.1 0, hx.2 0⟩
  have hc : ContinuousOn F (Box.Icc I) :=
    hg.comp (continuous_apply 0).continuousOn hin
  have hS : S.Countable := (Set.finite_singleton _).insert _ |>.countable
  have hSA (x : Fin 1 → ℝ) (hx : x 0 = a) : x ∈ S := by
    have h : x = fun _ => a := funext fun i => by
      rw [show i = 0 from Subsingleton.elim _ _, hx]
    simp [S, h]
  have hSB (x : Fin 1 → ℝ) (hx : x 0 = b) : x ∈ S := by
    have h : x = fun _ => b := funext fun i => by
      rw [show i = 0 from Subsingleton.elim _ _, hx]
    simp [S, h]
  have hA (x : Fin 1 → ℝ) (hx : x ∈ Box.Icc I \ S) :
      HasFDerivWithinAt F (A x) (Box.Icc I) x := by
    have hxc := hin x hx.1
    have hxa : a < x 0 := lt_of_le_of_ne hxc.1 fun h => hx.2 (hSA x h.symm)
    have hxb : x 0 < b := lt_of_le_of_ne hxc.2 fun h => hx.2 (hSB x h)
    have hg' := (hd (x 0) ⟨hxa,hxb⟩).hasFDerivAt
    have hp : HasFDerivAt (fun y : Fin 1 → ℝ => y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) x :=
      by exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
    have h := (hg'.comp x hp).hasFDerivWithinAt (s := Box.Icc I)
    convert h using 1
    ext y
    simp [A, smul_eq_mul, mul_comm]
  have hGP := BoxIntegral.hasIntegral_GP_pderiv I F A S hS (fun x hx => hc x (by
    rcases hx with h|h
    · subst x
      exact ⟨fun _ => le_rfl, fun _ => hab.le⟩
    · have hb' : x = fun _ => b := Set.mem_singleton_iff.mp h
      subst x
      exact ⟨fun _ => hab.le, fun _ => le_rfl⟩)) hA (0 : Fin 1)
  have hexpr : (fun x => A x (Pi.single 0 1)) = fun x => f (x 0) := by
    funext x
    simp [A]
  rw [hexpr] at hGP
  have hu : (fun x => F ((0 : Fin 1).insertNth (I.upper 0) x)) = fun _ => g b := by
    funext x
    simp [F, I]
  have hl : (fun x => F ((0 : Fin 1).insertNth (I.lower 0) x)) = fun _ => g a := by
    funext x
    simp [F, I]
  rw [hu, hl] at hGP
  simp only [BoxIntegral.integral_const, BoxAdditiveMap.volume_apply, Fin.prod_univ_zero, one_smul] at hGP
  exact (hf.hasIntegral.mono (IntegrationParams.gp_le :
    IntegrationParams.GP ≤ IntegrationParams.Riemann)).unique hGP

end Spivak.Calculus.Chapter14

namespace Spivak.Calculus.Chapter14

open Set Filter Topology BoxIntegral Spivak.Calculus.Chapter13

private theorem tagged_subinterval {f : ℝ → ℝ} {a b x y : ℝ} {hab : a < b}
    (hf : RiemannIntegrableOn f a b hab) (hax : a ≤ x) (hyb : y ≤ b) (hxy : x < y) :
    RiemannIntegrableOn f x y hxy :=
  riemann_integrable_subinterval hf (Box.le_iff_bounds.mpr ⟨fun _ => hax, fun _ => hyb⟩)

private theorem tagged_primitive_diff {f : ℝ → ℝ} {a b x y : ℝ} {hab : a < b}
    (hf : RiemannIntegrableOn f a b hab) (hax : a ≤ x) (hyb : y ≤ b) (hxy : x < y) :
    riemannPrimitive f a y - riemannPrimitive f a x = riemannIntegral f x y hxy := by
  have hay := hax.trans_lt hxy
  rcases hax.eq_or_lt with rfl | hax
  · simp [riemannPrimitive, hay]
  · simp only [riemannPrimitive, dif_pos hax, dif_pos hay]
    rw [riemann_integral_adjacent hax hxy (tagged_subinterval hf le_rfl hyb hay)]
    ring

private theorem tagged_primitive_slope_bound {f : ℝ → ℝ} {a b x y m M : ℝ} {hab : a < b}
    (hf : RiemannIntegrableOn f a b hab) (hax : a ≤ x) (hyb : y ≤ b) (hxy : x < y)
    (hl : ∀ t ∈ Icc x y, m ≤ f t) (hu : ∀ t ∈ Icc x y, f t ≤ M) :
    m ≤ slope (riemannPrimitive f a) x y ∧ slope (riemannPrimitive f a) x y ≤ M := by
  have hb := riemann_integral_bounds (tagged_subinterval hf hax hyb hxy)
    (fun z hz => hl (z 0) ⟨hz.1 0, hz.2 0⟩) (fun z hz => hu (z 0) ⟨hz.1 0, hz.2 0⟩)
  rw [slope_def_field, tagged_primitive_diff hf hax hyb hxy]
  exact ⟨(le_div_iff₀ (sub_pos.mpr hxy)).2 hb.1, (div_le_iff₀ (sub_pos.mpr hxy)).2 (by
    simpa [mul_comm] using hb.2)⟩

/-- The first fundamental theorem for the tagged Riemann integral,
including relative derivatives at both endpoints. -/
theorem tagged_riemann_ftc₁ {f : ℝ → ℝ} {a b c : ℝ} {hab : a < b}
    (hf : RiemannIntegrableOn f a b hab) (hcc : c ∈ Icc a b)
    (hc : ContinuousWithinAt f (Icc a b) c) :
    HasDerivWithinAt (riemannPrimitive f a) (f c) (Icc a b) c := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hfδ⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro y hy hyd
  have hy' : y ∈ Icc a b := hy.1
  have hne : y ≠ c := by simpa using hy.2
  have hd' : |y-c| < δ := by simpa [Real.dist_eq] using hyd
  have hbnd (z : ℝ) (hz : z ∈ Icc a b)
      (hzc : min c y ≤ z ∧ z ≤ max c y) :
      f c - ε/2 ≤ f z ∧ f z ≤ f c + ε/2 := by
    have hdz : dist z c < δ := by
      rw [Real.dist_eq]
      apply lt_of_le_of_lt _ hd'
      rcases le_total c y with h|h
      · have h₁ : c ≤ z := by simpa [min_eq_left h] using hzc.1
        have h₂ : z ≤ y := by simpa [max_eq_right h] using hzc.2
        rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith
      · have h₁ : y ≤ z := by simpa [min_eq_right h] using hzc.1
        have h₂ : z ≤ c := by simpa [max_eq_left h] using hzc.2
        rw [abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonpos (sub_nonpos.mpr h)]
        linarith
    have h := hfδ hz hdz
    rw [Real.dist_eq, abs_lt] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hs : f c - ε/2 ≤ slope (riemannPrimitive f a) c y ∧
      slope (riemannPrimitive f a) c y ≤ f c + ε/2 := by
    rcases hne.lt_or_gt with h|h
    · rw [slope_comm]
      apply tagged_primitive_slope_bound hf hy'.1 hcc.2 h
      all_goals
        intro z hz
        have hz' : z ∈ Icc a b := ⟨hy'.1.trans hz.1,hz.2.trans hcc.2⟩
        have hz'' : min c y ≤ z ∧ z ≤ max c y := by
          simpa [min_eq_right h.le,max_eq_left h.le] using hz
        first | exact (hbnd z hz' hz'').1 | exact (hbnd z hz' hz'').2
    · apply tagged_primitive_slope_bound hf hcc.1 hy'.2 h
      all_goals
        intro z hz
        have hz' : z ∈ Icc a b := ⟨hcc.1.trans hz.1,hz.2.trans hy'.2⟩
        have hz'' : min c y ≤ z ∧ z ≤ max c y := by
          simpa [min_eq_left h.le,max_eq_right h.le] using hz
        first | exact (hbnd z hz' hz'').1 | exact (hbnd z hz' hz'').2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

end Spivak.Calculus.Chapter14

open Set Filter MeasureTheory
open scoped Topology Interval

namespace Spivak.Calculus.Chapter14.Exercises

private theorem integral_derivative_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (a x : ℝ) : HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Exercise 1(i): an integral with a cubic upper limit. -/
theorem exercise1_i (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y^3, (Real.sin t)^3)
      ((Real.sin (x^3))^3 * (3*x^2)) x := by
  have hd : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by
    convert ((hasDerivAt_id x).pow 3) using 1; norm_num
  exact (integral_derivative_of_continuous (Real.continuous_sin.pow 3) a (x^3)).comp x hd

/-- Exercise 1(ii): the inner integral supplies the upper limit of a second one. -/
theorem exercise1_ii (x : ℝ) :
    HasDerivAt
      (fun y => ∫ t in 3..(∫ u in 1..y, (Real.sin u)^3),
        1/(1+(Real.sin t)^6+t^2))
      ((Real.sin x)^3 / (1+(Real.sin (∫ u in 1..x, (Real.sin u)^3))^6+
        (∫ u in 1..x, (Real.sin u)^3)^2)) x := by
  have hc : Continuous (fun t : ℝ => 1/(1+(Real.sin t)^6+t^2)) :=
    continuous_const.div ((continuous_const.add (Real.continuous_sin.pow 6)).add
      (continuous_id.pow 2)) (fun t => by positivity)
  have hd := (integral_derivative_of_continuous hc 3
    (∫ u in 1..x, (Real.sin u)^3)).comp x
      (integral_derivative_of_continuous (Real.continuous_sin.pow 3) 1 x)
  simpa [one_div, div_eq_mul_inv, mul_comm] using hd

private theorem continuous_exercise1_kernel :
    Continuous (fun t : ℝ => 1/(1+t^2+(Real.sin t)^2)) :=
  continuous_const.div ((continuous_const.add (continuous_id.pow 2)).add
    (Real.continuous_sin.pow 2)) (fun t => by positivity)

/-- Exercise 1(iii): the derivative of the iterated integral. -/
theorem exercise1_iii (x : ℝ) :
    HasDerivAt (fun y => ∫ u in 15..y, ∫ t in 8..u, 1/(1+t^2+(Real.sin t)^2))
      (∫ t in 8..x, 1/(1+t^2+(Real.sin t)^2)) x := by
  apply integral_derivative_of_continuous
  exact continuous_iff_continuousAt.mpr fun z =>
    (integral_derivative_of_continuous continuous_exercise1_kernel 8 z).continuousAt

/-- Exercise 1(iv): differentiating the lower limit introduces a minus sign. -/
theorem exercise1_iv (b x : ℝ) :
    HasDerivAt (fun y => ∫ t in y..b, 1/(1+t^2+(Real.sin t)^2))
      (-(1/(1+x^2+(Real.sin x)^2))) x := by
  have hd := (integral_derivative_of_continuous continuous_exercise1_kernel b x).neg
  simpa only [intervalIntegral.integral_symm b] using hd

/-- Exercise 1(v): a parameter constant in the integration variable. -/
theorem exercise1_v (a b x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..b, y/(1+t^2+(Real.sin t)^2))
      (∫ t in a..b, 1/(1+t^2+(Real.sin t)^2)) x := by
  convert (hasDerivAt_id x).mul_const (∫ t in a..b, 1/(1+t^2+(Real.sin t)^2)) using 1
  · funext y
    simp only [id_eq, ← intervalIntegral.integral_const_mul, mul_one_div]
  · simp

/-- Exercise 1(vi): two integrations and the chain rule. -/
theorem exercise1_vi (x : ℝ) :
    HasDerivAt
      (fun y => Real.sin (∫ u in 0..y, Real.sin (∫ t in 0..u, Real.sin (3*t))))
      (Real.cos (∫ u in 0..x, Real.sin (∫ t in 0..u, Real.sin (3*t))) *
        Real.sin (∫ t in 0..x, Real.sin (3*t))) x := by
  have hc : Continuous (fun t : ℝ => Real.sin (3*t)) := by fun_prop
  have hF : Continuous (fun u => ∫ t in 0..u, Real.sin (3*t)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (integral_derivative_of_continuous hc 0 u).continuousAt
  exact (integral_derivative_of_continuous (Real.continuous_sin.comp hF) 0 x).sin

/-- Exercise 3(a): differentiability of the integrand at the point suffices,
with the local measurability assumption of Mathlib's interval integral. -/
theorem exercise3_a {f : ℝ → ℝ} {a c d : ℝ} (hi : IntervalIntegrable f volume a c)
    (hm : StronglyMeasurableAtFilter f (𝓝 c)) (hd : HasDerivAt f d c) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f c) c :=
  intervalIntegral.integral_hasDerivAt_right hi hm hd.continuousAt

/-- Exercise 6(i): the value assigned to the integrand at a single point
does not affect the integral. -/
theorem exercise6_i (x : ℝ) :
    (∫ t in 0..x, t * (t⁻¹ + 2)) = x + x^2 := by
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have h : (fun t : ℝ => t * (t⁻¹+2)) =ᵐ[volume] fun t => 1+2*t :=
    hae.mono fun t ht => by
      dsimp
      rw [mul_add, mul_inv_cancel₀ ht, mul_comm t]
  rw [intervalIntegral.integral_congr_ae (h.mono fun _ ht _ => ht)]
  have hd (t : ℝ) : HasDerivAt (fun y : ℝ => y+y^2) (1+2*t) t := by
    convert ((hasDerivAt_id t).add ((hasDerivAt_id t).pow 2)) using 1; norm_num
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t : ℝ => 1+2*t) by fun_prop).intervalIntegrable 0 x)

/-- Exercise 6(ii): the identity with upper limit x² cannot hold on
all of ℝ. Any solution of the intended identity must restrict the x-domain. -/
theorem exercise6_ii_not_global :
    ¬ ∃ g : ℝ → ℝ, ∀ x : ℝ, (∫ t in 0..x^2, t*g t) = x+x^2 := by
  rintro ⟨g,h⟩
  have hp := h 1
  have hm := h (-1)
  norm_num at hp hm
  linarith

/-- Exercise 11: derivative when the parameter is both inside the integrand
and the upper limit. -/
theorem exercise11 {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in 0..y, y*f t)
      (x*f x + ∫ t in 0..x, f t) x := by
  convert (hasDerivAt_id x).mul (integral_derivative_of_continuous hf 0 x) using 1
  · funext y
    simp [intervalIntegral.integral_const_mul, Pi.mul_apply]
  · simp [add_comm]

/-- Exercise 12: the double primitive is a single integral with linear kernel. -/
theorem exercise12 {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    (∫ u in 0..x, f u*(x-u)) = ∫ u in 0..x, ∫ t in 0..u, f t := by
  let F := fun u => ∫ t in 0..u, f t
  let G := fun u => ∫ t in 0..u, t*f t
  have hF (t : ℝ) : HasDerivAt F (f t) t := integral_derivative_of_continuous hf 0 t
  have hG (t : ℝ) : HasDerivAt G (t*f t) t :=
    integral_derivative_of_continuous (continuous_id.mul hf) 0 t
  have hd (t : ℝ) : HasDerivAt (fun y => y*F y-G y) (F t) t := by
    simpa [mul_comm, add_comm, add_left_comm] using
      (((hasDerivAt_id t).mul (hF t)).sub (hG t))
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable 0 x)
  have hzero : G 0 = 0 := by simp [G]
  rw [hi, hzero, zero_mul, sub_self, sub_zero]
  have he : (fun t => f t * (x-t)) = fun t => x*f t - t*f t := by
    funext t
    ring
  rw [he, intervalIntegral.integral_sub ((show Continuous (fun t : ℝ => x*f t) from continuous_const.mul hf).intervalIntegrable 0 x)
    ((show Continuous (fun t : ℝ => t*f t) from continuous_id.mul hf).intervalIntegrable 0 x), intervalIntegral.integral_const_mul]


/-- Exercise 1(vii): the derivative of the inverse of the logarithmic
primitive is its own value, on the positive domain of the primitive. -/
theorem exercise1_vii {g : ℝ → ℝ} {x : ℝ} (hp : 0 < g x)
    (hc : ContinuousAt g x) (hi : ∀ᶠ y in 𝓝 x, (∫ t in 1..g y, 1/t) = y) :
    HasDerivAt g (g x) x := by
  have he : (fun y : ℝ => ∫ t in 1..y, 1/t) =ᶠ[𝓝 (g x)] Real.log :=
    (eventually_gt_nhds hp).mono fun y hy => by
      simp [integral_inv_of_pos (by norm_num : (0:ℝ)<1) hy]
  have hd := (Real.hasDerivAt_log hp.ne').congr_of_eventuallyEq he
  have h := hd.of_local_left_inverse hc (inv_ne_zero hp.ne') hi
  simpa using h

/-- Exercise 2(iii): a single spike has zero primitive everywhere. -/
theorem exercise2_iii (x : ℝ) :
    HasDerivAt (fun y => ∫ t in 0..y, if t = (1:ℝ) then (1:ℝ) else 0) 0 x ∧
      (deriv (fun y => ∫ t in 0..y, if t = (1:ℝ) then (1:ℝ) else 0) x =
        (if x = 1 then 1 else 0) ↔ x ≠ 1) := by
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  have hz (y : ℝ) : (∫ t in 0..y, if t = (1:ℝ) then (1:ℝ) else 0) = 0 :=
    intervalIntegral.integral_zero_ae (hae.mono fun t ht _ => if_neg ht)
  have hd := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall hz)
  exact ⟨hd, by rw [hd.deriv]; by_cases h : x = 1 <;> simp [h]⟩

/-- Exercise 4(i): the constant is π/2 on the positive component. -/
theorem exercise4_i_positive {x : ℝ} (hx : 0 < x) :
    (∫ t in 0..x, 1/(1+t^2)) + (∫ t in 0..(1/x), 1/(1+t^2)) =
      Real.pi/2 := by
  simp [one_div, Real.arctan_inv_of_pos hx]

/-- On the negative component the exercise's expression equals −π/2. -/
theorem exercise4_i_negative {x : ℝ} (hx : x < 0) :
    (∫ t in 0..x, 1/(1+t^2)) + (∫ t in 0..(1/x), 1/(1+t^2)) =
      -(Real.pi/2) := by
  simp [one_div, Real.arctan_inv_of_neg hx]

/-- Exercise 5(i): evaluate the derivative of the inverse at zero
without evaluating the defining integral. -/
theorem exercise5_i {g : ℝ → ℝ} (hg : g 0 = 0) (hc : ContinuousAt g 0)
    (hi : ∀ᶠ y in 𝓝 0, (∫ t in 0..g y, 1+Real.sin (Real.sin t)) = y) :
    HasDerivAt g 1 0 := by
  have hf : Continuous (fun t : ℝ => 1+Real.sin (Real.sin t)) := by fun_prop
  have hd : HasDerivAt (fun x => ∫ t in 0..x, 1+Real.sin (Real.sin t)) 1 (g 0) := by
    simpa [hg] using integral_derivative_of_continuous hf 0 (g 0)
  simpa using hd.of_local_left_inverse hc one_ne_zero hi

/-- Exercise 5(ii): the inverse takes value 1 at zero, corresponding to the
base point of the integral, and has derivative 1/cos(cos 1) there. -/
theorem exercise5_ii {g : ℝ → ℝ} (hg : g 0 = 1) (hc : ContinuousAt g 0)
    (hi : ∀ᶠ y in 𝓝 0, (∫ t in 1..g y, Real.cos (Real.cos t)) = y) :
    HasDerivAt g (1/Real.cos (Real.cos 1)) 0 := by
  have hf : Continuous (fun t : ℝ => Real.cos (Real.cos t)) := by fun_prop
  have hd : HasDerivAt (fun x => ∫ t in 1..x, Real.cos (Real.cos t))
      (Real.cos (Real.cos 1)) (g 0) := by
    simpa [hg] using integral_derivative_of_continuous hf 1 (g 0)
  have hp : 0 < Real.cos (Real.cos 1) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_gt_three, Real.neg_one_le_cos 1, Real.cos_le_one 1]
  simpa [one_div] using hd.of_local_left_inverse hc hp.ne' hi

end Spivak.Calculus.Chapter14.Exercises

open Set Filter Topology

namespace Spivak.Calculus.Chapter14

/-- Exercise 23(a,b). On an open interval, a separated differential
equation holds precisely when the two primitives differ by a constant. -/
theorem exercise23_separation {F G f g y : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hG : ∀ x, HasDerivAt G (g x) x)
    (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x) :
    (∀ x ∈ Ioo a b, g (y x) * deriv y x = f x) ↔
      ∃ c : ℝ, ∀ x ∈ Ioo a b, G (y x) = F x + c := by
  have hcomp (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => G (y t)) (g (y x) * deriv y x) x :=
    (hG (y x)).comp x (hy x hx).hasDerivAt
  constructor
  · intro h
    exact isOpen_Ioo.exists_eq_add_of_deriv_eq (convex_Ioo a b).isPreconnected
      (fun x hx => (hcomp x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hF x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hcomp x hx).deriv, (hF x hx).deriv, h x hx])
  · rintro ⟨c,hc⟩ x hx
    have hd := (hF x hx).add_const c
    have he : (fun t => G (y t)) =ᶠ[𝓝 x] (fun t => F t + c) :=
      (show ∀ᶠ t in 𝓝 x, t ∈ Ioo a b from Ioo_mem_nhds hx.1 hx.2).mono fun t ht => hc t ht
    exact (hcomp x hx).unique (hd.congr_of_eventuallyEq he)

/-- Exercise 23(e). Solutions satisfy the circle equation with a constant
squared radius. -/
theorem exercise23_circle {y : ℝ → ℝ} {a b : ℝ}
    (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x)
    (he : ∀ x ∈ Ioo a b, y x * deriv y x = -x) :
    ∃ c : ℝ, ∀ x ∈ Ioo a b, y x ^ 2 + x ^ 2 = c := by
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => y t ^ 2 + t ^ 2) 0 x := by
    convert ((hy x hx).hasDerivAt.pow 2).add ((hasDerivAt_id x).pow 2) using 1
    norm_num
    linarith [he x hx]
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv)

end Spivak.Calculus.Chapter14

open Set Filter Function MeasureTheory intervalIntegral
open scoped Topology Interval

namespace Spivak.Calculus.Chapter14.Exercises

private theorem late_primitive_hasDeriv (f : ℝ → ℝ) (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x :=
  integral_hasDerivAt_right (hf.intervalIntegrable a x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Exercise 14: take three successive primitives of the continuous integrand. -/
theorem exercise14_third_derivative :
    ∃ F : ℝ → ℝ, ∀ x, HasDerivAt (deriv (deriv F))
      (1 / (1 + Real.sin x ^ 2) ^ (1 / (4 : ℝ))) x := by
  let f : ℝ → ℝ := fun x => 1 / (1 + Real.sin x ^ 2) ^ (1 / (4 : ℝ))
  have hf : Continuous f := by
    apply continuous_const.div
    · exact (Real.continuous_rpow_const (by norm_num : 0 ≤ 1 / (4 : ℝ))).comp
        (by fun_prop : Continuous (fun x => 1 + Real.sin x ^ 2))
    · intro x
      exact (Real.rpow_pos_of_pos (by positivity : 0 < 1 + Real.sin x ^ 2) _).ne' 
  let F₁ : ℝ → ℝ := fun x => ∫ t in 0..x, f t
  have h₁ (x : ℝ) : HasDerivAt F₁ (f x) x := late_primitive_hasDeriv f hf 0 x
  have hc₁ : Continuous F₁ := continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt
  let F₂ : ℝ → ℝ := fun x => ∫ t in 0..x, F₁ t
  have h₂ (x : ℝ) : HasDerivAt F₂ (F₁ x) x := late_primitive_hasDeriv F₁ hc₁ 0 x
  have hc₂ : Continuous F₂ := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  let F₃ : ℝ → ℝ := fun x => ∫ t in 0..x, F₂ t
  have h₃ (x : ℝ) : HasDerivAt F₃ (F₂ x) x := late_primitive_hasDeriv F₂ hc₂ 0 x
  refine ⟨F₃, fun x => ?_⟩
  rw [funext fun y => (h₃ y).deriv, funext fun y => (h₂ y).deriv]
  exact h₁ x

/-- Exercise 15(a): the integral over a full period is independent of its starting point. -/
theorem exercise15a_period_integral {f : ℝ → ℝ} {a : ℝ} (hf : Periodic f a) (b : ℝ) :
    (∫ x in 0..a, f x) = ∫ x in b..b+a, f x := by
  simpa using hf.intervalIntegral_add_eq 0 b

/-- Exercise 15(b): a periodic derivative does not force a nonzero period for the function. -/
theorem exercise15b_identity :
    Periodic (deriv (fun x : ℝ => x)) 1 ∧
      ∀ a : ℝ, a ≠ 0 → ¬ Periodic (fun x : ℝ => x) a := by
  constructor
  · intro x
    simp
  · intro a ha hp
    exact ha (by simpa using hp 0)

/-- Exercise 15(c): the period increment of a function with periodic derivative is constant. -/
theorem exercise15c_period_increment {f : ℝ → ℝ} {a : ℝ}
    (hd : Differentiable ℝ f) (hp : Periodic (deriv f) a) :
    Periodic f a ↔ f a = f 0 := by
  constructor
  · intro h
    simpa using h 0
  · intro h
    let g : ℝ → ℝ := fun x => f (x+a) - f x
    have hg (x : ℝ) : HasDerivAt g 0 x := by
      have hinner : HasDerivAt (fun y : ℝ => y+a) 1 x := (hasDerivAt_id x).add_const a
      have hh := ((hd (x+a)).hasDerivAt.comp x hinner).sub (hd x).hasDerivAt
      simpa [g, Function.comp_def, hp x] using hh
    have hc (x : ℝ) : g x = g 0 :=
      is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) x 0
    intro x
    have hx := hc x
    simp [g, h] at hx
    exact sub_eq_zero.mp hx

/-- Exercise 16: the integral of the real power representing the positive nth-root. -/
theorem exercise16_root_integral (n : ℕ) (hn : 0 < n) (b : ℝ) :
    (∫ x in 0..b, x ^ (1 / (n : ℝ))) =
      b ^ (1 / (n : ℝ) + 1) / (1 / (n : ℝ) + 1) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < 1 / (n : ℝ) + 1 := by positivity
  rw [integral_rpow (Or.inl (show -1 < 1 / (n : ℝ) by linarith [one_div_pos.mpr hn'])),
    Real.zero_rpow hp.ne', sub_zero]

/-- Exercise 19(a): the reciprocal integral has derivative 1/x at positive x. -/
theorem exercise19a_reciprocal {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => ∫ t in 1..y, 1 / t) (1 / x) x := by
  rw [one_div]
  apply (Real.hasDerivAt_log hx.ne').congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  simpa [one_div] using (integral_inv_of_pos (a := 1) (b := y) zero_lt_one hy)

/-- The derivative of the scaled reciprocal integral is again 1/x. -/
theorem exercise19a_scaled_reciprocal {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (fun y => ∫ t in b..b*y, 1 / t) (1 / x) x := by
  rw [one_div]
  apply (Real.hasDerivAt_log hx.ne').congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  simpa [one_div, mul_comm b y, hb.ne'] using
    (integral_inv_of_pos (a := b) (b := b*y) hb (mul_pos hb hy))

/-- Exercise 19(b): scaling both positive endpoints preserves the reciprocal integral. -/
theorem exercise19b_scaling {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∫ t in c*a..c*b, 1/t) = ∫ t in a..b, 1/t := by
  simp only [one_div, integral_inv_of_pos (mul_pos hc ha) (mul_pos hc hb),
    integral_inv_of_pos ha hb, mul_div_mul_left _ _ hc.ne']

/-- Exercise 20: Darboux applied to a primitive gives the intermediate value property. -/
theorem exercise20_intermediate_values {f : ℝ → ℝ} (hf : Continuous f)
    {a b y : ℝ} (hab : a ≤ b) (hy : y ∈ uIcc (f a) (f b)) :
    ∃ x ∈ Icc a b, f x = y := by
  let F : ℝ → ℝ := fun x => ∫ t in a..x, f t
  have hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x :=
    fun x _ => (late_primitive_hasDeriv f hf a x).hasDerivWithinAt
  have hh := ordConnected_Icc.image_hasDerivWithinAt hF
  rcases le_total (f a) (f b) with h | h
  · exact hh.out (mem_image_of_mem f (left_mem_Icc.mpr hab))
      (mem_image_of_mem f (right_mem_Icc.mpr hab)) (by simpa only [uIcc_of_le h] using hy)
  · exact hh.out (mem_image_of_mem f (right_mem_Icc.mpr hab))
      (mem_image_of_mem f (left_mem_Icc.mpr hab)) (by simpa only [uIcc_of_ge h] using hy)

/-- Exercise 21: differentiation with both endpoints moving. -/
theorem exercise21_moving_endpoints {h f g : ℝ → ℝ} {x df dg : ℝ}
    (hh : Continuous h) (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun y => ∫ t in f y..g y, h t)
      (h (g x) * dg - h (f x) * df) x := by
  have h₁ := (late_primitive_hasDeriv h hh 0 (g x)).comp x hg
  have h₂ := (late_primitive_hasDeriv h hh 0 (f x)).comp x hf
  apply (h₁.sub h₂).congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  change (∫ t in f y..g y, h t) = (∫ t in 0..g y, h t) - ∫ t in 0..f y, h t
  rw [← integral_add_adjacent_intervals (hh.intervalIntegrable 0 (f y)) (hh.intervalIntegrable (f y) (g y))]
  ring

/-- Exercise 25(a): evaluate the improper integral of a power with exponent below −1. -/
theorem exercise25a_power_limit {r : ℝ} (hr : r < -1) :
    Tendsto (fun b : ℝ => ∫ x in 1..b, x ^ r) atTop (𝓝 (-1 / (r+1))) := by
  have hpow : Tendsto (fun x : ℝ => x ^ (r+1)) atTop (𝓝 0) := by
    simpa only [neg_neg] using
      tendsto_rpow_neg_atTop (show 0 < -(r+1) by linarith)
  have hlim : Tendsto (fun b : ℝ => (b ^ (r+1) - 1) / (r+1)) atTop (𝓝 (-1 / (r+1))) := by
    simpa only [zero_sub] using (hpow.sub tendsto_const_nhds).div_const (r+1)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  rw [integral_rpow (Or.inr ⟨hr.ne, ?_⟩), Real.one_rpow]
  rw [uIcc_of_le hb]
  norm_num

/-- Exercise 25(b): the improper integral of 1/x diverges to positive infinity. -/
theorem exercise25b_reciprocal_diverges :
    Tendsto (fun b : ℝ => ∫ x in 1..b, 1 / x) atTop atTop := by
  apply Real.tendsto_log_atTop.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  simpa [one_div] using (integral_inv_of_pos (a := 1) (b := b) zero_lt_one (zero_lt_one.trans_le hb)).symm

/-- Exercise 25(d): the improper integral of 1/(1+x²) on the positive ray. -/
theorem exercise25d_arctan_limit :
    Tendsto (fun b : ℝ => ∫ x in 0..b, 1 / (1 + x^2)) atTop (𝓝 (Real.pi / 2)) := by
  simp only [integral_one_div_one_add_sq, Real.arctan_zero, sub_zero]
  exact Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds

/-- Exercise 28(b): the integrable singular power has a finite one-sided improper integral. -/
theorem exercise28b_singular_power {a r : ℝ} (hr : -1 < r) :
    Tendsto (fun e : ℝ => ∫ x in e..a, x ^ r) (𝓝[>] (0 : ℝ))
      (𝓝 (a ^ (r+1) / (r+1))) := by
  simp only [integral_rpow (Or.inl hr)]
  have hp : 0 < r+1 := by linarith
  have ht : Tendsto (fun x : ℝ => x ^ (r+1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ (r+1)) 0 :=
      Real.continuousAt_rpow_const 0 (r+1) (Or.inr hp.le)
    simpa only [Real.zero_rpow hp.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [sub_zero] using (tendsto_const_nhds.sub ht).div_const (r+1)

/-- Exercise 28(a): evaluate the improper integral of 1/√x. -/
theorem exercise28a_sqrt_reciprocal {a : ℝ} (ha : 0 < a) :
    Tendsto (fun e : ℝ => ∫ x in e..a, 1 / Real.sqrt x)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.sqrt a)) := by
  have h := exercise28b_singular_power (a := a) (r := -(1/2 : ℝ)) (by norm_num)
  have he : -(1/2 : ℝ) + 1 = 1/2 := by ring
  rw [he, ← Real.sqrt_eq_rpow] at h
  have hlimit : Real.sqrt a / (1/2) = 2 * Real.sqrt a := by ring
  rw [hlimit] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  apply integral_congr
  intro x hx
  have hmin : 0 < min e a := lt_min (show 0 < e from he) ha
  have hx' : 0 < x := lt_of_lt_of_le hmin hx.1
  change x ^ (-(1/2 : ℝ)) = 1 / Real.sqrt x
  rw [Real.rpow_neg hx'.le, ← Real.sqrt_eq_rpow, one_div]

end Spivak.Calculus.Chapter14.Exercises

open MeasureTheory Set Filter intervalIntegral
open scoped Interval Topology

namespace Spivak.Calculus.Chapter14.Exercises

private theorem moments_primitive (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in 0..y, f t) (f x) x :=
  integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Exercise 13: a quadratic-kernel integral equals twice the third primitive.
The linear-kernel identity is the result of Exercise 12. -/
theorem exercise13_quadratic_kernel (f : ℝ → ℝ) (hf : Continuous f)
    (x : ℝ) :
    (∫ u in 0..x, f u * (x-u)^2) =
      2 * ∫ u₂ in 0..x, (∫ u₁ in 0..u₂, (∫ t in 0..u₁, f t)) := by
  have hlinear := exercise12 hf
  let A : ℝ → ℝ := fun x => ∫ t in 0..x, f t
  let B : ℝ → ℝ := fun x => ∫ t in 0..x, t*f t
  let C : ℝ → ℝ := fun x => ∫ t in 0..x, t^2 * f t
  let D : ℝ → ℝ := fun x => ∫ u in 0..x, A u
  let H : ℝ → ℝ := fun x => x^2*A x-2*x*B x+C x
  have htf : Continuous fun t => t*f t := continuous_id.mul hf
  have htsf : Continuous fun t => t^2*f t := (continuous_id.pow 2).mul hf
  have HA z : HasDerivAt A (f z) z := moments_primitive f hf z
  have HB z : HasDerivAt B (z*f z) z := moments_primitive _ htf z
  have HC z : HasDerivAt C (z^2*f z) z := moments_primitive _ htsf z
  have hA : Continuous A := continuous_iff_continuousAt.2 fun z => (HA z).continuousAt
  have hD : Continuous D :=
    continuous_iff_continuousAt.2 fun z => (moments_primitive A hA z).continuousAt
  have hlinear' z : D z = z*A z - B z := by
    rw [show D z = ∫ u in 0..z, (∫ t in 0..u, f t) from rfl, ← hlinear]
    have he : (fun t => f t*(z-t)) = fun t => z*f t - t*f t := by
      funext t
      ring
    rw [he, integral_sub ((hf.intervalIntegrable 0 z).const_mul z) (htf.intervalIntegrable 0 z),
      intervalIntegral.integral_const_mul]
  have hH z : HasDerivAt H (2*D z) z := by
    have h₁ := ((hasDerivAt_id z).pow 2).mul (HA z)
    have h₂ := ((hasDerivAt_id z).const_mul 2).mul (HB z)
    have h := (h₁.sub h₂).add (HC z)
    convert h using 1
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, hlinear']
    ring
  have hexpand : (fun u => f u*(x-u)^2) =
      fun u => x^2*f u - (2*x)*(u*f u) + u^2*f u := by
    funext u
    ring
  rw [hexpand, integral_add (((hf.intervalIntegrable 0 x).const_mul (x^2)).sub
    ((htf.intervalIntegrable 0 x).const_mul (2*x))) (htsf.intervalIntegrable 0 x),
    integral_sub ((hf.intervalIntegrable 0 x).const_mul (x^2))
      ((htf.intervalIntegrable 0 x).const_mul (2*x)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change H x = 2 * ∫ u in 0..x, D u
  rw [← intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt (fun z _ => hH z)
    ((continuous_const.mul hD).intervalIntegrable 0 x)]
  simp [H, A, B, C]

/-- Exercise 27(a): the two one-sided improper integrals sum to π. -/
theorem exercise27a_arctan_whole_line :
    Tendsto (fun b : ℝ => ∫ x in 0..b, 1 / (1 + x^2)) atTop (𝓝 (Real.pi / 2)) ∧
      Tendsto (fun a : ℝ => ∫ x in a..0, 1 / (1 + x^2)) atBot (𝓝 (Real.pi / 2)) := by
  constructor
  · simp only [integral_one_div_one_add_sq, Real.arctan_zero, sub_zero]
    exact Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  · simp only [integral_one_div_one_add_sq, Real.arctan_zero, zero_sub]
    simpa using (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).neg

/-- Exercise 27(b): x diverges on the positive ray, although symmetric cutoffs cancel. -/
theorem exercise27b_linear_symmetric :
    Tendsto (fun b : ℝ => ∫ x in 0..b, x) atTop atTop ∧
      ∀ b : ℝ, (∫ x in -b..b, x) = 0 := by
  constructor
  · have h := (tendsto_rpow_atTop (show 0 < (2 : ℝ) by norm_num)).atTop_div_const zero_lt_two
    apply h.congr'
    refine Eventually.of_forall fun x => ?_
    change x ^ (2 : ℝ) / 2 = (∫ t in 0..x, t)
    rw [Real.rpow_two, integral_id]
    norm_num
  · intro b
    rw [integral_id]
    ring

/-- Exercise 28(c): the reciprocal diverges at the lower integration endpoint. -/
theorem exercise28c_reciprocal_diverges :
    Tendsto (fun e : ℝ => ∫ x in e..1, 1 / x) (𝓝[>] (0 : ℝ)) atTop := by
  have h : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change -Real.log x = (∫ t in x..1, 1 / t)
  simp only [one_div, integral_inv_of_pos (show 0 < x from hx) zero_lt_one, Real.log_inv]

end Spivak.Calculus.Chapter14.Exercises
