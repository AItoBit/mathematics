import SS08RiemannMapping
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.Schwarz

/-!
# Stein and Shakarchi, Complex Analysis, Chapter 8
-/

open Complex Filter Function Metric Set
open scoped Topology Uniformity MatrixGroups

namespace SteinShakarchi.Chapter08

noncomputable def disc : Set ℂ := ball 0 1

def halfPlane : Set ℂ := {z | 0 < z.im}

/-- A conformal equivalence in the book is a bijective holomorphic map. -/
def Biholomorphism (f g : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  MapsTo f U V ∧ MapsTo g V U ∧ LeftInvOn g f U ∧ LeftInvOn f g V ∧
    DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g V

theorem holomorphic_conformal_at {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hd : deriv f z ≠ 0) : ConformalAt f z :=
  hf.conformalAt hd

noncomputable def cayley (z : ℂ) : ℂ := (I - z) / (I + z)
noncomputable def cayleyInv (w : ℂ) : ℂ := I * (1 - w) / (1 + w)

private theorem cayley_denom {z : ℂ} (hz : z ∈ halfPlane) : I + z ≠ 0 := by
  change 0 < z.im at hz
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  linarith

private theorem cayley_inv_denom {w : ℂ} (hw : w ∈ disc) : 1 + w ≠ 0 := by
  have hn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  intro h
  have hw' : w = -1 := by linear_combination h
  simp [hw'] at hn

theorem cayley_maps_to_disc : MapsTo cayley halfPlane disc := by
  intro z hz
  have hd : 0 < ‖I + z‖ := norm_pos_iff.mpr (cayley_denom hz)
  change 0 < z.im at hz
  apply mem_ball_zero_iff.mpr
  rw [cayley, norm_div, div_lt_one₀ hd]
  have hsq : ‖I - z‖ ^ 2 < ‖I + z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, I_re, sub_im, I_im, add_re,
      add_im, zero_sub, zero_add]
    nlinarith
  nlinarith [norm_nonneg (I - z)]

theorem cayley_inv_maps_to_half_plane : MapsTo cayleyInv disc halfPlane := by
  intro w hw
  have hn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hsq : normSq w < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hd : 0 < normSq (1 + w) := normSq_pos.mpr (cayley_inv_denom hw)
  change 0 < (cayleyInv w).im
  rw [cayleyInv, div_im, ← sub_div]
  apply div_pos _ hd
  simp only [mul_im, mul_re, sub_re, sub_im, one_re, one_im, I_re, I_im, add_re, add_im,
    zero_mul, one_mul, zero_add, zero_sub]
  rw [normSq_apply] at hsq
  nlinarith

theorem cayley_equivalence : Biholomorphism cayley cayleyInv halfPlane disc := by
  refine ⟨cayley_maps_to_disc, cayley_inv_maps_to_half_plane, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h₁ := cayley_denom hz
    have h₂ := cayley_inv_denom (cayley_maps_to_disc hz)
    have hI : I ≠ 0 := I_ne_zero
    change 1 + (I - z) / (I + z) ≠ 0 at h₂
    unfold cayleyInv cayley
    apply (div_eq_iff h₂).2
    field_simp
    ring
  · intro w hw
    have h₁ := cayley_inv_denom hw
    have h₂ := cayley_denom (cayley_inv_maps_to_half_plane hw)
    change I + I * (1 - w) / (1 + w) ≠ 0 at h₂
    unfold cayleyInv cayley
    apply (div_eq_iff h₂).2
    field_simp
    ring
  · intro z hz
    exact (show DifferentiableAt ℂ cayley z by
      unfold cayley
      fun_prop (disch := exact cayley_denom hz)).differentiableWithinAt
  · intro w hw
    exact (show DifferentiableAt ℂ cayleyInv w by
      unfold cayleyInv
      fun_prop (disch := exact cayley_inv_denom hw)).differentiableWithinAt

section Schwarz

variable {f : ℂ → ℂ}

theorem schwarz_norm (hf : DifferentiableOn ℂ f disc) (hm : MapsTo f disc disc)
    (h0 : f 0 = 0) {z : ℂ} (hz : z ∈ disc) : ‖f z‖ ≤ ‖z‖ :=
  norm_le_norm_of_mapsTo_ball hf (hm.mono_right ball_subset_closedBall) h0
    (mem_ball_zero_iff.mp hz)

theorem schwarz_derivative (hf : DifferentiableOn ℂ f disc) (hm : MapsTo f disc disc)
    (h0 : f 0 = 0) : ‖deriv f 0‖ ≤ 1 := by
  apply norm_deriv_le_one_of_mapsTo_ball hf _ zero_lt_one
  simpa [disc, h0] using hm.mono_right ball_subset_closedBall

private theorem schwarz_eq_of_dslope (hf : DifferentiableOn ℂ f disc)
    (hm : MapsTo f disc disc) (h0 : f 0 = 0) {z : ℂ} (hz : z ∈ disc)
    (he : ‖dslope f 0 z‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun w ↦ c * w) disc := by
  have hm' : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    simpa [disc, h0] using hm.mono_right ball_subset_closedBall
  have hh := affine_of_mapsTo_ball_of_norm_dslope_eq_div hf hm' hz (by simpa using he)
  refine ⟨dslope f 0 z, he, ?_⟩
  intro w hw
  simpa [h0, smul_eq_mul, mul_comm] using hh hw

theorem schwarz_eq_of_norm (hf : DifferentiableOn ℂ f disc) (hm : MapsTo f disc disc)
    (h0 : f 0 = 0) {z : ℂ} (hz : z ∈ disc) (hz0 : z ≠ 0)
    (he : ‖f z‖ = ‖z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun w ↦ c * w) disc := by
  apply schwarz_eq_of_dslope hf hm h0 hz
  simp [dslope_of_ne f hz0, slope, h0, smul_eq_mul, norm_inv, he, hz0]

theorem schwarz_eq_of_derivative (hf : DifferentiableOn ℂ f disc) (hm : MapsTo f disc disc)
    (h0 : f 0 = 0) (he : ‖deriv f 0‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun w ↦ c * w) disc := by
  exact schwarz_eq_of_dslope hf hm h0 (mem_ball_self zero_lt_one) (by simpa using he)

theorem disc_automorphism_fixing_zero {g : ℂ → ℂ} (h : Biholomorphism f g disc disc)
    (h0 : f 0 = 0) : ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun w ↦ c * w) disc := by
  obtain ⟨hmf, hmg, hgf, _, hdf, hdg⟩ := h
  have hzero : (0 : ℂ) ∈ disc := mem_ball_self zero_lt_one
  have hg0 : g 0 = 0 := by simpa [h0] using hgf hzero
  have hz : (1 / 2 : ℂ) ∈ disc := by
    apply mem_ball_zero_iff.mpr
    norm_num [norm_div]
  have hle := schwarz_norm hdg hmg hg0 (hmf hz)
  rw [hgf hz] at hle
  exact schwarz_eq_of_norm hdf hmf h0 hz (by norm_num)
    ((schwarz_norm hdf hmf h0 hz).antisymm hle)

end Schwarz

theorem biholomorphism_comp {f f' g g' : ℂ → ℂ} {U V W : Set ℂ}
    (hf : Biholomorphism f f' U V) (hg : Biholomorphism g g' V W) :
    Biholomorphism (g ∘ f) (f' ∘ g') U W := by
  obtain ⟨hmf, hmf', hlf, hrf, hdf, hdf'⟩ := hf
  obtain ⟨hmg, hmg', hlg, hrg, hdg, hdg'⟩ := hg
  refine ⟨hmg.comp hmf, hmf'.comp hmg', ?_, ?_, hdg.comp hdf hmf, hdf'.comp hdg' hmg'⟩
  · intro z hz
    change f' (g' (g (f z))) = z
    rw [hlg (hmf hz), hlf hz]
  · intro w hw
    change g (f (f' (g' w))) = w
    rw [hrf (hmg' hw), hrg hw]

noncomputable def discShift (a z : ℂ) : ℂ := (a - z) / (1 - star a * z)

private theorem discShift_denom {a z : ℂ} (ha : a ∈ disc) (hz : z ∈ disc) :
    1 - star a * z ≠ 0 := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hn : ‖star a * z‖ < 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz'.le).trans_lt ha'
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hn
  exact (lt_irrefl _ hn)

theorem discShift_maps_to_disc {a : ℂ} (ha : a ∈ disc) : MapsTo (discShift a) disc disc := by
  intro z hz
  have hd := norm_pos_iff.mpr (discShift_denom ha hz)
  have ha' : normSq a < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [mem_ball_zero_iff.mp ha, norm_nonneg a]
  have hz' : normSq z < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hdiff : normSq (1 - star a * z) - normSq (a - z) =
      (1 - normSq a) * (1 - normSq z) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im,
      star_def, conj_re, conj_im]
    ring
  have hh := mul_pos (sub_pos.mpr ha') (sub_pos.mpr hz')
  rw [← hdiff, sub_pos, normSq_eq_norm_sq, normSq_eq_norm_sq] at hh
  apply mem_ball_zero_iff.mpr
  rw [discShift, norm_div, div_lt_one₀ hd]
  nlinarith [norm_nonneg (a - z)]

theorem discShift_equivalence {a : ℂ} (ha : a ∈ disc) :
    Biholomorphism (discShift a) (discShift a) disc disc := by
  have hm := discShift_maps_to_disc ha
  have hi : LeftInvOn (discShift a) (discShift a) disc := by
    intro z hz
    have d₁ := discShift_denom ha hz
    have d₂ := discShift_denom ha (hm hz)
    change 1 - star a * ((a - z) / (1 - star a * z)) ≠ 0 at d₂
    unfold discShift
    apply (div_eq_iff d₂).2
    have d₁' : 1 - z * star a ≠ 0 := by rwa [mul_comm z]
    field_simp [d₁, d₁']
    ring
  have hd : DifferentiableOn ℂ (discShift a) disc := by
    intro z hz
    exact (show DifferentiableAt ℂ (discShift a) z by
      unfold discShift
      fun_prop (disch := exact discShift_denom ha hz)).differentiableWithinAt
  exact ⟨hm, hm, hi, hi, hd, hd⟩

theorem disc_automorphism_classification {f g : ℂ → ℂ}
    (h : Biholomorphism f g disc disc) :
    ∃ a ∈ disc, ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun z ↦ c * discShift a z) disc := by
  have h0 : (0 : ℂ) ∈ disc := mem_ball_self zero_lt_one
  let a := g 0
  have ha : a ∈ disc := h.2.1 h0
  have hs := discShift_equivalence ha
  have hs0 : discShift a 0 = a := by simp [discShift]
  have hf0 : (f ∘ discShift a) 0 = 0 := by
    change f (discShift a 0) = 0
    rw [hs0]
    exact h.2.2.2.1 h0
  obtain ⟨c, hc, he⟩ := disc_automorphism_fixing_zero (biholomorphism_comp hs h) hf0
  refine ⟨a, ha, c, hc, fun z hz ↦ ?_⟩
  have hz' := he (hs.1 hz)
  change f (discShift a (discShift a z)) = c * discShift a z at hz'
  rwa [hs.2.2.1 hz] at hz'

theorem harmonic_comp_holomorphic {U V : Set ℂ} {f : ℂ → ℂ} {u : ℂ → ℝ}
    (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) (hm : MapsTo f V U)
    (hu : InnerProductSpace.HarmonicOnNhd u U) :
    InnerProductSpace.HarmonicOnNhd (u ∘ f) V := by
  intro z hz
  have h := hu (f z) (hm hz)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (InnerProductSpace.isOpen_setOfPred_harmonicAt (f := u)) (f z) h
  obtain ⟨F, hF, he⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun _ hy ↦ hball hy)
  have hfz := (hf.analyticOnNhd hV) z hz
  have hcomp := ((hF (f z) (mem_ball_self hr)).comp hfz).harmonicAt_re
  apply (InnerProductSpace.harmonicAt_congr_nhds ?_).mp hcomp
  filter_upwards [hfz.continuousAt.eventually_mem (ball_mem_nhds (f z) hr)] with x hx
  exact he hx

theorem compact_exhaustion {U : Set ℂ} (hU : IsOpen U) :
    Nonempty (CompactExhaustion U) := by
  have := hU.locallyCompactSpace
  have : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact ⟨CompactExhaustion.choice U⟩

theorem injective_holomorphic_deriv_ne_zero {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ}
    (ho : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) (ha : a ∈ U) :
    deriv f a ≠ 0 := by
  have hfa := hf.analyticOnNhd ho a ha
  have hU : ∀ᶠ z in 𝓝 a, z ∈ U := ho.mem_nhds ha
  have hn : ¬ ∀ᶠ z in 𝓝 a, f z - f a = 0 := by
    intro he
    have hpun : ∀ᶠ z in 𝓝[≠] a, f z - f a = 0 ∧ z ∈ U ∧ z ≠ a :=
      (he.filter_mono nhdsWithin_le_nhds).and
        ((hU.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    obtain ⟨z, heq, hz, hza⟩ := hpun.exists
    exact hza (hi hz ha (sub_eq_zero.mp heq))
  obtain ⟨n, g, hg, hg0, he⟩ :=
    (hfa.sub analyticAt_const).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have hfac : (fun z ↦ f z - f a) =ᶠ[𝓝 a] (fun z ↦ (z - a) ^ n * g z) := by
    simpa only [Filter.EventuallyEq, smul_eq_mul, Pi.sub_apply] using he
  clear he
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hg0 (by simpa using hfac.eq_of_nhds.symm)
  by_cases hn1 : n = 1
  · subst n
    have hd := ((hasDerivAt_id a).sub_const a).fun_mul hg.differentiableAt.hasDerivAt
    have hleft := (hfa.differentiableAt.hasDerivAt.sub_const (f a)).congr_of_eventuallyEq hfac.symm
    have hval : deriv f a = g a := by
      simpa using hleft.unique (by simpa using hd)
    exact hval.symm ▸ hg0
  let q : ℂ → ℂ := fun z ↦ (g z / g a) ^ ((n : ℂ)⁻¹)
  have hqa : q a = 1 := by simp [q, hg0]
  have hq : AnalyticAt ℂ q a :=
    (hg.div_const (c := g a)).cpow analyticAt_const (by simp [hg0])
  let t : ℂ → ℂ := fun z ↦ (z - a) * q z
  have ht : AnalyticAt ℂ t a := (analyticAt_id.sub analyticAt_const).mul hq
  have hta : t a = 0 := by simp [t]
  have ht1 : HasDerivAt t 1 a := by
    simpa [t, hqa] using ((hasDerivAt_id a).sub_const a).fun_mul hq.differentiableAt.hasDerivAt
  have htn : ∀ᶠ z in 𝓝 a, f z - f a = t z ^ n * g a := by
    filter_upwards [hfac] with z hz
    rw [hz]
    simp [t, q, mul_pow, cpow_nat_inv_pow _ hn0, div_mul_cancel₀ _ hg0, mul_assoc]
  let S := {z ∈ U | f z - f a = t z ^ n * g a}
  have hS : S ∈ 𝓝 a := hU.and htn
  have hmap : map t (𝓝 a) = 𝓝 (0 : ℂ) := by
    rw [← hta]
    exact ht.hasStrictDerivAt.map_nhds_eq (by rw [ht1.deriv]; exact one_ne_zero)
  have hmem : t '' S ∈ 𝓝 (0 : ℂ) := hmap ▸ Filter.image_mem_map hS
  let ζ := Complex.exp (2 * Real.pi * I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have hζ1 : ζ ≠ 1 := by
    intro h
    exact hn1 (Nat.dvd_one.mp ((hζ.pow_eq_one_iff_dvd 1).mp (by simp [h])))
  have hc : Tendsto (fun w : ℂ ↦ ζ * w) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun w : ℂ ↦ ζ * w) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℂ))).tendsto
  have hevent : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ t '' S ∧ ζ * w ∈ t '' S ∧ w ≠ 0 :=
    (show ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ t '' S from hmem).filter_mono nhdsWithin_le_nhds |>.and
      (((hc.eventually hmem).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨w, ⟨x, hx, htx⟩, ⟨y, hy, hty⟩, hw⟩ := hevent.exists
  have hfx : f x - f a = w ^ n * g a := by simpa [htx] using hx.2
  have hfy : f y - f a = w ^ n * g a := by simpa [hty, mul_pow, hζ.pow_eq_one] using hy.2
  have hxy := hi hx.1 hy.1 (sub_left_injective (hfx.trans hfy.symm))
  exact (hζ1 (mul_right_cancel₀ hw (by simpa [hxy, hty] using htx))).elim

theorem biholomorphism_of_bijOn {U V : Set ℂ} {f : ℂ → ℂ}
    (ho : IsOpen U) (hd : DifferentiableOn ℂ f U) (hb : BijOn f U V) :
    Biholomorphism f (invFunOn f U) U V := by
  have hl := hb.injOn.leftInvOn_invFunOn
  refine ⟨hb.mapsTo, hb.surjOn.mapsTo_invFunOn, hl, hb.surjOn.rightInvOn_invFunOn, hd, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
  have hs := (hd.analyticOnNhd ho x hx).hasStrictDerivAt
  have hn := injective_holomorphic_deriv_ne_zero ho hd hb.injOn hx
  exact (hs.to_local_left_inverse hn (Filter.eventually_of_mem (ho.mem_nhds hx) fun z hz ↦ hl hz))
    |>.hasDerivAt.differentiableAt.differentiableWithinAt
/-- Morphisms are compared on their domain, since their ambient extensions are arbitrary. -/
theorem normalized_disc_map_unique {U : Set ℂ} {a : ℂ} {f g : ℂ → ℂ} {r s : ℝ}
    (ho : IsOpen U) (ha : a ∈ U)
    (hf : DifferentiableOn ℂ f U) (hbf : BijOn f U disc) (hf0 : f a = 0)
    (hg : DifferentiableOn ℂ g U) (hbg : BijOn g U disc) (hg0 : g a = 0)
    (hr : 0 < r) (hs : 0 < s) (hfr : deriv f a = r) (hgs : deriv g a = s) :
    EqOn f g U := by
  have hf' := biholomorphism_of_bijOn ho hf hbf
  have hg' := biholomorphism_of_bijOn ho hg hbg
  have hfinv : Biholomorphism (invFunOn f U) f disc U :=
    ⟨hf'.2.1, hf'.1, hf'.2.2.2.1, hf'.2.2.1, hf'.2.2.2.2.2, hf'.2.2.2.2.1⟩
  have ha' : invFunOn f U 0 = a := by
    simpa [hf0] using hf'.2.2.1 ha
  obtain ⟨c, hc, he⟩ := disc_automorphism_fixing_zero
    (biholomorphism_comp hfinv hg') (show (g ∘ invFunOn f U) 0 = 0 by
      simp [ha', hg0])
  have he' : EqOn g (fun z ↦ c * f z) U := by
    intro z hz
    have hz' := he (hbf.mapsTo hz)
    change g (invFunOn f U (f z)) = c * f z at hz'
    rwa [hf'.2.2.1 hz] at hz'
  have hdc : (s : ℂ) = c * (r : ℂ) := by
    have h' : g =ᶠ[𝓝 a] (fun z ↦ c * f z) := Filter.eventually_of_mem (ho.mem_nhds ha) fun z hz ↦ he' hz
    have hh := ((hf.differentiableAt (ho.mem_nhds ha)).hasDerivAt.const_mul c)
    rw [← hgs, h'.deriv_eq, hh.deriv, hfr]
  have hrs : s = r := by
    simpa [norm_mul, hc, norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hr]
      using congrArg norm hdc
  have hc1 : c = 1 := by
    rw [hrs] at hdc
    exact mul_right_cancel₀ (ofReal_ne_zero.mpr hr.ne') (hdc.symm.trans (one_mul _).symm)
  intro z hz
  simpa [hc1] using (he' hz).symm
theorem disc_rotation {c : ℂ} (hc : ‖c‖ = 1) :
    Biholomorphism (fun z ↦ c * z) (fun z ↦ c⁻¹ * z) disc disc := by
  have hi : ‖c⁻¹‖ = 1 := by simp [norm_inv, hc]
  have hn : c ≠ 0 := norm_pos_iff.mp (hc ▸ zero_lt_one)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simpa [disc, mem_ball_zero_iff, norm_mul, hc] using hz
  · intro z hz
    simpa [disc, mem_ball_zero_iff, norm_mul, hi] using hz
  · intro z _
    change c⁻¹ * (c * z) = z
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · intro z _
    change c * (c⁻¹ * z) = z
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · fun_prop
  · fun_prop

theorem normalize_disc_map {U : Set ℂ} (ho : IsOpen U) {a : ℂ} (ha : a ∈ U)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f U) (hb : BijOn f U disc) (h0 : f a = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ BijOn F U disc ∧ F a = 0 ∧
      ∃ r : ℝ, 0 < r ∧ deriv F a = r := by
  have hn := injective_holomorphic_deriv_ne_zero ho hd hb.injOn ha
  let c : ℂ := (‖deriv f a‖ : ℂ) / deriv f a
  have hp := norm_pos_iff.mpr hn
  have hc : ‖c‖ = 1 := by simp [c, norm_real, hp.ne']
  obtain ⟨hm, hg, hl, hr, hadd, _⟩ := disc_rotation hc
  have hbij : BijOn (fun z ↦ c * z) disc disc := by
    exact ⟨hm, hl.injOn, fun z hz ↦ ⟨_, hg hz, hr hz⟩⟩
  let F : ℂ → ℂ := fun z ↦ c * f z
  have hF : HasDerivAt F (c * deriv f a) a :=
    (hd.differentiableAt (ho.mem_nhds ha)).hasDerivAt.const_mul c
  refine ⟨F, hadd.comp hd hb.mapsTo, hbij.comp hb, by simp [F, h0], ‖deriv f a‖, hp, ?_⟩
  rw [hF.deriv]
  exact div_mul_cancel₀ _ hn
/-- The normalization is unique on the domain. -/
theorem riemann_mapping_theorem {U : Set ℂ} (ho : IsOpen U) (hs : IsSimplyConnected U)
    (hp : U ≠ univ) {a : ℂ} (ha : a ∈ U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ BijOn f U disc ∧ f a = 0 ∧
      (∃ r : ℝ, 0 < r ∧ deriv f a = r) ∧
      ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → BijOn g U disc → g a = 0 →
        (∃ s : ℝ, 0 < s ∧ deriv g a = s) → EqOn f g U := by
  obtain ⟨f, hdf, hbf, hf0, _⟩ := Complex.exists_bijOn_unitBall_map_eq_zero ho hs hp ha
  obtain ⟨F, hF, hFb, hF0, r, hr, hFr⟩ := normalize_disc_map ho ha hdf hbf hf0
  refine ⟨F, hF, hFb, hF0, ⟨r, hr, hFr⟩, ?_⟩
  rintro g hg hgb hg0 ⟨s, hs', hgs⟩
  exact normalized_disc_map_unique ho ha hF hFb hF0 hg hgb hg0 hr hs' hFr hgs

theorem simply_connected_domains_biholomorphic {U V : Set ℂ}
    (hoU : IsOpen U) (hsU : IsSimplyConnected U) (hpU : U ≠ univ)
    (hoV : IsOpen V) (hsV : IsSimplyConnected V) (hpV : V ≠ univ) :
    ∃ f g : ℂ → ℂ, Biholomorphism f g U V := by
  obtain ⟨a, ha⟩ := hsU.nonempty
  obtain ⟨b, hb⟩ := hsV.nonempty
  obtain ⟨f, hdf, hbf, _⟩ := riemann_mapping_theorem hoU hsU hpU ha
  obtain ⟨g, hdg, hbg, _⟩ := riemann_mapping_theorem hoV hsV hpV hb
  have hf := biholomorphism_of_bijOn hoU hdf hbf
  obtain ⟨hm, hm', hl, hr, hd, hd'⟩ := biholomorphism_of_bijOn hoV hdg hbg
  have hg : Biholomorphism (invFunOn g V) g disc V := ⟨hm', hm, hr, hl, hd', hd⟩
  exact ⟨_, _, biholomorphism_comp hf hg⟩

theorem locally_uniform_limit_injective_or_constant {U : Set ℂ}
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : ∀ n, DifferentiableOn ℂ (f n) U) (hi : ∀ n, InjOn (f n) U)
    (ht : TendstoLocallyUniformlyOn f g atTop U) :
    (∃ c : ℂ, EqOn g (fun _ ↦ c) U) ∨ InjOn g U :=
  Complex.eqOn_const_or_injOn_of_tendstoLocallyUniformlyOn ho hc
    (.of_forall hi) (.of_forall hd) ht

theorem montel_equicontinuous_on_compact {ι : Type*} {U : Set ℂ} {f : ι → ℂ → ℂ}
    (ho : IsOpen U) (hd : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ i z, z ∈ K → ‖f i z‖ ≤ C)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    UniformEquicontinuousOn f K := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open ho hKU
  exact Complex.uniformEquicontinuousOn_of_thickening_subset_of_forall_norm_le hδ
    (Metric.thickening_subset_cthickening δ K)
    (fun i ↦ (hd i).mono hδU) (hb _ hK.cthickening hδU)
open scoped UniformConvergence in
theorem montel_normal_family {U : Set ℂ} {f : ℕ → ℂ → ℂ}
    (ho : IsOpen U) (hd : ∀ n, DifferentiableOn ℂ (f n) U)
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ n z, z ∈ K → ‖f n z‖ ≤ C) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoLocallyUniformlyOn (f ∘ φ) g atTop U := by
  let S : Set (Set ℂ) := {K | K ⊆ U ∧ IsCompact K}
  let v (n : ℕ) : ℂ →ᵤ[S] ℂ := UniformOnFun.ofFun S (f n)
  let eval : (ℂ →ᵤ[S] ℂ) → (ℂ → ℂ) := UniformOnFun.toFun S
  have hcnt : (𝓤 (ℂ →ᵤ[S] ℂ)).IsCountablyGenerated := by
    have := ho.locallyCompactSpace
    have : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
    let K : CompactExhaustion U := default
    apply UniformOnFun.isCountablyGenerated_uniformity (t := fun n ↦ (Subtype.val : U → ℂ) '' K n)
    · intro n
      exact ⟨image_val_subset, (K.isCompact n).image continuous_subtypeVal⟩
    · exact monotone_image.comp K.subset
    · rintro A ⟨hAU, hAc⟩
      lift A to Set U using hAU
      rw [← Subtype.isCompact_iff] at hAc
      exact (K.exists_superset_of_isCompact hAc).imp fun n hn ↦ by gcongr
  have hcompact := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (fun K (hK : K ∈ S) ↦ hK.2) (α := ℂ) (s := range v) (F := eval) .id ?_ ?_
  · obtain ⟨g, -, φ, hmono, ht⟩ := hcompact.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
    have hloc : TendstoLocallyUniformlyOn (f ∘ φ) (eval g) atTop U := by
      simpa [UniformOnFun.tendsto_iff_tendstoUniformlyOn,
        tendstoLocallyUniformlyOn_iff_forall_isCompact ho, S, v, eval, Function.comp_def] using ht
    exact ⟨eval g, hloc.differentiableOn (.of_forall fun n ↦ hd (φ n)) ho, φ, hmono, hloc⟩
  · intro K hK
    have h := montel_equicontinuous_on_compact ho hd hb hK.2 hK.1
    let index : range v → ℕ := fun u ↦ u.2.choose
    have he (u : range v) : eval u = f (index u) := by
      exact (congrArg eval u.2.choose_spec).symm
    have heq : eval ∘ (Subtype.val : range v → ℂ →ᵤ[S] ℂ) = f ∘ index := funext he
    rw [heq]
    exact (h.comp index).equicontinuousOn
  · intro K hK z hz
    obtain ⟨C, hC⟩ := hb K hK.2 hK.1
    refine ⟨closedBall 0 C, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hC n z hz)
noncomputable def realMoebius (m : SL(2, ℝ)) (z : ℂ) : ℂ :=
  ((m 0 0 : ℝ) * z + (m 0 1 : ℝ)) / ((m 1 0 : ℝ) * z + (m 1 1 : ℝ))

private theorem realMoebius_action (m : SL(2, ℝ)) (z : UpperHalfPlane) :
    realMoebius m z = (↑(m • z) : ℂ) := by
  simpa [realMoebius] using (UpperHalfPlane.coe_specialLinearGroup_apply m z).symm

theorem real_moebius_biholomorphism (m : SL(2, ℝ)) :
    Biholomorphism (realMoebius m) (realMoebius m⁻¹) halfPlane halfPlane := by
  have hm (M : SL(2, ℝ)) : MapsTo (realMoebius M) halfPlane halfPlane := by
    intro z hz
    let w : UpperHalfPlane := ⟨z, hz⟩
    change 0 < (realMoebius M w).im
    rw [realMoebius_action]
    exact (M • w).im_pos
  have hi (M : SL(2, ℝ)) : LeftInvOn (realMoebius M⁻¹) (realMoebius M) halfPlane := by
    intro z hz
    let w : UpperHalfPlane := ⟨z, hz⟩
    change realMoebius M⁻¹ (realMoebius M w) = (w : ℂ)
    rw [realMoebius_action, realMoebius_action, inv_smul_smul]
  have hd (M : SL(2, ℝ)) : DifferentiableOn ℂ (realMoebius M) halfPlane := by
    intro z hz
    change 0 < z.im at hz
    have hden : ((M 1 0 : ℝ) : ℂ) * z + (M 1 1 : ℝ) ≠ 0 := by
      convert UpperHalfPlane.denom_ne_zero_of_im
        (Matrix.SpecialLinearGroup.mapGL ℝ M) (ne_of_gt hz) using 1
      simp [UpperHalfPlane.denom]
    exact (show DifferentiableAt ℂ (realMoebius M) z by
      unfold realMoebius
      fun_prop (disch := exact hden)).differentiableWithinAt
  exact ⟨hm m, hm m⁻¹, hi m, by simpa using hi m⁻¹, hd m, hd m⁻¹⟩
/-- The upper-half-plane branch of the Schwarz–Christoffel integrand. -/
noncomputable def schwarzChristoffelKernel {n : ℕ} (A β : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∏ k : Fin n, (z - (A k : ℂ)) ^ (-(β k : ℂ))

theorem schwarz_christoffel_kernel_analytic {n : ℕ} (A β : Fin n → ℝ) :
    AnalyticOnNhd ℂ (schwarzChristoffelKernel A β) halfPlane := by
  intro z hz
  unfold schwarzChristoffelKernel
  change 0 < z.im at hz
  have hk (k : Fin n) : AnalyticAt ℂ (fun w : ℂ ↦ (w - (A k : ℂ)) ^ (-(β k : ℂ))) z :=
    (analyticAt_id.sub analyticAt_const).cpow analyticAt_const
      (mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne')))
  have hprod (s : Finset (Fin n)) :
      AnalyticAt ℂ (fun w : ℂ ↦ ∏ k ∈ s, (w - (A k : ℂ)) ^ (-(β k : ℂ))) z := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (analyticAt_const (v := (1 : ℂ)) (x := z))
    | insert k s hks ih =>
      simpa only [Finset.prod_insert hks, Pi.mul_def] using (hk k).mul ih
  exact hprod Finset.univ

theorem schwarz_christoffel_kernel_nonzero {n : ℕ} (A β : Fin n → ℝ) {z : ℂ}
    (hz : z ∈ halfPlane) : schwarzChristoffelKernel A β z ≠ 0 := by
  change 0 < z.im at hz
  unfold schwarzChristoffelKernel
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  refine cpow_ne_zero_iff.mpr (Or.inl ?_)
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  exact hz.ne' hi

theorem schwarz_christoffel_local_primitive {n : ℕ} (A β : Fin n → ℝ) {z : ℂ} {r : ℝ}
    (h : ball z r ⊆ halfPlane) :
    ∃ F : ℂ → ℂ, ∀ w ∈ ball z r, HasDerivAt F (schwarzChristoffelKernel A β w) w :=
  ((schwarz_christoffel_kernel_analytic A β).mono h).differentiableOn.isExactOn_ball
theorem complex_harmonic_comp_holomorphic {U V : Set ℂ} {f u : ℂ → ℂ}
    (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) (hm : MapsTo f V U)
    (hu : InnerProductSpace.HarmonicOnNhd u U) :
    InnerProductSpace.HarmonicOnNhd (u ∘ f) V := by
  intro z hz
  have hre := (harmonic_comp_holomorphic hV hf hm
    (u := fun w ↦ (u w).re) (fun w hw ↦ (hu w hw).comp_CLM reCLM)) z hz
  have him := (harmonic_comp_holomorphic hV hf hm
    (u := fun w ↦ (u w).im) (fun w hw ↦ (hu w hw).comp_CLM imCLM)) z hz
  have h := (hre.comp_CLM ofRealCLM).add (him.comp_CLM (I • ofRealCLM))
  apply (InnerProductSpace.harmonicAt_congr_nhds ?_).mp h
  exact .of_forall fun w ↦ by
    change ((u (f w)).re : ℂ) + I * ((u (f w)).im : ℂ) = u (f w)
    simpa [mul_comm] using Complex.re_add_im (u (f w))
end SteinShakarchi.Chapter08
