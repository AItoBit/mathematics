import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Homotopy.Equiv

/-! Selected results and winding-number tools for Munkres, *Topology*, Chapter 10. -/

open Set Topology unitInterval
open scoped ContinuousMap

namespace MunkresTopology.Chapter10

noncomputable abbrev PuncturedPlane := ({0} : Set ℂ)ᶜ

noncomputable def circleInPuncturedPlane : C(Circle, PuncturedPlane) :=
  ⟨fun z ↦ ⟨z, z.coe_ne_zero⟩, continuous_subtypeVal.subtype_mk _⟩

noncomputable def radialProjection : C(PuncturedPlane, Circle) := by
  have hn (z : PuncturedPlane) : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.property
  refine ⟨fun z ↦ ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
  · simp [hn z]
  · exact (continuous_subtypeVal.div (Complex.continuous_ofReal.comp continuous_subtypeVal.norm)
      (fun z ↦ Complex.ofReal_ne_zero.mpr (hn z))).subtype_mk _

theorem radial_projection_retraction :
    radialProjection.comp circleInPuncturedPlane = ContinuousMap.id Circle := by
  ext z
  change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = z
  simp

/-- Radial deformation of the punctured plane onto the unit circle. -/
noncomputable def puncturedPlaneEquivCircle : PuncturedPlane ≃ₕ Circle where
  toFun := radialProjection
  invFun := circleInPuncturedPlane
  left_inv := by
    let s (p : I × PuncturedPlane) : ℝ :=
      (1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖ + (p.1 : ℝ)
    have hn (z : PuncturedPlane) : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property
    have hs (p : I × PuncturedPlane) : 0 < s p := by
      rcases eq_or_lt_of_le p.1.property.1 with h | h
      · simp [s, ← h, hn]
      · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr p.1.property.2)
          (hn p.2).le) h
    have hc : Continuous s := by
      have h₁ : Continuous (fun p : I × PuncturedPlane ↦ (p.1 : ℝ)) :=
        continuous_subtypeVal.comp continuous_fst
      have h₂ : Continuous (fun p : I × PuncturedPlane ↦ (p.2 : ℂ)) :=
        continuous_subtypeVal.comp continuous_snd
      exact ((continuous_const.sub h₁).div h₂.norm (fun p ↦ (hn p.2).ne')).add h₁
    refine ⟨⟨⟨fun p ↦ ⟨(s p : ℂ) * (p.2 : ℂ),
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hs p).ne') p.2.property⟩,
      ((Complex.continuous_ofReal.comp hc).mul
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩, ?_, ?_⟩⟩
    · intro z
      apply Subtype.ext
      change (s (0, z) : ℂ) * (z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ)
      simp [s, div_eq_mul_inv, mul_comm]
    · intro z
      apply Subtype.ext
      change (s (1, z) : ℂ) * (z : ℂ) = z
      simp [s]
  right_inv := by rw [radial_projection_retraction]

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def unitAddCircleHomeomorph : AddCircle (1 : ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

/-- Winding number of a loop in the period-one additive circle. -/
noncomputable def loopWinding {x : AddCircle (1 : ℝ)} (γ : Path x x) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.fromPath (.mk γ))

theorem loop_winding_lift {x : AddCircle (1 : ℝ)} (γ : Path x x) (L : C(I, ℝ))
    (hL : (↑) ∘ L = γ) :
    (loopWinding γ : ℝ) = L 1 - L 0 := by
  simpa [loopWinding] using AddCircle.windingNumber_eq_div γ L hL

theorem loop_winding_constant (x : AddCircle (1 : ℝ)) : loopWinding (Path.refl x) = 0 := by
  let a := (AddCircle.equivIco 1 0 x : ℝ)
  have ha : (a : AddCircle (1 : ℝ)) = x := AddCircle.coe_equivIco
  exact_mod_cast (show (loopWinding (Path.refl x) : ℝ) = 0 from by
    rw [loop_winding_lift (Path.refl x) (ContinuousMap.const I a) (funext fun _ ↦ ha)]
    simp)

theorem loop_winding_homotopy (H : C(I × I, AddCircle (1 : ℝ)))
    (hloop : ∀ t, H (t, 1) = H (t, 0)) :
    let γ (t : I) : Path (H (t, 0)) (H (t, 0)) :=
      ⟨⟨fun u ↦ H (t, u), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, hloop t⟩
    ∀ t u, loopWinding (γ t) = loopWinding (γ u) := by
  let p := ((↑) : ℝ → AddCircle (1 : ℝ))
  let hp : IsCoveringMap p := AddCircle.isCoveringMap_coe 1
  let f : C(I, AddCircle (1 : ℝ)) :=
    ⟨fun u ↦ H (0, u), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let a := (AddCircle.equivIco 1 0 (f 0) : ℝ)
  have ha : f 0 = p a := AddCircle.coe_equivIco.symm
  let L := hp.liftPath f a ha
  have hL (u : I) : H (0, u) = p (L u) := (congrFun (hp.liftPath_lifts f a ha) u).symm
  let G := hp.liftHomotopy H L hL
  have hG (t u : I) : p (G (t, u)) = H (t, u) :=
    congrFun (hp.liftHomotopy_lifts H L hL) (t, u)
  let d (t : I) := G (t, 1) - G (t, 0)
  have hdc : Continuous d :=
    (G.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (G.continuous.comp (continuous_id.prodMk continuous_const))
  have hd (t : I) : p (d t) = 0 := by
    change ((G (t, 1) - G (t, 0) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_sub, show (↑(G (t, 1)) : AddCircle (1 : ℝ)) = H (t, 1) from hG t 1,
      show (↑(G (t, 0)) : AddCircle (1 : ℝ)) = H (t, 0) from hG t 0, hloop t, sub_self]
  have hconst (t u : I) : d t = d u :=
    hp.const_of_comp hdc (fun t u ↦ (hd t).trans (hd u).symm) t u
  intro γ t u
  have he (t : I) : (loopWinding (γ t) : ℝ) = d t :=
    loop_winding_lift (γ t) ⟨fun u ↦ G (t, u), G.continuous.comp
      (continuous_const.prodMk continuous_id)⟩ (funext (hG t))
  exact_mod_cast (he t |>.trans (hconst t u) |>.trans (he u).symm)

open Complex Metric

theorem exterior_path_connected {r : ℝ} (hr : 0 ≤ r) :
    IsPathConnected {z : ℂ | r < ‖z‖} := by
  let F : Circle × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * (p.1 : ℂ)
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp continuous_snd).mul (continuous_subtypeVal.comp continuous_fst)
  have hS : IsPathConnected ((univ : Set Circle) ×ˢ Ioi r) :=
    (isPathConnected_univ : IsPathConnected (univ : Set Circle)).prod ((convex_Ioi r).isPathConnected nonempty_Ioi)
  have he : F '' ((univ : Set Circle) ×ˢ Ioi r) = {z : ℂ | r < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨u, t⟩, ht, rfl⟩
      have ht' : r < t := ht.2
      change r < ‖(t : ℂ) * (u : ℂ)‖
      simpa [norm_mul, abs_of_nonneg (hr.trans ht'.le)] using ht'
    · intro hz
      have hzr : r < ‖z‖ := hz
      have hn : ‖z‖ ≠ 0 := (hr.trans_lt hzr).ne'
      let u := radialProjection ⟨z, norm_ne_zero_iff.mp hn⟩
      refine ⟨(u, ‖z‖), ⟨mem_univ _, hz⟩, ?_⟩
      change (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
      field_simp [Complex.ofReal_ne_zero.mpr hn]
  exact he ▸ hS.image hF

theorem compact_complement_unique_unbounded_component (K : Set ℂ) (hK : IsCompact K) :
    ∃! C : Set ℂ, (∃ x ∈ Kᶜ, C = connectedComponentIn Kᶜ x) ∧ ¬ Bornology.IsBounded C := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  let r := max R 0
  have hr : 0 ≤ r := le_max_right _ _
  let B := {z : ℂ | r < ‖z‖}
  have hBc : B ⊆ Kᶜ := by
    intro z hz hk
    have hzr : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hk
    exact (not_lt_of_ge (hzr.trans (le_max_left _ _))) hz
  have hfar (s : ℝ) : ∃ z : ℂ, z ∈ B ∧ s < ‖z‖ := by
    let t := max r s + 1
    have h₁ : r < t := lt_of_le_of_lt (le_max_left _ _) (by dsimp [t]; linarith)
    have h₂ : s < t := lt_of_le_of_lt (le_max_right _ _) (by dsimp [t]; linarith)
    exact ⟨(t : ℂ), by simpa [B, abs_of_nonneg (hr.trans h₁.le)] using h₁,
      by simpa [abs_of_nonneg (hr.trans h₁.le)] using h₂⟩
  obtain ⟨x, hx, _⟩ := hfar r
  have hsub : B ⊆ connectedComponentIn Kᶜ x :=
    (exterior_path_connected hr).isConnected.isPreconnected.subset_connectedComponentIn hx hBc
  refine ⟨connectedComponentIn Kᶜ x, ⟨⟨x, hBc hx, rfl⟩, ?_⟩, ?_⟩
  · intro hb
    obtain ⟨s, hs⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hb
    obtain ⟨z, hz, hsz⟩ := hfar s
    exact (not_lt_of_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hs (hsub hz))) hsz
  · rintro C ⟨⟨y, hy, rfl⟩, hyu⟩
    have hex : ∃ z ∈ connectedComponentIn Kᶜ y, z ∈ B := by
      by_contra! h
      apply hyu
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r)).subset fun z hz ↦ Metric.mem_closedBall.mpr ?_
      rw [dist_zero_right]
      exact le_of_not_gt (h z hz)
    obtain ⟨z, hz, hzB⟩ := hex
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq (hsub hzB)).symm

/-- Radial direction from a point off the loop to each point of the loop. -/
noncomputable def loopDirection {x : ℂ} (γ : Path x x) :
    C(↥((range γ)ᶜ : Set ℂ) × I, AddCircle (1 : ℝ)) := by
  have hv (p : ↥((range γ)ᶜ : Set ℂ) × I) : γ p.2 - (p.1 : ℂ) ≠ 0 :=
    fun he ↦ p.1.property ⟨p.2, sub_eq_zero.mp he⟩
  let F : C(↥((range γ)ᶜ : Set ℂ) × I, PuncturedPlane) :=
    ⟨fun p ↦ ⟨γ p.2 - (p.1 : ℂ), hv p⟩,
      ((γ.continuous.comp continuous_snd).sub
        (continuous_subtypeVal.comp continuous_fst)).subtype_mk _⟩
  exact unitAddCircleHomeomorph.symm.toContinuousMap.comp (radialProjection.comp F)

noncomputable def windingAbout {x : ℂ} (γ : Path x x) (p : ↥((range γ)ᶜ : Set ℂ)) : ℤ :=
  loopWinding (⟨⟨fun t ↦ loopDirection γ (p, t),
    (loopDirection γ).continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, by
    change unitAddCircleHomeomorph.symm (radialProjection ⟨γ 1 - p.val, _⟩) =
      unitAddCircleHomeomorph.symm (radialProjection ⟨γ 0 - p.val, _⟩)
    simp [γ.source, γ.target]⟩ : Path (loopDirection γ (p, 0)) (loopDirection γ (p, 0)))

theorem winding_constant_along_complement_path {x : ℂ} (γ : Path x x)
    {p q : ↥((range γ)ᶜ : Set ℂ)} (α : Path p q) : windingAbout γ p = windingAbout γ q := by
  let H : C(I × I, AddCircle (1 : ℝ)) :=
    ⟨fun u ↦ loopDirection γ (α u.1, u.2),
      (loopDirection γ).continuous.comp ((α.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hH (t : I) : H (t, 1) = H (t, 0) := by
    change unitAddCircleHomeomorph.symm (radialProjection ⟨γ 1 - (α t).val, _⟩) =
      unitAddCircleHomeomorph.symm (radialProjection ⟨γ 0 - (α t).val, _⟩)
    simp [γ.source, γ.target]
  have h := loop_winding_homotopy H hH 0 1
  change windingAbout γ (α 0) = windingAbout γ (α 1) at h
  simpa only [α.source, α.target] using h

theorem different_winding_separates {x : ℂ} (γ : Path x x) {p q : ↥((range γ)ᶜ : Set ℂ)}
    (h : windingAbout γ p ≠ windingAbout γ q) : ¬ Joined p q :=
  fun ⟨α⟩ ↦ h (winding_constant_along_complement_path γ α)



theorem winding_zero_outside_containing_ball {x : ℂ} (γ : Path x x)
    (p : ↥((range γ)ᶜ : Set ℂ)) (h : ∀ t, ‖γ t‖ < ‖(p : ℂ)‖) :
    windingAbout γ p = 0 := by
  let F (u : I × I) : ℂ := (1 - (u.1 : ℝ)) • γ u.2 - (p : ℂ)
  have hn (u : I × I) : F u ≠ 0 := by
    intro he
    have he' : (1 - (u.1 : ℝ)) • γ u.2 = (p : ℂ) := sub_eq_zero.mp he
    have hs : 0 ≤ 1 - (u.1 : ℝ) := sub_nonneg.mpr u.1.property.2
    have hs' : 1 - (u.1 : ℝ) ≤ 1 := by linarith [u.1.property.1]
    have hd : ‖(1 - (u.1 : ℝ)) • γ u.2‖ ≤ ‖γ u.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs'
    rw [he'] at hd
    exact (not_lt_of_ge hd) (h u.2)
  have hf : Continuous F := by dsimp [F]; fun_prop
  let G : C(I × I, PuncturedPlane) := ⟨fun u ↦ ⟨F u, hn u⟩, hf.subtype_mk _⟩
  let H := unitAddCircleHomeomorph.symm.toContinuousMap.comp (radialProjection.comp G)
  have hh (t : I) : H (t, 1) = H (t, 0) := by
    have he : G (t, 1) = G (t, 0) := Subtype.ext (by simp [G, F, γ.source, γ.target])
    exact congrArg (fun z ↦ unitAddCircleHomeomorph.symm (radialProjection z)) he
  let L (t : I) : Path (H (t, 0)) (H (t, 0)) :=
    ⟨⟨fun u ↦ H (t, u), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, hh t⟩
  have he : loopWinding (L 0) = loopWinding (L 1) := loop_winding_homotopy H hh 0 1
  have h₁ : L 1 = Path.refl (H (1, 0)) := by
    ext t
    have hd : G (1, t) = G (1, 0) := Subtype.ext (by simp [G, F])
    exact congrArg (fun z ↦ unitAddCircleHomeomorph.symm (radialProjection z)) hd
  have hExt {a b : AddCircle (1 : ℝ)} (P : Path a a) (Q : Path b b)
      (heq : ∀ t, P t = Q t) : loopWinding P = loopWinding Q := by
    have hab : a = b := P.source.symm.trans ((heq 0).trans Q.source)
    subst b
    exact congrArg loopWinding (Path.ext (funext heq))
  have hw : loopWinding (L 0) = windingAbout γ p := by
    unfold windingAbout
    apply hExt
    intro t
    have hn' : γ t - p.val ≠ 0 := fun hzero ↦ p.property ⟨t, sub_eq_zero.mp hzero⟩
    have hd : G (0, t) = ⟨γ t - p.val, hn'⟩ := by
      apply Subtype.ext
      simp [G, F]
    exact congrArg (fun z ↦ unitAddCircleHomeomorph.symm (radialProjection z)) hd
  rw [← hw, he, h₁, loop_winding_constant]

theorem winding_zero_on_unbounded_component {x : ℂ} (γ : Path x x)
    (p : ↥((range γ)ᶜ : Set ℂ))
    (h : ¬ Bornology.IsBounded (connectedComponentIn (range γ)ᶜ p.val)) :
    windingAbout γ p = 0 := by
  let K := range γ
  let C := connectedComponentIn Kᶜ p.val
  have hk : IsCompact K := isCompact_range γ.continuous
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hk.isBounded
  have hex : ∃ z ∈ C, R < ‖z‖ := by
    by_contra! hn
    apply h
    exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
      (fun z hz ↦ Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hn z hz))
  obtain ⟨q, hq, hqR⟩ := hex
  have hC : C ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hCo : IsOpen C := hk.isClosed.isOpen_compl.connectedComponentIn
  have hCp : IsPathConnected C :=
    hCo.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr p.property)
  let q' : ↥(Kᶜ) := ⟨q, hC hq⟩
  obtain ⟨α⟩ := (hCp.joinedIn p.val (mem_connectedComponentIn p.property) q hq).mono hC
    |>.joined_subtype
  have hzero : windingAbout γ q' = 0 := winding_zero_outside_containing_ball γ q' fun t ↦
    lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (mem_range_self t)) hqR
  exact (winding_constant_along_complement_path γ α).trans hzero

theorem cauchy_integral_round_circle {c w : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    (∮ z in C(c, R), f z / (z - w)) = (2 : ℂ) * Real.pi * Complex.I * f w := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using hf.circleIntegral_sub_inv_smul hw

theorem cauchy_round_circle_normalized {c w : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    ((2 : ℂ) * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C(c, R), f z / (z - w)) = f w := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using
    hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

end MunkresTopology.Chapter10
