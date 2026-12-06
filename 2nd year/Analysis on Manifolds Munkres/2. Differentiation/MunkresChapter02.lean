module
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Munkres, Analysis on Manifolds, Chapter 2

Selected results from §§5–9. Derivatives are continuous linear maps.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace Munkres.Chapter02

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Theorem 5.1, existence and value of the directional derivative. -/
theorem directional_derivative {f : E → F} {D : E →L[ℝ] F} {a : E}
    (hf : HasFDerivAt f D a) (v : E) : HasLineDerivAt ℝ f (D v) a v :=
  hf.hasLineDerivAt v

/-- Theorem 5.2, continuity relative to the domain of a derivative. -/
theorem continuous_of_derivative {f : E → F} {D : E →L[ℝ] F} {s : Set E} {a : E}
    (hf : HasFDerivWithinAt f D s a) : ContinuousWithinAt f s a :=
  hf.continuousWithinAt

/-- Theorem 5.3, each derivative coefficient is the derivative along its coordinate axis. -/
theorem coordinate_partial {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    {D : (Fin m → ℝ) →L[ℝ] ℝ} {a : Fin m → ℝ}
    (hf : HasFDerivAt f D a) (i : Fin m) :
    lineDeriv ℝ f a (Pi.single i 1) = D (Pi.single i 1) :=
  (hf.hasLineDerivAt _).lineDeriv

/-- Theorem 5.4, the derivative is assembled from the derivatives of its components. -/
theorem derivative_coordinates {n : ℕ} {f : E → Fin n → ℝ}
    {D : E →L[ℝ] (Fin n → ℝ)} {a : E} :
    HasFDerivAt f D a ↔ ∀ i, HasFDerivAt (fun x => f x i)
      ((ContinuousLinearMap.proj i).comp D) a :=
  hasFDerivAt_pi'

/-- Theorem 6.1, the scalar mean-value theorem. -/
theorem scalar_mean_value {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab hc hd

/-- Theorem 6.3, symmetry of the second derivative of a C² function. -/
theorem second_derivative_symmetric {f : E → ℝ} {a : E}
    (hf : ContDiffAt ℝ 2 f a) : IsSymmSndFDerivAt ℝ f a :=
  hf.isSymmSndFDerivAt (by simp)

/-- Theorem 7.1, chain rule on subsets. -/
theorem chain_rule {f : E → F} {g : F → G}
    {Df : E →L[ℝ] F} {Dg : F →L[ℝ] G}
    {s : Set E} {t : Set F} {a : E} (hmap : MapsTo f s t)
    (hf : HasFDerivWithinAt f Df s a) (hg : HasFDerivWithinAt g Dg t (f a)) :
    HasFDerivWithinAt (g ∘ f) (Dg.comp Df) s a :=
  hg.comp a hf hmap

/-- Corollary 7.2, smoothness of a composite. -/
theorem smooth_comp {n : ℕ∞ω} {f : E → F} {g : F → G}
    {s : Set E} {t : Set F} (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g t)
    (hm : MapsTo f s t) : ContDiffOn ℝ n (g ∘ f) s :=
  hg.comp hf hm

/-- Theorem 7.3, the mean-value identity along a segment. -/
theorem segment_mean_value {f : E → ℝ} (a h : E)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (a + t • h)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f (a + h) - f a = fderiv ℝ f (a + t • h) h := by
  let path : ℝ → E := fun t => a + t • h
  have hp (t : ℝ) : HasDerivAt path h t := by
    simpa [path] using ((hasDerivAt_id t).smul_const h).const_add a
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ path) (fderiv ℝ f (path t) h) t :=
    (hf t ht).hasFDerivAt.comp_hasDerivAt t (hp t)
  have hc : ContinuousOn (f ∘ path) (Icc (0 : ℝ) 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (f ∘ path) (Ioo (0 : ℝ) 1) :=
    fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := scalar_mean_value zero_lt_one hc hdiff
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv] at he
  exact ⟨t, ht, by simpa [Function.comp_def, path] using he.symm⟩

/-- Theorem 7.4, the derivative identity forced by a local left inverse. -/
theorem left_inverse_derivative {f : E → F} {g : F → E} {a : E}
    {Df : E →L[ℝ] F} {Dg : F →L[ℝ] E}
    (hf : HasFDerivAt f Df a) (hg : HasFDerivAt g Dg (f a))
    (hi : g ∘ f =ᶠ[𝓝 a] id) : Dg.comp Df = ContinuousLinearMap.id ℝ E := by
  have hcomp := hg.comp a hf
  exact (hcomp.congr_of_eventuallyEq hi.symm).unique (hasFDerivAt_id a)

section Inverse

/-- Lemma 8.1, a local lower Lipschitz bound for an invertible derivative. -/
theorem local_antilipschitz {f : E → F} {a : E} {D : E ≃L[ℝ] F}
    (hf : ContDiffAt ℝ 1 f a) (hD : HasFDerivAt f (D : E →L[ℝ] F) a) :
    ∃ s : Set E, a ∈ s ∧ IsOpen s ∧ ∃ K : NNReal, AntilipschitzWith K (s.domRestrict f) := by
  have hd := hf.hasStrictFDerivAt' hD (by norm_num)
  obtain ⟨s, ha, hs, happ⟩ := hd.approximates_deriv_on_open_nhds
  refine ⟨s, ha, hs, _, happ.antilipschitz ?_⟩
  exact D.subsingleton_or_nnnorm_symm_pos.imp id fun h =>
    NNReal.half_lt_self (ne_of_gt (inv_pos.2 h))

variable [CompleteSpace E]

/-- The local inverse theorem (Theorem 8.3), in open partial homeomorphism form.
The inverse has the same smoothness at the image of the base point. -/
theorem local_inverse {n : ℕ∞ω} {f : E → F} {a : E} {D : E ≃L[ℝ] F}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n f a) (hD : HasFDerivAt f (D : E →L[ℝ] F) a) :
    ∃ e : OpenPartialHomeomorph E F, (e : E → F) = f ∧ a ∈ e.source ∧
      f a ∈ e.target ∧ ContDiffAt ℝ n (e.symm : F → E) (f a) := by
  refine ⟨hf.toOpenPartialHomeomorph f hD hn, rfl,
    hf.mem_toOpenPartialHomeomorph_source hD hn,
    hf.image_mem_toOpenPartialHomeomorph_target hD hn, ?_⟩
  exact hf.to_localInverse hD hn

/-- Theorem 8.3 in open-neighborhood form, with a C¹ inverse throughout the target. -/
theorem c1_inverse_neighborhoods {f : E → F} {a : E} {D : E ≃L[ℝ] F}
    (hf : ContDiffAt ℝ 1 f a) (hD : HasFDerivAt f (D : E →L[ℝ] F) a) :
    ∃ U : Set E, ∃ V : Set F, ∃ g : F → E,
      IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ f a ∈ V ∧ BijOn f U V ∧
        LeftInvOn g f U ∧ RightInvOn g f V ∧ ContDiffOn ℝ 1 g V := by
  obtain ⟨e, he, ha, hfa, hsmooth⟩ := local_inverse (by norm_num) hf hD
  obtain ⟨W, hW, hdW⟩ := hsmooth.contDiffOn le_rfl (by simp)
  obtain ⟨V₀, hsub, hopen, hmem⟩ := mem_nhds_iff.mp hW
  let V := e.target ∩ V₀
  have hv : V ⊆ e.target := inter_subset_left
  have ho : IsOpen V := e.open_target.inter hopen
  have hfv : f a ∈ V := ⟨hfa, hmem⟩
  refine ⟨e.symm '' V, V, e.symm, e.isOpen_image_symm_of_subset_target ho hv,
    ho, ⟨f a, hfv, ?_⟩, hfv, ?_, ?_, ?_, hdW.mono (inter_subset_right.trans hsub)⟩
  · rw [← he]
    exact e.left_inv ha
  · rw [← he]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      simpa only [e.right_inv (hv hy)] using hy
    · apply e.injOn.mono
      exact fun _ ⟨y, hy, hxy⟩ => hxy ▸ e.map_target (hv hy)
    · intro y hy
      exact ⟨e.symm y, mem_image_of_mem _ hy, e.right_inv (hv hy)⟩
  · rw [← he]
    rintro _ ⟨y, hy, rfl⟩
    exact e.left_inv (e.map_target (hv hy))
  · rw [← he]
    exact fun _ hy => e.right_inv (hv hy)

end Inverse

/-- Theorem 9.1, differentiating a locally constant implicit equation. -/
theorem derivative_along_implicit_graph {f : E × F → G} {g : E → F} {a : E}
    {Df : (E × F) →L[ℝ] G} {Dg : E →L[ℝ] F}
    (hf : HasFDerivAt f Df (a, g a)) (hg : HasFDerivAt g Dg a)
    (hz : (fun x => f (x, g x)) =ᶠ[𝓝 a] fun _ => (0 : G)) :
    Df.comp ((ContinuousLinearMap.id ℝ E).prod Dg) = 0 := by
  have hgraph := (hasFDerivAt_id a).prodMk hg
  have hcomp := hf.comp a hgraph
  exact (hcomp.congr_of_eventuallyEq hz.symm).unique (hasFDerivAt_const _ _)

section Implicit

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

/-- Theorem 9.2, the local zero set is a smooth graph with an explicit
derivative. The eventual equivalence gives uniqueness in a neighborhood. -/
theorem implicit_zero_graph {n : ℕ∞ω} {f : E × F → G} {a : E} {b : F}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n f (a, b)) (hz : f (a, b) = 0)
    (hy : (fderiv ℝ f (a, b) ∘L ContinuousLinearMap.inr ℝ E F).IsInvertible) :
    ∃ g : E → F, g a = b ∧
      (∀ᶠ x in 𝓝 a, f (x, g x) = 0) ∧
      (∀ᶠ z in 𝓝 (a, b), f z = 0 ↔ g z.1 = z.2) ∧
      ContDiffAt ℝ n g a ∧
      HasStrictFDerivAt g
        (-(fderiv ℝ f (a, b) ∘L ContinuousLinearMap.inr ℝ E F).inverse ∘L
          (fderiv ℝ f (a, b) ∘L ContinuousLinearMap.inl ℝ E F)) a := by
  refine ⟨hf.implicitFunction hn hy, hf.implicitFunction_apply_self hn hy, ?_, ?_,
    hf.contDiffAt_implicitFunction hn hy, hf.hasStrictFDerivAt_implicitFunction hn hy⟩
  · simpa only [hz] using hf.eventually_apply_implicitFunction hn hy
  · simpa only [hz] using hf.eventually_apply_eq_iff_implicitFunction hn hy

end Implicit

end Munkres.Chapter02
