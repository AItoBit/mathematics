module
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Normed.Module.Connected

/-! # Munkres, Analysis on Manifolds, Chapter 8

Closed and exact forms in low degree, and the locally constant functions
entering the degree-zero punctured-space calculation.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ContDiff Interval

namespace Munkres.Chapter08

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A dominated differentiation-under-the-integral rule related to Theorem 39.1. -/
theorem differentiate_interval_integral {F : E → ℝ → ℝ}
    {D : E → ℝ → E →L[ℝ] ℝ} {x : E} {s : Set E} {a b : ℝ}
    {bound : ℝ → ℝ} (hs : s ∈ 𝓝 x)
    (hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (uIoc a b)))
    (hi : IntervalIntegrable (F x) volume a b)
    (hdm : AEStronglyMeasurable (D x) (volume.restrict (uIoc a b)))
    (hb : ∀ᵐ t ∂volume, t ∈ uIoc a b → ∀ y ∈ s, ‖D y t‖ ≤ bound t)
    (hbi : IntervalIntegrable bound volume a b)
    (hd : ∀ᵐ t ∂volume, t ∈ uIoc a b → ∀ y ∈ s,
      HasFDerivAt (fun z => F z t) (D y t) y) :
    HasFDerivAt (fun y => ∫ t in a..b, F y t) (∫ t in a..b, D x t) x :=
  intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le hs hm hi hdm hb hbi hd

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E → E [⋀^Fin k]→L[ℝ] ℝ

/-- A closed form has zero exterior derivative, computed within the domain. -/
def ClosedOn {k : ℕ} (w : Form E k) (s : Set E) : Prop :=
  EqOn (extDerivWithin w s) 0 s

/-- An exact positive-degree form has a smooth primitive on the domain. -/
def ExactOn {k : ℕ} (w : Form E (k + 1)) (s : Set E) : Prop :=
  ∃ η : Form E k, ContDiffOn ℝ (⊤ : ENat) η s ∧ EqOn (extDerivWithin η s) w s

/-- Smooth exact forms on an open set are closed. -/
theorem exact_is_closed {k : ℕ} {w : Form E (k + 1)} {s : Set E}
    (hs : IsOpen s) (hw : ExactOn w s) : ClosedOn w s := by
  obtain ⟨η, hc, he⟩ := hw
  intro x hx
  have h₂ : ContDiffOn ℝ 2 η s := hc.of_le (by simp)
  rw [← extDerivWithin_congr' he hx]
  exact extDerivWithin_extDerivWithin_apply (h₂ x hx) (by simp)
    hs.uniqueDiffOn (subset_closure (by simpa only [hs.interior_eq] using hx)) hx

/-- One-forms as continuous alternating maps on a single slot. -/
noncomputable def oneForm (w : E → E →L[ℝ] ℝ) : Form E 1 :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ 0 (w x)

/-- The exterior derivative of a one-form is the antisymmetric part of its derivative. -/
theorem exterior_oneForm_pair {w : E → E →L[ℝ] ℝ} {x : E}
    (hw : DifferentiableAt ℝ w x) (u v : E) :
    extDeriv (oneForm w) x ![u, v] = fderiv ℝ w x u v - fderiv ℝ w x v u := by
  let L := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have h : DifferentiableAt ℝ (oneForm w) x :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x hw
  rw [extDeriv_apply h, Fin.sum_univ_two]
  have hv : (fun y => oneForm w y ((0 : Fin 2).removeNth ![u, v])) = fun y => w y v := rfl
  have hu : (fun y => oneForm w y ((1 : Fin 2).removeNth ![u, v])) = fun y => w y u := rfl
  rw [hv, hu]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_zsmul,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_eq_add_neg]
  congr 1 <;> rw [fderiv_clm_apply hw (differentiableAt_const _)] <;> simp

/-- Closedness of a differentiable one-form implies symmetry of its derivative. -/
theorem oneForm_closed_symmetry {w : E → E →L[ℝ] ℝ} {s : Set E}
    (hs : IsOpen s) (hw : DifferentiableOn ℝ w s) (hc : ClosedOn (oneForm w) s) :
    ∀ x ∈ s, ∀ u v, fderiv ℝ w x u v = fderiv ℝ w x v u := by
  intro x hx u v
  have hz := hc hx
  have he : extDeriv (oneForm w) x = 0 := by
    change extDerivWithin (oneForm w) s x = 0 at hz
    rw [← hz, extDerivWithin, extDeriv, fderivWithin_of_mem_nhds (hs.mem_nhds hx)]
  have hpair := exterior_oneForm_pair (hw.differentiableAt (hs.mem_nhds hx)) u v
  rw [he] at hpair
  exact sub_eq_zero.mp hpair.symm

/-- The one-form case of Theorem 39.3 on an open star-convex domain.
One primitive is obtained by integrating along the segments from the center. -/
theorem star_convex_primitive [CompleteSpace E] {s : Set E} {a : E}
    (_ha : a ∈ s) (hs : StarConvex ℝ a s) (ho : IsOpen s) {w : E → E →L[ℝ] ℝ}
    (hw : DifferentiableOn ℝ w s)
    (hSymm : ∀ x ∈ s, ∀ u v, fderiv ℝ w x u v = fderiv ℝ w x v u) :
    ∃ f : E → ℝ, ∀ x ∈ s, HasFDerivAt f (w x) x := by
  refine ⟨fun b => curveIntegral w (Path.segment a b), ?_⟩
  intro b hb
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho b hb
  let K := convexHull ℝ (insert a (Metric.ball b r))
  have hk : K ⊆ s := by
    change convexHull ℝ (insert a (Metric.ball b r)) ⊆ s
    rw [convexHull_insert ⟨b, Metric.mem_ball_self hr⟩,
      (convex_ball b r).convexHull_eq, convexJoin_singleton_left]
    exact iUnion₂_subset fun y hy => hs.segment_subset (hball hy)
  have hka : a ∈ K := subset_convexHull ℝ _ (mem_insert _ _)
  have hKb : K ∈ 𝓝 b := Filter.mem_of_superset (Metric.ball_mem_nhds b hr) fun y hy =>
    subset_convexHull ℝ _ (mem_insert_of_mem _ hy)
  have hd (x : E) (hx : x ∈ K) : HasFDerivWithinAt w (fderiv ℝ w x) K x :=
    (hw.differentiableAt (ho.mem_nhds (hk hx))).hasFDerivAt.hasFDerivWithinAt
  exact ((convex_convexHull ℝ _).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    hd (fun x hx u _ v _ => hSymm x (hk hx) u v) hka (mem_of_mem_nhds hKb)).hasFDerivAt hKb

/-- Closed differentiable one-forms have a scalar primitive on an open star-convex set. -/
theorem poincare_one [CompleteSpace E] {s : Set E} {a : E}
    (_ha : a ∈ s) (hs : StarConvex ℝ a s) (ho : IsOpen s) {w : E → E →L[ℝ] ℝ}
    (hw : DifferentiableOn ℝ w s) (hc : ClosedOn (oneForm w) s) :
    ∃ f : E → ℝ, ∀ x ∈ s, HasFDerivAt f (w x) x :=
  star_convex_primitive _ha hs ho hw (oneForm_closed_symmetry ho hw hc)

/-- The smooth degree-one Poincaré lemma in terms of `ExactOn`. -/
theorem poincare_one_exact [CompleteSpace E] {s : Set E} {a : E}
    (ha : a ∈ s) (hs : StarConvex ℝ a s) (ho : IsOpen s) {w : E → E →L[ℝ] ℝ}
    (hw : ContDiffOn ℝ (⊤ : ENat) w s) (hc : ClosedOn (oneForm w) s) :
    ExactOn (oneForm w) s := by
  obtain ⟨f, hf⟩ := poincare_one ha hs ho (hw.differentiableOn (by simp)) hc
  have hSmooth : ContDiffOn ℝ (⊤ : ENat) f s := by
    apply (contDiffOn_infty_iff_fderiv_of_isOpen ho).mpr
    exact ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt,
      hw.congr (fun x hx => (hf x hx).fderiv)⟩
  let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv
  refine ⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f x),
    L.toContinuousLinearMap.contDiff.comp_contDiffOn hSmooth, ?_⟩
  intro x hx
  rw [extDerivWithin_constOfIsEmpty f (ho.uniqueDiffOn x hx),
    (hf x hx).hasFDerivWithinAt.fderivWithin (ho.uniqueDiffOn x hx)]
  rfl

/-- The scalar-primitive uniqueness part of Theorem 39.4. -/
theorem primitives_differ_by_constant {s : Set E} (ho : IsOpen s) (hc : IsPreconnected s)
    {f g : E → ℝ} {w : E → E →L[ℝ] ℝ}
    (hf : ∀ x ∈ s, HasFDerivAt f (w x) x) (hg : ∀ x ∈ s, HasFDerivAt g (w x) x) :
    ∃ c : ℝ, EqOn f (fun x => g x + c) s :=
  ho.exists_eq_add_of_fderiv_eq hc
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).fderiv.trans (hg x hx).fderiv.symm)

/-- The degree-zero case on connected open sets, with the book's reduced convention. -/
theorem zero_derivative_constant {s : Set E} (ho : IsOpen s) (hc : IsPreconnected s)
    {f : E → ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (0 : E →L[ℝ] ℝ) x) : ∃ c : ℝ, EqOn f (fun _ => c) s := by
  obtain ⟨c, h⟩ := primitives_differ_by_constant ho hc hf
    (g := fun _ => 0) (fun x _ => hasFDerivAt_const (0 : ℝ) x)
  exact ⟨c, fun x hx => by simpa using h hx⟩

/-- In dimension greater than one, a puncture does not create a degree-zero class. -/
theorem punctured_zero_derivative_constant (hr : 1 < Module.rank ℝ E) (a : E)
    {f : E → ℝ} (hf : ∀ x ∈ ({a}ᶜ : Set E), HasFDerivAt f (0 : E →L[ℝ] ℝ) x) :
    ∃ c : ℝ, EqOn f (fun _ => c) ({a}ᶜ : Set E) :=
  zero_derivative_constant isOpen_compl_singleton
    (isPathConnected_compl_singleton_of_one_lt_rank hr a).isConnected.isPreconnected hf

/-- A punctured real line instead admits separate constants on each component. -/
theorem punctured_line_zero_derivative {f : ℝ → ℝ}
    (hf : ∀ x ≠ 0, HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) x) :
    ∃ cNeg cPos : ℝ, EqOn f (fun _ => cNeg) (Iio 0) ∧ EqOn f (fun _ => cPos) (Ioi 0) := by
  obtain ⟨a, ha⟩ := zero_derivative_constant isOpen_Iio
    (convex_Iio (0 : ℝ)).isPreconnected (fun x hx => hf x (ne_of_lt hx))
  obtain ⟨b, hb⟩ := zero_derivative_constant isOpen_Ioi
    (convex_Ioi (0 : ℝ)).isPreconnected (fun x hx => hf x (ne_of_gt hx))
  exact ⟨a, b, ha, hb⟩

/-- A representative of the nonconstant reduced degree-zero class on the punctured line. -/
noncomputable def jump (x : ℝ) : ℝ := if 0 < x then 1 else 0

theorem jump_derivative_zero {x : ℝ} (hx : x ≠ 0) :
    HasFDerivAt jump (0 : ℝ →L[ℝ] ℝ) x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · apply (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
    exact eventually_of_mem (isOpen_Iio.mem_nhds hn) fun y hy =>
      ite_eq_right (not_lt_of_ge (le_of_lt (show y < 0 from hy)))
  · apply (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
    exact eventually_of_mem (isOpen_Ioi.mem_nhds hp) fun y hy => ite_eq_left hy

/-- Modulo constants, a closed zero-form on the punctured real line has a
unique coefficient of the jump representative (the n = 1 degree-zero case). -/
theorem punctured_line_jump_class {f : ℝ → ℝ}
    (hf : ∀ x ≠ 0, HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) x) :
    ∃! c : ℝ, ∃ b : ℝ, ∀ x ≠ 0, f x = b + c * jump x := by
  obtain ⟨lo, hi, hLo, hHi⟩ := punctured_line_zero_derivative hf
  refine ⟨hi - lo, ⟨lo, ?_⟩, ?_⟩
  · intro x hx
    rcases lt_or_gt_of_ne hx with hn | hp
    · rw [hLo hn, jump, ite_eq_right (not_lt_of_ge hn.le), mul_zero, add_zero]
    · rw [hHi hp, jump, ite_eq_left hp, mul_one]
      ring
  · rintro c ⟨b, hb⟩
    have h₁ := hb (-1) (by norm_num)
    have h₂ := hb 1 (by norm_num)
    rw [hLo (show (-1 : ℝ) ∈ Iio 0 by norm_num)] at h₁
    rw [hHi (show (1 : ℝ) ∈ Ioi 0 by norm_num)] at h₂
    norm_num [jump] at h₁ h₂
    linarith

end Munkres.Chapter08
