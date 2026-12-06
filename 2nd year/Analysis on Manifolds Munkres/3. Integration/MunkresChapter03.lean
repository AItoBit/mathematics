module
public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Munkres, Analysis on Manifolds, Chapter 3

Selected results from §§10–15. Statements using tagged Riemann sums are
distinguished from their Bochner-integral counterparts.
-/

@[expose] public section

open Set Filter MeasureTheory BoxIntegral
open scoped Topology BigOperators

namespace Munkres.Chapter03

variable {ι : Type*} [Fintype ι]

/-- Tagged Riemann integration on the nondegenerate box represented by `I`.
Mathlib allows tags on the corresponding closed box. -/
abbrev RiemannIntegral (I : Box ι) (f : (ι → ℝ) → ℝ) (v : ℝ) : Prop :=
  HasIntegral I IntegrationParams.Riemann f BoxAdditiveMap.volume v

abbrev RiemannIntegrable (I : Box ι) (f : (ι → ℝ) → ℝ) : Prop :=
  BoxIntegral.Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume

/-- A Cauchy criterion for the tagged sums, related to §10's Darboux criterion. -/
theorem riemann_cauchy (I : Box ι) (f : (ι → ℝ) → ℝ) :
    RiemannIntegrable I f ↔
      Cauchy ((IntegrationParams.Riemann.toFilteriUnion I ⊤).map
        (integralSum f BoxAdditiveMap.volume)) :=
  integrable_iff_cauchy

/-- Theorem 10.4 for tagged Riemann integration. -/
theorem riemann_constant (I : Box ι) (c : ℝ) :
    RiemannIntegral I (fun _ => c) ((∏ i, (I.upper i - I.lower i)) * c) := by
  simpa only [BoxAdditiveMap.volume_apply, smul_eq_mul] using
    (hasIntegral_const (I := I) (l := IntegrationParams.Riemann)
      (vol := BoxAdditiveMap.volume) c)

/-- The uniqueness of the limit of the tagged sums. -/
theorem riemann_unique {I : Box ι} {f : (ι → ℝ) → ℝ} {v w : ℝ}
    (hv : RiemannIntegral I f v) (hw : RiemannIntegral I f w) : v = w :=
  hv.unique hw

/-- Linearity on a rectangle, with the tagged Riemann definition. -/
theorem riemann_linear {I : Box ι} {f g : (ι → ℝ) → ℝ} {v w : ℝ}
    (hf : RiemannIntegral I f v) (hg : RiemannIntegral I g w) (a b : ℝ) :
    RiemannIntegral I (fun x => a * f x + b * g x) (a * v + b * w) :=
  (hf.smul a).add (hg.smul b)

/-- Additivity of the Riemann integral across a finite box partition. -/
theorem riemann_partition {I : Box ι} {f : (ι → ℝ) → ℝ}
    (hf : RiemannIntegrable I f) {π : Prepartition I} (hp : π.IsPartition) :
    (∑ J ∈ π.boxes, BoxIntegral.integral J IntegrationParams.Riemann f BoxAdditiveMap.volume) =
      BoxIntegral.integral I IntegrationParams.Riemann f BoxAdditiveMap.volume :=
  hf.toBoxAdditive.sum_partition_boxes le_rfl hp

/-- Theorem 11.1(a), a subset of a null set is null. -/
theorem null_subset {s t : Set (ι → ℝ)} (hst : s ⊆ t) (h : volume t = 0) :
    volume s = 0 :=
  measure_mono_null hst h

/-- Theorem 11.1(b), countable unions of null sets are null. -/
theorem null_countable_union (s : ℕ → Set (ι → ℝ)) (hs : ∀ n, volume (s n) = 0) :
    volume (⋃ n, s n) = 0 :=
  measure_iUnion_null_iff.mpr hs

/-- Continuous functions on a closed box are Riemann integrable, with their
Lebesgue integral as the value. The half-open box and closed box agree a.e. -/
theorem continuous_riemann {I : Box ι} {f : (ι → ℝ) → ℝ}
    (hf : ContinuousOn f (Box.Icc I)) :
    RiemannIntegral I f (∫ x in (I : Set (ι → ℝ)), f x) :=
  ContinuousOn.hasBoxIntegral (ι := ι) (E := ℝ) (I := I) (volume : Measure (ι → ℝ)) hf IntegrationParams.Riemann

/-- Sufficiency in Theorem 11.2, with continuity taken relative to the closed box. -/
theorem bounded_ae_relative_continuous_riemann {I : Box ι} {f : (ι → ℝ) → ℝ}
    (hb : ∃ M : ℝ, ∀ x ∈ Box.Icc I, ‖f x‖ ≤ M)
    (hc : ∀ᵐ x ∂(volume.restrict (Box.Icc I)), ContinuousWithinAt f (Box.Icc I) x) :
    RiemannIntegrable I f :=
  integrable_of_bounded_and_ae_continuousWithinAt IntegrationParams.Riemann hb volume hc

/-- The ambient a.e.-continuous version also identifies the value. -/
theorem bounded_ae_continuous_riemann {I : Box ι} {f : (ι → ℝ) → ℝ}
    (hb : ∃ M : ℝ, ∀ x ∈ Box.Icc I, ‖f x‖ ≤ M)
    (hc : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), ContinuousAt f x) :
    RiemannIntegral I f (∫ x in (I : Set (ι → ℝ)), f x) :=
  AEContinuous.hasBoxIntegral (ι := ι) (E := ℝ) (I := I) (volume : Measure (ι → ℝ)) hb hc IntegrationParams.Riemann

/-- Theorem 12.1, evaluation by an antiderivative in Mathlib's interval integral. -/
theorem fundamental_theorem {a b : ℝ} {F f : ℝ → ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hD : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hi : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hD hi

section SetIntegrals

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Bochner set-integral counterpart to the Fubini equality in Theorem 12.2. -/
theorem fubini_set [SFinite μ] [SFinite ν] {s : Set X} {t : Set Y} {f : X × Y → ℝ}
    (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    ∫ z in s ×ˢ t, f z ∂(μ.prod ν) = ∫ x in s, ∫ y in t, f (x, y) ∂ν ∂μ :=
  setIntegral_prod f hf

/-- The zero extension used in §13, expressed using the Bochner integral. -/
theorem integral_zero_extension {s : Set X} (hs : MeasurableSet s) (f : X → ℝ) :
    ∫ x, s.indicator f x ∂μ = ∫ x in s, f x ∂μ :=
  integral_indicator hs

/-- Bochner set-integral linearity corresponding to Theorems 13.3(a) and 15.3(a). -/
theorem set_integral_add {s : Set X} {f g : X → ℝ}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) :
    ∫ x in s, (f x + g x) ∂μ = (∫ x in s, f x ∂μ) + (∫ x in s, g x ∂μ) :=
  integral_add hf hg

/-- Bochner set-integral comparison corresponding to Theorems 13.3(b) and 15.3(b). -/
theorem set_integral_compare {s : Set X} (hs : MeasurableSet s) {f g : X → ℝ}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hle : ∀ x ∈ s, f x ≤ g x) :
    (∫ x in s, f x ∂μ) ≤ ∫ x in s, g x ∂μ :=
  setIntegral_mono_on hf hg hs hle

/-- For an integrable function, integration over a measurable increasing
exhaustion gives the limit in §15. -/
theorem integral_exhaustion {s : ℕ → Set X} {f : X → ℝ}
    (hm : ∀ n, MeasurableSet (s n)) (hmono : Monotone s)
    (hf : IntegrableOn f (⋃ n, s n) μ) :
    Tendsto (fun n => ∫ x in s n, f x ∂μ) atTop (𝓝 (∫ x in ⋃ n, s n, f x ∂μ)) :=
  tendsto_setIntegral_of_monotone hm hmono hf

/-- Bochner form of the bounded absolute-integral criterion in Theorem 15.2.
The a.e. cover eventually contains almost every point. -/
theorem integrable_iff_bounded_exhaustion {s : ℕ → Set X} {f : X → ℝ}
    (hcover : AECover μ atTop s) (hlocal : ∀ n, IntegrableOn f (s n) μ) :
    MeasureTheory.Integrable f μ ↔ ∃ M : ℝ, ∀ n, (∫ x in s n, |f x| ∂μ) ≤ M := by
  constructor
  · intro hf
    refine ⟨∫ x, |f x| ∂μ, fun n => ?_⟩
    exact setIntegral_le_integral (by simpa only [Real.norm_eq_abs] using hf.norm)
      (Eventually.of_forall fun x => abs_nonneg (f x))
  · rintro ⟨M, hM⟩
    exact hcover.integrable_of_integral_norm_bounded M hlocal
      (Eventually.of_forall fun n => by simpa only [Real.norm_eq_abs] using hM n)

end SetIntegrals

section Rectifiable

variable {X : Type*} [TopologicalSpace X]

/-- An indicator is locally constant off the frontier. -/
theorem indicator_continuous_off_frontier {s : Set X} {x : X} (h : x ∉ frontier s) :
    ContinuousAt (s.indicator fun _ => (1 : ℝ)) x := by
  have hx : x ∈ interior s ∪ interior sᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact h
  rcases hx with hx | hx
  · have he : s.indicator (fun _ => (1 : ℝ)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      (eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy =>
        indicator_of_mem (interior_subset hy) _)
    exact continuousAt_const.congr he.symm
  · have he : s.indicator (fun _ => (1 : ℝ)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      (eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy =>
        indicator_of_notMem (interior_subset hy) _)
    exact continuousAt_const.congr he.symm

end Rectifiable

/-- Sufficiency in Theorem 14.1: the indicator of a set with null frontier
is Riemann integrable on any containing box, and on every other box as well. -/
theorem null_frontier_indicator_riemann {s : Set (ι → ℝ)} {I : Box ι}
    (h : volume (frontier s) = 0) :
    RiemannIntegral I (s.indicator fun _ => (1 : ℝ))
      (∫ x in (I : Set (ι → ℝ)), s.indicator (fun _ => (1 : ℝ)) x) := by
  apply bounded_ae_continuous_riemann
  · refine ⟨1, fun x _ => ?_⟩
    by_cases hx : x ∈ s <;> simp [hx]
  · have he : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), x ∉ frontier s := by
      rw [ae_iff]
      simpa using h
    exact he.mono fun _ hx => indicator_continuous_off_frontier hx

end Munkres.Chapter03
