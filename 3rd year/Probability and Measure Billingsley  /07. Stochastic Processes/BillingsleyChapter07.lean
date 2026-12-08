import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Process.Indistinguishable

/-! Selected results from Chapter 7 of Billingsley's *Probability and Measure*. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Billingsley.Chapter07

section Extension

variable {T : Type*} {laws : ∀ I : Finset T, Measure (I → ℝ)}

/-- Theorems 36.1 and 36.2, using finite sets rather than ordered lists of times. -/
theorem kolmogorov_existence [∀ I, IsProbabilityMeasure (laws I)]
    (h : IsProjectiveMeasureFamily (α := fun _ : T ↦ ℝ) laws) :
    ∃ P : Measure (T → ℝ), IsProbabilityMeasure P ∧ IsProjectiveLimit (α := fun _ : T ↦ ℝ) P laws :=
  ⟨projectiveLimit laws h, inferInstance, isProjectiveLimit_projectiveLimit h⟩

theorem kolmogorov_uniqueness [∀ I, IsFiniteMeasure (laws I)]
    {P Q : Measure (T → ℝ)} (hP : IsProjectiveLimit (α := fun _ : T ↦ ℝ) P laws)
    (hQ : IsProjectiveLimit (α := fun _ : T ↦ ℝ) Q laws) : P = Q :=
  hP.unique hQ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : T → Ω → ℝ}

theorem process_laws_consistent (hX : ∀ t, AEMeasurable (X t) P) :
    IsProjectiveMeasureFamily (fun I : Finset T ↦ P.map (fun ω ↦ I.restrict (X · ω))) :=
  isProjectiveMeasureFamily_map_restrict hX

theorem process_law_iff_finite_laws [IsFiniteMeasure P]
    (hX : AEMeasurable (fun ω ↦ (X · ω)) P)
    (hY : AEMeasurable (fun ω ↦ (Y · ω)) P) :
    P.map (fun ω ↦ (X · ω)) = P.map (fun ω ↦ (Y · ω)) ↔
      ∀ I : Finset T, P.map (fun ω ↦ I.restrict (X · ω)) =
        P.map (fun ω ↦ I.restrict (Y · ω)) :=
  map_eq_iff_forall_finset_map_restrict_eq hX hY

theorem same_law_of_finite_laws [IsFiniteMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {Z : T → Ω' → ℝ}
    (hX : AEMeasurable (fun ω ↦ (X · ω)) P) (hZ : AEMeasurable (fun ω ↦ (Z · ω)) Q)
    (h : ∀ I : Finset T, P.map (fun ω ↦ I.restrict (X · ω)) =
      Q.map (fun ω ↦ I.restrict (Z · ω))) :
    IdentDistrib (fun ω ↦ (X · ω)) (fun ω ↦ (Z · ω)) P Q := by
  have hlim := isProjectiveLimit_map hZ
  simp_rw [← h] at hlim
  exact ⟨hX, hZ, (isProjectiveLimit_map hX).unique hlim⟩

theorem modification_same_law [IsFiniteMeasure P]
    (hX : AEMeasurable (fun ω ↦ (X · ω)) P)
    (hY : AEMeasurable (fun ω ↦ (Y · ω)) P)
    (h : ∀ t, X t =ᵐ[P] Y t) :
    P.map (fun ω ↦ (X · ω)) = P.map (fun ω ↦ (Y · ω)) :=
  map_eq_of_forall_ae_eq hX hY h

/-- A measurable path-space event depends on at most countably many coordinates. -/
theorem measurable_event_countable_coordinates {A : Set (T → ℝ)} (hA : MeasurableSet A) :
    ∃ D : Set T, D.Countable ∧
      ∀ f g : T → ℝ, EqOn f g D → (f ∈ A ↔ g ∈ A) := by
  rw [← generateFrom_measurableCylinders (α := fun _ : T ↦ ℝ)] at hA
  refine MeasurableSpace.generateFrom_induction _
    (fun A _ ↦ ∃ D : Set T, D.Countable ∧
      ∀ f g : T → ℝ, EqOn f g D → (f ∈ A ↔ g ∈ A)) ?_ ?_ ?_ ?_ A hA
  · intro A h _
    obtain ⟨I, U, _, rfl⟩ := (mem_measurableCylinders A).mp h
    refine ⟨I, I.countable_toSet, fun f g he ↦ ?_⟩
    have hrestrict : I.restrict f = I.restrict g := funext fun i ↦ he i.property
    change I.restrict f ∈ U ↔ I.restrict g ∈ U
    rw [hrestrict]
  · exact ⟨∅, countable_empty, fun _ _ _ ↦ Iff.rfl⟩
  · intro A _ ih
    obtain ⟨D, hc, he⟩ := ih
    exact ⟨D, hc, fun f g h ↦ not_congr (he f g h)⟩
  · intro A _ ih
    choose D hc he using ih
    refine ⟨⋃ n, D n, countable_iUnion hc, fun f g h ↦ ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun n ↦ he n f g (h.mono (subset_iUnion D n))

open MeasurableSpace in
/-- Theorem 36.3(ii): each process-generated event is measurable using a countable trace. -/
theorem event_uses_countably_many_coordinates {T Ω : Type*} (X : T → Ω → ℝ)
    {A : Set Ω} (hA : MeasurableSet[⨆ t : T, (borel ℝ).comap (X t)] A) :
    ∃ D : Set T, D.Countable ∧ MeasurableSet[⨆ t : D, (borel ℝ).comap (X t)] A := by
  classical
  have hmono (D E : Set T) (h : D ⊆ E) :
      (⨆ t : D, (borel ℝ).comap (X t)) ≤ ⨆ t : E, (borel ℝ).comap (X t) := by
    refine iSup_le fun t ↦ ?_
    exact le_iSup (fun x : E ↦ (borel ℝ).comap (X x)) ⟨t, h t.2⟩
  rw [measurableSet_iSup] at hA
  induction hA with
  | basic B hB =>
    obtain ⟨t, ht⟩ := hB
    refine ⟨{t}, countable_singleton t, ?_⟩
    exact le_iSup (fun x : ({t} : Set T) ↦ (borel ℝ).comap (X x)) ⟨t, by simp⟩ B ht
  | empty =>
    exact ⟨∅, countable_empty, measurableSet_empty _⟩
  | compl B _ ih =>
    obtain ⟨D, hc, hd⟩ := ih
    exact ⟨D, hc, hd.compl⟩
  | iUnion B _ ih =>
    choose D hc hd using ih
    exact ⟨⋃ n, D n, countable_iUnion hc, .iUnion fun n ↦
      hmono (D n) _ (subset_iUnion D n) (B n) (hd n)⟩

open MeasurableSpace in
theorem generated_event_respects_coordinate_equality {T Ω : Type*} (X : T → Ω → ℝ)
    {A : Set Ω} (hA : MeasurableSet[⨆ t : T, (borel ℝ).comap (X t)] A)
    {ω ω' : Ω} (h : ∀ t, X t ω = X t ω') : ω ∈ A ↔ ω' ∈ A := by
  rw [measurableSet_iSup] at hA
  induction hA with
  | basic B hB =>
    obtain ⟨t, ht⟩ := hB
    obtain ⟨V, _, rfl⟩ := ht
    simp only [Set.mem_preimage, h t]
  | empty => rfl
  | compl _ _ ih => exact not_congr ih
  | iUnion _ _ ih => simpa only [mem_iUnion] using exists_congr ih

/-- Continuous real paths form a nonmeasurable set in the cylinder σ-algebra. -/
theorem continuous_paths_not_cylinder_measurable :
    ¬ MeasurableSet {f : ℝ → ℝ | Continuous f} := by
  classical
  intro h
  obtain ⟨D, hc, he⟩ := measurable_event_countable_coordinates h
  have hnot : D ≠ univ := fun hD ↦ (not_countable_univ (α := ℝ)) (hD ▸ hc)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ D := by
    by_contra! hall
    exact hnot (eq_univ_of_forall hall)
  let spike : ℝ → ℝ := fun t ↦ if t = x then 1 else 0
  have hagree : EqOn (fun _ ↦ 0) spike D := by
    intro t ht
    have ht' : t ≠ x := fun e ↦ hx (e ▸ ht)
    simp [spike, ht']
  have hcont : Continuous spike := (he _ _ hagree).mp (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  have heq : spike = fun _ ↦ 0 :=
    Continuous.ext_on (dense_compl_singleton x) hcont continuous_const (by
      intro t ht
      have ht' : t ≠ x := ht
      simp [spike, ht'])
  have := congrFun heq x
  simp [spike] at this

end Extension

/-- The ergodic factor principle underlying Theorem 36.4. -/
theorem ergodic_factor {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {f : Ω → Ω} {g : Ω' → Ω'} {F : Ω → Ω'}
    (hF : MeasurePreserving F P Q) (hf : Ergodic f P) (hg : Measurable g)
    (hcomm : Semiconj F f g) : Ergodic g Q :=
  hF.ergodic_of_ergodic_semiconj hf hg hcomm

section Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The canonical coordinate process realizes the Gaussian finite-dimensional laws. -/
theorem pre_brownian_exists :
    ∃ W : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure W ∧
      IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) W := by
  let h := BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  exact ⟨projectiveLimit _ h, inferInstance,
    ⟨fun I ↦ ⟨by fun_prop, isProjectiveLimit_projectiveLimit h I⟩⟩⟩

theorem brownian_from_marginals_and_increments
    (hlaw : ∀ t, HasLaw (B t) (gaussianReal 0 t) P)
    (hincr : HasIndepIncrements B P) (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    IsBrownianReal B P :=
  ⟨hincr.isPreBrownianReal_of_hasLaw hlaw, hcont⟩

theorem brownian_starts_at_zero (h : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, B 0 ω = 0 :=
  h.eval_zero_ae_eq_zero

theorem brownian_marginal (h : IsPreBrownianReal B P) (t : ℝ≥0) :
    HasLaw (B t) (gaussianReal 0 t) P :=
  h.hasLaw_eval t

theorem brownian_increment (h : IsPreBrownianReal B P) (s t : ℝ≥0) :
    HasLaw (B t - B s) (gaussianReal 0 (nnDist (t : ℝ) (s : ℝ))) P :=
  h.hasLaw_sub t s

theorem brownian_independent_increments (h : IsPreBrownianReal B P) :
    HasIndepIncrements B P :=
  h.hasIndepIncrements

theorem brownian_covariance (h : IsPreBrownianReal B P) (s t : ℝ≥0) :
    cov[B s, B t; P] = min s t :=
  h.covariance_eval s t

theorem brownian_symmetry (h : IsBrownianReal B P) : IsBrownianReal (-B) P :=
  h.neg

theorem brownian_scaling (h : IsBrownianReal B P) {c : ℝ≥0} (hc : 0 < c) :
    IsBrownianReal (fun t ω ↦ (Real.sqrt c)⁻¹ * B (c * t) ω) P :=
  h.smul hc.ne'

theorem brownian_deterministic_restart (h : IsBrownianReal B P) (s : ℝ≥0) :
    IsBrownianReal (fun t ω ↦ B (s + t) ω - B s ω) P ∧
      IndepFun (fun ω t ↦ B (s + t) ω - B s ω)
        (fun ω (t : Iic s) ↦ B t ω) P :=
  ⟨h.shift s, h.toIsPreBrownianReal.indepFun_shift s⟩

theorem pre_brownian_time_inversion (h : IsPreBrownianReal B P) :
    IsPreBrownianReal (fun t ω ↦ t * B (1 / t) ω) P :=
  h.inv

/-- Theorem 37.2 for a continuous version with measurable coordinate maps. -/
theorem continuous_process_jointly_measurable
    (hcont : ∀ ω, Continuous (B · ω)) (hB : ∀ t, Measurable (B t)) :
    Measurable (uncurry B) :=
  measurable_uncurry_of_continuous_of_measurable hcont hB

end Brownian

section Paths

variable {T Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X Y : T → Ω → ℝ}

/-- Continuous modifications agree simultaneously at every time when there is a countable dense trace. -/
theorem continuous_modifications_indistinguishable [TopologicalSpace T] {D : Set T} (hc : D.Countable) (hd : Dense D)
    (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hY : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (h : ∀ t ∈ D, X t =ᵐ[P] Y t) : Indistinguishable P X Y := by
  have := hc.to_subtype
  have ht : ∀ᵐ ω ∂P, ∀ t : D, X t ω = Y t ω :=
    ae_all_iff.mpr (fun t ↦ h t t.2)
  filter_upwards [hX, hY, ht] with ω hxc hyc hw t
  have hs : IsClosed {s | X s ω = Y s ω} := isClosed_eq hxc hyc
  have hsub : D ⊆ {s | X s ω = Y s ω} := fun s hD ↦ hw ⟨s, hD⟩
  have hall := closure_minimal hsub hs
  exact hall (hd t)

/-- The measurable-envelope step of Theorem 38.2. The event and its envelope are sets of paths. -/
theorem transfer_path_property {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {Y : T → Ω' → ℝ} {A C S : Set (T → ℝ)}
    (hC : MeasurableSet C) (henv : A ⊆ C) (hrecover : C ∩ S ⊆ A)
    (hlaw : IdentDistrib (fun ω ↦ (X · ω)) (fun ω ↦ (Y · ω)) P Q)
    (hX : ∀ᵐ ω ∂P, (X · ω) ∈ A) (hY : ∀ᵐ ω ∂Q, (Y · ω) ∈ S) :
    ∀ᵐ ω ∂Q, (Y · ω) ∈ A := by
  have hp : ∀ᵐ ω ∂P, (X · ω) ∈ C := hX.mono fun _ hx ↦ henv hx
  have hq : ∀ᵐ ω ∂Q, (Y · ω) ∈ C := by
    rw [ae_iff] at hp ⊢
    have hm := congrArg (fun μ : Measure (T → ℝ) ↦ μ Cᶜ) hlaw.map_eq
    rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable_fst hC.compl,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable_snd hC.compl] at hm
    exact hm.symm.trans hp
  filter_upwards [hq, hY] with ω hc hs
  exact hrecover ⟨hc, hs⟩

end Paths

end Billingsley.Chapter07
