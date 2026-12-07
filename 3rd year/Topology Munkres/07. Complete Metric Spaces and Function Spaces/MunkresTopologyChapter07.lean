import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli

/-! Munkres, *Topology*, Chapter 7, §§43–47. -/

open Set Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction UniformConvergence

namespace MunkresTopology.Chapter07

section Completeness

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem metric_cauchy {u : ℕ → X} :
    CauchySeq u ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε :=
  Metric.cauchySeq_iff

theorem complete_iff_cauchy_sequences_converge :
    CompleteSpace X ↔ ∀ u : ℕ → X, CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x) :=
  ⟨fun _ _ h ↦ cauchySeq_tendsto_of_complete h, Metric.complete_of_cauchySeq_tendsto⟩

theorem euclidean_complete (n : ℕ) : CompleteSpace (EuclideanSpace ℝ (Fin n)) :=
  inferInstance

theorem maximum_metric_complete (n : ℕ) : CompleteSpace (Fin n → ℝ) :=
  inferInstance

theorem closed_subspace_complete [CompleteSpace X] {A : Set X} (hA : IsClosed A) :
    CompleteSpace A :=
  hA.completeSpace_coe

theorem countable_product_completely_metrizable {ι : Type*} [Countable ι] {Z : ι → Type*}
    [∀ i : ι, TopologicalSpace (Z i)] [∀ i : ι, IsCompletelyMetrizableSpace (Z i)] :
    IsCompletelyMetrizableSpace (∀ i, Z i) :=
  inferInstance

theorem completion_dense_isometry :
    CompleteSpace (UniformSpace.Completion X) ∧
      Isometry ((↑) : X → UniformSpace.Completion X) ∧
      DenseRange ((↑) : X → UniformSpace.Completion X) :=
  ⟨inferInstance, UniformSpace.Completion.coe_isometry, UniformSpace.Completion.denseRange_coe⟩

theorem completion_extends_uniformly_continuous [CompleteSpace Y] {f : X → Y}
    (hf : UniformContinuous f) :
    ∃! g : UniformSpace.Completion X → Y, UniformContinuous g ∧
      ∀ x : X, g x = f x := by
  refine ⟨UniformSpace.Completion.extension f,
    ⟨UniformSpace.Completion.uniformContinuous_extension, UniformSpace.Completion.extension_coe hf⟩, ?_⟩
  intro g hg
  apply hg.1.continuous.ext_on UniformSpace.Completion.denseRange_coe
    UniformSpace.Completion.uniformContinuous_extension.continuous
  rintro _ ⟨x, rfl⟩
  exact (hg.2 x).trans (UniformSpace.Completion.extension_coe hf x).symm

theorem compact_iff_complete_totally_bounded {A : Set X} :
    IsCompact A ↔ TotallyBounded A ∧ IsComplete A :=
  isCompact_iff_totallyBounded_isComplete

theorem totally_bounded_iff_finite_ball_covers {A : Set X} :
    TotallyBounded A ↔ ∀ ε > 0, ∃ T : Set X, T.Finite ∧ A ⊆ ⋃ x ∈ T, Metric.ball x ε :=
  Metric.totallyBounded_iff

theorem compact_iff_sequentially_compact {A : Set X} : IsCompact A ↔ IsSeqCompact A :=
  isCompact_iff_isSeqCompact

end Completeness

section Peano

/-- A space-filling curve from the closed unit interval onto the unit square. -/
theorem peano_curve : ∃ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
    Continuous f ∧ Function.Surjective f := by
  let I := Set.Icc (0 : ℝ) 1
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : Nonempty I := ⟨⟨0, by simp [I]⟩⟩
  obtain ⟨p, hp, hps⟩ := exists_nat_bool_continuous_surjective_of_compact (I × I)
  let q : cantorSet → I × I := p ∘ cantorSetHomeomorphNatToBool
  have hq : Continuous q := hp.comp cantorSetHomeomorphNatToBool.continuous
  have hqs : Function.Surjective q := hps.comp cantorSetHomeomorphNatToBool.surjective
  let q₁ : C(cantorSet, ℝ) := ⟨fun x ↦ (q x).1, continuous_subtypeVal.comp hq.fst⟩
  let q₂ : C(cantorSet, ℝ) := ⟨fun x ↦ (q x).2, continuous_subtypeVal.comp hq.snd⟩
  have hI : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨g₁, hg₁, he₁⟩ := q₁.exists_restrict_eq_forall_mem_of_closed
    (fun x ↦ (q x).1.property) hI isClosed_cantorSet
  obtain ⟨g₂, hg₂, he₂⟩ := q₂.exists_restrict_eq_forall_mem_of_closed
    (fun x ↦ (q x).2.property) hI isClosed_cantorSet
  refine ⟨fun x ↦ (⟨g₁ x, hg₁ x⟩, ⟨g₂ x, hg₂ x⟩),
    ((g₁.continuous.comp continuous_subtypeVal).subtype_mk _).prodMk
      ((g₂.continuous.comp continuous_subtypeVal).subtype_mk _), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hqs y
  refine ⟨⟨x, cantorSet_subset_unitInterval x.property⟩, Prod.ext ?_ ?_⟩
  · exact Subtype.ext ((DFunLike.congr_fun he₁ x).trans (congrArg (fun z : I × I ↦ (z.1 : ℝ)) hx))
  · exact Subtype.ext ((DFunLike.congr_fun he₂ x).trans (congrArg (fun z : I × I ↦ (z.2 : ℝ)) hx))

end Peano

section FunctionSpaces

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
variable {Y : Type*} [MetricSpace Y]

omit [TopologicalSpace X] in
theorem uniform_function_space_complete [CompleteSpace Y] :
    CompleteSpace (X →ᵤ Y) :=
  inferInstance

theorem continuous_functions_closed_in_uniform_topology :
    IsClosed {f : X →ᵤ Y | Continuous (UniformFun.toFun f)} :=
  UniformFun.isClosed_setOfPred_continuous X

omit [TopologicalSpace X] in
theorem bounded_functions_closed_in_uniform_topology :
    IsClosed {f : X →ᵤ Y | Bornology.IsBounded (range (UniformFun.toFun f))} := by
  refine isClosed_iff_forall_filter.mpr fun f l _ hl ht ↦ ?_
  rw [← tendsto_id', UniformFun.tendsto_iff_tendstoUniformly] at ht
  have hu := (Metric.tendstoUniformly_iff.mp ht) 1 zero_lt_one
  have hb : ∀ᶠ g : X →ᵤ Y in l, Bornology.IsBounded (range (UniformFun.toFun g)) :=
    le_principal_iff.mp hl
  obtain ⟨g, hg, hdist⟩ := (hb.and hu).exists
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp hg
  refine Metric.isBounded_range_iff.mpr ⟨C + 2, fun x y ↦ ?_⟩
  have h₁ := dist_triangle (UniformFun.toFun f x) (UniformFun.toFun g x) (UniformFun.toFun f y)
  have h₂ := dist_triangle (UniformFun.toFun g x) (UniformFun.toFun g y) (UniformFun.toFun f y)
  have hx : dist (UniformFun.toFun f x) (UniformFun.toFun g x) < 1 := hdist x
  have hy : dist (UniformFun.toFun f y) (UniformFun.toFun g y) < 1 := hdist y
  rw [dist_comm (UniformFun.toFun f y)] at hy
  linarith [hC x y]

omit [TopologicalSpace X] in
theorem bounded_functions_complete_in_uniform_topology [CompleteSpace Y] :
    CompleteSpace {f : X →ᵤ Y | Bornology.IsBounded (range (UniformFun.toFun f))} :=
  bounded_functions_closed_in_uniform_topology.completeSpace_coe

theorem bounded_continuous_function_space_complete [CompleteSpace Y] :
    CompleteSpace (X →ᵇ Y) :=
  inferInstance

theorem uniform_limit_continuous {ι : Type*} {l : Filter ι} [NeBot l]
    {F : ι → X → Y} {f : X → Y} (h : TendstoUniformly F f l)
    (hc : ∀ᶠ i in l, Continuous (F i)) : Continuous f :=
  h.continuous hc.frequently

omit [TopologicalSpace X] in
theorem pointwise_convergence_iff {ι : Type*} {l : Filter ι} {F : ι → X → Y} {f : X → Y} :
    Tendsto F l (𝓝 f) ↔ ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (f x)) :=
  tendsto_pi_nhds

theorem uniform_implies_compact_convergence {ι : Type*} {l : Filter ι} {F : ι → X → Y}
    {f : X → Y} (h : TendstoUniformly F f l) :
    Tendsto (fun i ↦ UniformOnFun.ofFun {K : Set X | IsCompact K} (F i)) l
      (𝓝 (UniformOnFun.ofFun {K : Set X | IsCompact K} f)) :=
  UniformOnFun.tendsto_iff_tendstoUniformlyOn.mpr (fun _ _ ↦ h.tendstoUniformlyOn)

theorem compact_convergence_implies_pointwise {ι : Type*} {l : Filter ι} {F : ι → X → Y}
    {f : X → Y}
    (h : Tendsto (fun i ↦ UniformOnFun.ofFun {K : Set X | IsCompact K} (F i)) l
      (𝓝 (UniformOnFun.ofFun {K : Set X | IsCompact K} f))) :
    Tendsto F l (𝓝 f) :=
  tendsto_pi_nhds.mpr fun x ↦
    (UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp h {x} isCompact_singleton).tendsto_at
      (mem_singleton x)

theorem compactly_generated_continuity [CompactlyCoherentSpace X] {f : X → Y}
    (h : ∀ K : Set X, IsCompact K → ContinuousOn f K) : Continuous f := by
  apply CompactlyCoherentSpace.isCoherentWith.continuous_iff.mpr
  exact h

theorem compact_open_subbasic {K : Set X} {U : Set Y}
    (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen {f : C(X, Y) | MapsTo f K U} :=
  ContinuousMap.isOpen_setOfPred_mapsTo hK hU

theorem compact_open_convergence {ι : Type*} {l : Filter ι} {F : ι → C(X, Y)} {f : C(X, Y)} :
    Tendsto F l (𝓝 f) ↔
      ∀ K : Set X, IsCompact K → TendstoUniformlyOn (fun i x ↦ F i x) f l K :=
  ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn

theorem compact_open_convergence_on_compact [CompactSpace X]
    {ι : Type*} {l : Filter ι} {F : ι → C(X, Y)} {f : C(X, Y)} :
    Tendsto F l (𝓝 f) ↔ TendstoUniformly (fun i x ↦ F i x) f l :=
  ContinuousMap.tendsto_iff_tendstoUniformly

theorem compact_open_complete [CompactlyCoherentSpace X] [CompleteSpace Y] :
    CompleteSpace C(X, Y) :=
  inferInstance

theorem compact_open_evaluation [LocallyCompactSpace X] :
    Continuous (fun p : C(X, Y) × X ↦ p.1 p.2) :=
  continuous_eval

theorem compact_open_exponential_law [LocallyCompactSpace X] (F : T → C(X, Y)) :
    Continuous F ↔ Continuous (fun p : T × X ↦ F p.1 p.2) :=
  ⟨fun h ↦ continuous_eval.comp (h.comp continuous_fst |>.prodMk continuous_snd),
    ContinuousMap.continuous_of_continuous_uncurry F⟩

theorem ascoli_compact_of_pointwise_compact (A : Set C(X, Y))
    (hp : IsCompact (ContinuousMap.toFun '' A)) (he : Equicontinuous (fun f : A ↦ (f.val : X → Y))) :
    IsCompact A :=
  ArzelaAscoli.isCompact_of_equicontinuous A hp he

theorem ascoli_compact_closure (A : Set C(X, Y))
    (he : Equicontinuous (fun f : A ↦ (f.val : X → Y)))
    (hp : ∀ x, IsCompact (closure ((fun f : C(X, Y) ↦ f x) '' A))) :
    IsCompact (closure A) := by
  let S := closure (ContinuousMap.toFun '' A)
  have hS : S.Equicontinuous := by
    have h : (ContinuousMap.toFun '' A).Equicontinuous := by
      have hh := equicontinuous_iff_range.mp he
      rwa [show range (fun f : A ↦ (f.val : X → Y)) = ContinuousMap.toFun '' A by
        ext f
        constructor
        · rintro ⟨g, rfl⟩
          exact ⟨g.val, g.property, rfl⟩
        · rintro ⟨g, hg, rfl⟩
          exact ⟨⟨g, hg⟩, rfl⟩] at hh
    exact h.closure' continuous_id
  have hSc : IsCompact S := by
    apply (isCompact_univ_pi hp).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_set_pi fun _ _ ↦ isClosed_closure)
    rintro _ ⟨f, hf, rfl⟩ x _
    exact subset_closure ⟨f, hf, rfl⟩
  let B : Set C(X, Y) := ContinuousMap.toFun ⁻¹' S
  have hBi : ContinuousMap.toFun '' B = S := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    intro f hf
    exact ⟨⟨f, hS.continuous ⟨f, hf⟩⟩, hf, rfl⟩
  have hBe : Equicontinuous (fun f : B ↦ (f.val : X → Y)) :=
    hS.comp (fun f : B ↦ (⟨f.val, f.property⟩ : S))
  have hBc := ascoli_compact_of_pointwise_compact B (hBi ▸ hSc) hBe
  exact hBc.of_isClosed_subset isClosed_closure
    (closure_minimal (fun f hf ↦ subset_closure ⟨f, hf, rfl⟩) hBc.isClosed)

theorem ascoli_pointwise_compact_necessary {A : Set C(X, Y)} (hA : IsCompact (closure A))
    (x : X) : IsCompact (closure ((fun f : C(X, Y) ↦ f x) '' A)) := by
  have hc := hA.image (continuous_eval_const x)
  exact hc.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) hc.isClosed)

private theorem equicontinuous_of_compact_family {A : Set C(X, Y)} (hA : IsCompact A)
    (hev : Continuous (fun p : C(X, Y) × X ↦ p.1 p.2)) :
    Equicontinuous (fun f : A ↦ (f.val : X → Y)) := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let F (x : X) : C(A, Y) := ⟨fun f ↦ f.val x, (continuous_eval_const x).comp continuous_subtypeVal⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hev.comp ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst)
  exact equicontinuous_iff_continuous.mpr
    ((ContinuousMap.continuous_iff_continuous_uniformFun F).mp hF)

theorem ascoli_locally_compact [LocallyCompactSpace X] (A : Set C(X, Y)) :
    IsCompact (closure A) ↔ Equicontinuous (fun f : A ↦ (f.val : X → Y)) ∧
      ∀ x, IsCompact (closure ((fun f : C(X, Y) ↦ f x) '' A)) := by
  refine ⟨fun h ↦ ⟨?_, ascoli_pointwise_compact_necessary h⟩,
    fun ⟨he, hp⟩ ↦ ascoli_compact_closure A he hp⟩
  exact (equicontinuous_of_compact_family h compact_open_evaluation).comp
    (fun f : A ↦ (⟨f.val, subset_closure f.property⟩ : closure A))

theorem classical_ascoli_euclidean [CompactSpace X] (n : ℕ)
    (A : Set C(X, EuclideanSpace ℝ (Fin n))) :
    IsCompact (closure A) ↔ Equicontinuous (fun f : A ↦ (f.val : X → EuclideanSpace ℝ (Fin n))) ∧
      ∀ x, Bornology.IsBounded ((fun f : C(X, EuclideanSpace ℝ (Fin n)) ↦ f x) '' A) := by
  have hev : Continuous (fun p : C(X, EuclideanSpace ℝ (Fin n)) × X ↦ p.1 p.2) := by
    let e := ContinuousMap.equivBoundedOfCompact X (EuclideanSpace ℝ (Fin n))
    have he : Continuous e := (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact X _).isUniformInducing.uniformContinuous.continuous
    have hEval : Continuous (fun p : (X →ᵇ EuclideanSpace ℝ (Fin n)) × X ↦ p.1 p.2) :=
      continuous_eval
    exact hEval.comp ((he.comp continuous_fst).prodMk continuous_snd)
  constructor
  · intro h
    exact ⟨(equicontinuous_of_compact_family h hev).comp
        (fun f : A ↦ (⟨f.val, subset_closure f.property⟩ : closure A)),
      fun x ↦ (ascoli_pointwise_compact_necessary h x).isBounded.subset subset_closure⟩
  · rintro ⟨he, hb⟩
    exact ascoli_compact_closure A he fun x ↦ (hb x).isCompact_closure

end FunctionSpaces

end MunkresTopology.Chapter07
