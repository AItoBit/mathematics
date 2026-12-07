import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Homotopy.Lifting

/-! Selected results from Munkres, *Topology*, Chapter 14. -/

open Function Set Topology

namespace MunkresTopology.Chapter14

section Covering

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- The covering projection is a homeomorphism on each path component over a simply
connected, locally path-connected base. Apply this to the restriction over an edge in §83. -/
theorem covering_pathComponent_homeomorph [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) (e : E) :
    ∃ h : pathComponent e ≃ₜ X, ∀ a : pathComponent e, h a = p a := by
  obtain ⟨s, ⟨he, hs⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p e) e rfl
  have hsection (x : X) : p (s x) = x := congrFun hs x
  have hmem (x : X) : s x ∈ pathComponent e := by
    rw [mem_pathComponent_iff, ← he]
    exact (PathConnectedSpace.joined (p e) x).map s.continuous
  have hinverse (a : pathComponent e) : s (p a) = a := by
    let γ := a.property.somePath
    let π : C(E, X) := ⟨p, hp.continuous⟩
    have hcomp : p ∘ (s.comp (π.comp γ.toContinuousMap)) = p ∘ γ.toContinuousMap :=
      funext fun t ↦ hsection (p (γ t))
    have hzero : s.comp (π.comp γ.toContinuousMap) 0 = γ.toContinuousMap 0 := by
      change s (p (γ 0)) = γ 0
      rw [γ.source, he]
    have hpaths := hp.eq_of_comp_eq (s.comp (π.comp γ.toContinuousMap)).continuous
      γ.continuous hcomp 0 hzero
    have hlast : s (p (γ 1)) = γ 1 := congrFun hpaths 1
    rwa [γ.target] at hlast
  refine ⟨{ toFun := fun a ↦ p a
            invFun := fun x ↦ ⟨s x, hmem x⟩
            left_inv := fun a ↦ Subtype.ext (hinverse a)
            right_inv := hsection
            continuous_toFun := hp.continuous.comp continuous_subtypeVal
            continuous_invFun := s.continuous.subtype_mk hmem }, fun _ ↦ rfl⟩

/-- The path-component clause of §83.4, stated for a restricted covering over a
simply connected, locally path-connected subspace. -/
theorem restricted_covering_pathComponent_homeomorph (hp : IsCoveringMap p)
    (A : Set X) [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (e : p ⁻¹' A) :
    ∃ h : pathComponent e ≃ₜ A, ∀ a : pathComponent e, h a = A.restrictPreimage p a :=
  covering_pathComponent_homeomorph (hp.restrictPreimage A) e

/-- The inverse image of an arc has path components projecting homeomorphically onto the arc. -/
theorem covering_arc_component (hp : IsCoveringMap p) (A : Set X)
    (arc : A ≃ₜ Set.Icc (0 : ℝ) 1) (e : p ⁻¹' A) :
    ∃ h : pathComponent e ≃ₜ A, ∀ a : pathComponent e, h a = A.restrictPreimage p a := by
  let J := Set.Icc (0 : ℝ) 1
  have hJ : Convex ℝ J := convex_Icc 0 1
  let : ContractibleSpace J := hJ.contractibleSpace ⟨0, by simp [J]⟩
  let : LocallyPathConnectedSpace J :=
    LocallyPathConnectedSpace.of_bases
      (p := fun (_ : J) (r : ℝ) ↦ 0 < r)
      (s := fun x r ↦ Subtype.val ⁻¹' Metric.ball (x : ℝ) r)
      (fun x ↦ by rw [nhds_subtype]; exact Metric.nhds_basis_ball.comap Subtype.val)
      (fun x r hr ↦ by
        rw [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_val]
        exact (hJ.inter (convex_ball (x : ℝ) r)).isPathConnected
          ⟨x, x.property, Metric.mem_ball_self hr⟩)
  let : SimplyConnectedSpace A := arc.toHomotopyEquiv.simplyConnectedSpace
  let : LocallyPathConnectedSpace A := arc.symm.locallyPathConnectedSpace
  exact restricted_covering_pathComponent_homeomorph hp A e

end Covering

section Graphs

variable {V : Type*} {G T S : SimpleGraph V}

/-- The combinatorial counterpart to extending a tree to a maximal tree in §84. -/
theorem extend_to_spanning_tree (hG : G.Connected) (hST : S ≤ G) (hS : S.IsAcyclic) :
    ∃ T : SimpleGraph V, S ≤ T ∧ T ≤ G ∧ T.IsTree :=
  hG.exists_isTree_le_of_le_of_isAcyclic hST hS

theorem spanning_tree_exists (hG : G.Connected) : ∃ T ≤ G, T.IsTree :=
  hG.exists_isTree_le

theorem tree_unique_paths (hT : T.IsTree) (a b : V) :
    ∃! w : T.Walk a b, w.IsPath :=
  (SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 a b

/-- The edge count for a finite tree, as used in §85.2. -/
theorem tree_edge_count [Finite V] (hT : T.IsTree) :
    T.edgeSet.ncard + 1 = Nat.card V :=
  hT.ncard_edgeSet_add_one

/-- The numerical count of edges complementary to a spanning tree in §85.2. -/
theorem complementary_edge_count [Finite V] (hTG : T ≤ G) (hT : T.IsTree) :
    (G.edgeSet \ T.edgeSet).ncard + Nat.card V = G.edgeSet.ncard + 1 := by
  have h := Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hTG)
  rw [← hT.ncard_edgeSet_add_one, ← Nat.add_assoc, h]

/-- The counting step of §85.3 for finite graphs whose edge and vertex counts
both scale by the covering degree. -/
theorem complementary_edge_count_of_scaled_counts [Finite V] {W : Type*} [Finite W]
    {G' T' : SimpleGraph W} (hTG : T ≤ G) (hT : T.IsTree)
    (hT'G' : T' ≤ G') (hT' : T'.IsTree) {k n : ℕ}
    (hV : Nat.card W = k * Nat.card V)
    (hE : G'.edgeSet.ncard = k * G.edgeSet.ncard)
    (hn : (G.edgeSet \ T.edgeSet).ncard = n + 1) :
    (G'.edgeSet \ T'.edgeSet).ncard = k * n + 1 := by
  have hbase := complementary_edge_count hTG hT
  rw [hn] at hbase
  have hedge : G.edgeSet.ncard = Nat.card V + n := by omega
  have hcover := complementary_edge_count hT'G' hT'
  rw [hV, hE, hedge, Nat.mul_add] at hcover
  omega

end Graphs

section FreeGroups

universe u

variable {G : Type u} [Group G]

/-- Theorem 85.1 (Nielsen–Schreier), using Mathlib's free-groupoid proof. -/
theorem subgroup_of_free_is_free [IsFreeGroup G] (H : Subgroup G) : IsFreeGroup H :=
  H.isFreeGroupOfIsFreeGroup

theorem subgroup_has_free_basis [IsFreeGroup G] (H : Subgroup G) :
    ∃ ι : Type u, Nonempty (FreeGroupBasis ι H) :=
  (subgroup_of_free_is_free H).nonempty_basis

theorem finite_index_subgroup_is_finitely_generated (H : Subgroup G)
    [Group.FG G] [H.FiniteIndex] : Group.FG H :=
  H.fg_of_index_ne_zero

theorem finite_index_subgroup_rank_bound (H : Subgroup G)
    [Group.FG G] [H.FiniteIndex] : Group.rank H ≤ H.index * Group.rank G :=
  H.rank_le_index_mul_rank

/-- Exercise 2 of §85: the subgroup generated by the first generator of a rank-two free group
has infinite index. Mathlib represents infinite index by zero. -/
theorem first_generator_has_infinite_index :
    (Subgroup.closure {FreeGroup.of false}).index = 0 := by
  let project : FreeGroup Bool →* FreeGroup Unit :=
    FreeGroup.lift fun b ↦ if b then FreeGroup.of () else 1
  let includeSecond : FreeGroup Unit →* FreeGroup Bool :=
    FreeGroup.lift fun _ ↦ FreeGroup.of true
  have hsplit : project.comp includeSecond = MonoidHom.id (FreeGroup Unit) := by
    apply FreeGroup.ext_hom
    intro a
    cases a
    simp [project, includeSecond]
  have hsurj : Surjective project := fun x ↦ ⟨includeSecond x, DFunLike.congr_fun hsplit x⟩
  let H : Subgroup (FreeGroup Bool) := Subgroup.closure {FreeGroup.of false}
  have hmap : H.map project = ⊥ := by
    apply le_antisymm _ bot_le
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    simp [project]
  have : Infinite (FreeGroup Unit) :=
    Infinite.of_injective _ FreeGroup.mulEquivIntOfUnique.symm.injective
  have hd := H.index_map_dvd hsurj
  rw [hmap, Subgroup.index_bot, Nat.card_eq_zero_of_infinite, zero_dvd_iff] at hd
  exact hd

end FreeGroups

end MunkresTopology.Chapter14
