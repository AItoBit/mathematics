module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Munkres, Analysis on Manifolds, Chapter 1

Selected results from the four sections, using Mathlib's standard models.
-/

public section

open Set Filter Matrix
open scoped Topology BigOperators

namespace Munkres.Chapter01

section LinearAlgebra

variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Theorem 1.1, equality of basis sizes. -/
theorem basis_card_eq [Fintype ι] [Fintype κ]
    (b : Module.Basis ι K V) (c : Module.Basis κ K V) :
    Fintype.card ι = Fintype.card κ :=
  (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis c)

/-- Theorem 1.2, dimension bound for a subspace. -/
theorem subspace_dimension_le [FiniteDimensional K V] (W : Submodule K V) :
    Module.finrank K W ≤ Module.finrank K V :=
  Submodule.finrank_le W

/-- Matrix multiplication represents composition in §1. -/
theorem matrix_action_comp {m n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix n p K) (x : p → K) :
    (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) :=
  (Matrix.mulVec_mulVec x A B).symm

/-- Theorem 1.5, row rank equals column rank, using the rank of the transpose. -/
theorem transpose_rank [Fintype ι] [Fintype κ] (A : Matrix ι κ K) :
    Aᵀ.rank = A.rank :=
  A.rank_transpose

/-- Theorem 1.3, expressed as an estimate for any entrywise absolute bounds. -/
theorem matrix_product_entry_bound {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (a b : ℝ)
    (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b) (i : m) (j : p) :
    |(A * B) i j| ≤ (Fintype.card n : ℝ) * a * b := by
  rw [Matrix.mul_apply]
  calc
    |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))
    _ = _ := by simp [mul_assoc]

/-- Theorem 1.4, prescribed values on a basis uniquely determine a linear map. -/
theorem linear_map_on_basis {W : Type*} [AddCommGroup W] [Module K W]
    (b : Module.Basis ι K V) (v : ι → W) :
    ∃! T : V →ₗ[K] W, ∀ i, T (b i) = v i := by
  refine ⟨b.constr K v, b.constr_basis K v, ?_⟩
  intro T hT
  apply b.ext
  intro i
  rw [hT i, b.constr_basis]

/-- Theorem 1.6, multiplication by a reversible row-operation matrix preserves rank. -/
theorem rank_reversible_row_operation {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n K) (E D : Matrix m m K)
    (h : D * E = 1) : (E * A).rank = A.rank := by
  apply le_antisymm (Matrix.rank_mul_le_right E A)
  have hBack : D * (E * A) = A := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  exact (congrArg Matrix.rank hBack).ge.trans (Matrix.rank_mul_le_right D (E * A))

end LinearAlgebra

section Determinants

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Theorem 2.2, the two one-sided inverses agree. -/
theorem left_right_inverse {A B C : Matrix ι ι K}
    (hB : B * A = 1) (hC : A * C = 1) : B = C := by
  calc
    B = B * (A * C) := by rw [hC, mul_one]
    _ = (B * A) * C := (mul_assoc ..).symm
    _ = C := by rw [hB, one_mul]

/-- Theorem 2.3, both dimensions equal the rank of a two-sided invertible matrix. -/
theorem rank_of_rectangular_inverse {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ K} {B : Matrix κ ι K}
    (hr : A * B = 1) (hl : B * A = 1) :
    A.rank = Fintype.card ι ∧ A.rank = Fintype.card κ := by
  constructor
  · refine le_antisymm A.rank_le_card_height ?_
    simpa only [hr, Matrix.rank_one] using Matrix.rank_mul_le_left A B
  · refine le_antisymm A.rank_le_card_width ?_
    simpa only [hl, Matrix.rank_one] using Matrix.rank_mul_le_right B A

/-- Invertibility criterion used in Theorems 2.4 and 2.7. -/
theorem inverse_iff_det_ne_zero (A : Matrix ι ι K) :
    (∃ B, B * A = 1 ∧ A * B = 1) ↔ A.det ≠ 0 := by
  constructor
  · rintro ⟨B, hB, _⟩
    exact (Matrix.isUnit_det_of_left_inverse hB).ne_zero
  · intro h
    have hu := isUnit_iff_ne_zero.mpr h
    exact ⟨A⁻¹, Matrix.nonsing_inv_mul A hu, Matrix.mul_nonsing_inv A hu⟩

/-- Theorem 2.5, a left inverse of a square matrix is a right inverse. -/
theorem right_inverse_of_left {A B : Matrix ι ι K} (h : B * A = 1) : A * B = 1 := by
  have hu := Matrix.isUnit_det_of_left_inverse h
  have hr := Matrix.mul_nonsing_inv A hu
  have he := left_right_inverse h hr
  rwa [he]

/-- Theorem 2.6(a), an interchange of distinct rows reverses the sign. -/
theorem det_swap_rows (A : Matrix ι ι K) {i j : ι} (hij : i ≠ j) :
    (A.submatrix (Equiv.swap i j) id).det = -A.det := by
  rw [Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

/-- Theorem 2.6(b), in row-update form. -/
theorem det_add_row_multiple (A : Matrix ι ι K) {i j : ι} (hij : i ≠ j) (c : K) :
    (A.updateRow i (A i + c • A j)).det = A.det :=
  Matrix.det_updateRow_add_smul_self A hij c

/-- Theorem 2.6(c), in row-update form. -/
theorem det_scale_row (A : Matrix ι ι K) (i : ι) (c : K) :
    (A.updateRow i (c • A i)).det = c * A.det := by
  rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

/-- Theorem 2.6(d). -/
theorem det_identity : (1 : Matrix ι ι K).det = 1 := Matrix.det_one

/-- Theorem 2.10. -/
theorem det_product (A B : Matrix ι ι K) : (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

/-- Theorem 2.11. -/
theorem det_transpose (A : Matrix ι ι K) : Aᵀ.det = A.det :=
  Matrix.det_transpose A

/-- Theorem 2.13, Cramer's rule stated as the determinant identity. -/
theorem cramer_rule (A : Matrix ι ι K) (x : ι → K) (i : ι) :
    (A.updateCol i (A *ᵥ x)).det = A.det * x i := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- The two adjugate identities underlying the cofactor inverse formula in §2. -/
theorem adjugate_identities (A : Matrix ι ι K) :
    A * A.adjugate = A.det • (1 : Matrix ι ι K) ∧
      A.adjugate * A = A.det • (1 : Matrix ι ι K) :=
  ⟨Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩

/-- Theorem 2.14, the inverse as the adjugate scaled by the reciprocal determinant. -/
theorem inverse_eq_adjugate (A : Matrix ι ι K) :
    A⁻¹ = A.det⁻¹ • A.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

/-- Theorem 2.15, Laplace expansion along any row. -/
theorem laplace_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i : Fin (n + 1)) :
    A.det = ∑ j : Fin (n + 1),
      (-1) ^ (i.val + j.val) * A i j * (A.submatrix i.succAbove j.succAbove).det :=
  Matrix.det_succ_row A i

end Determinants

section Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Theorem 3.1, finite intersections of opens. -/
theorem finite_inter_open {ι : Type*} (t : Finset ι) (U : ι → Set X)
    (hU : ∀ i ∈ t, IsOpen (U i)) : IsOpen (⋂ i ∈ t, U i) :=
  isOpen_biInter_finset hU

/-- Theorem 3.1, arbitrary unions of opens. -/
theorem union_open {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) :
    IsOpen (⋃ i, U i) :=
  isOpen_iUnion hU

/-- Theorem 3.1, finite unions of closed sets. -/
theorem finite_union_closed {ι : Type*} (t : Finset ι) (C : ι → Set X)
    (hC : ∀ i ∈ t, IsClosed (C i)) : IsClosed (⋃ i ∈ t, C i) :=
  isClosed_biUnion_finset hC

/-- Theorem 3.1, arbitrary intersections of closed sets. -/
theorem inter_closed {ι : Type*} (C : ι → Set X) (hC : ∀ i, IsClosed (C i)) :
    IsClosed (⋂ i, C i) :=
  isClosed_iInter hC

/-- Theorem 3.2, relative opens as preimages under inclusion. -/
theorem subtype_open_iff (s : Set X) (u : Set s) :
    IsOpen u ↔ ∃ U : Set X, IsOpen U ∧ Subtype.val ⁻¹' U = u :=
  isOpen_induced_iff

/-- Theorem 3.2, relative closed sets as preimages under inclusion. -/
theorem subtype_closed_iff (s : Set X) (c : Set s) :
    IsClosed c ↔ ∃ C : Set X, IsClosed C ∧ Subtype.val ⁻¹' C = c :=
  isClosed_induced_iff

/-- Theorem 3.3, closure as the union with the derived set. -/
theorem closure_union_limit_points (s : Set X) : closure s = s ∪ derivedSet s :=
  closure_eq_self_union_derivedSet s

/-- Theorem 3.3, closedness characterized by limit points. -/
theorem closed_iff_limit_points (s : Set X) : IsClosed s ↔ derivedSet s ⊆ s :=
  isClosed_iff_derivedSet_subset s

/-- Theorem 3.5(a), restriction to a subspace. -/
theorem continuous_restrict {f : X → Y} {s : Set X} {x : s}
    (hf : ContinuousAt f (x : X)) : ContinuousAt (fun y : s => f y) x :=
  hf.comp continuous_subtype_val.continuousAt

/-- Theorem 3.5(b), composition. -/
theorem continuous_comp_at {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (g ∘ f) x :=
  hg.comp hf

/-- Global version of Theorem 3.6(a). -/
theorem continuous_coordinates {n : ℕ} (f : X → Fin n → ℝ) :
    Continuous f ↔ ∀ i, Continuous (fun x => f x i) :=
  continuous_pi_iff

/-- Theorem 3.6(a), componentwise continuity at a point. -/
theorem continuous_at_coordinates {n : ℕ} (f : X → Fin n → ℝ) (x : X) :
    ContinuousAt f x ↔ ∀ i, ContinuousAt (fun y => f y i) x :=
  tendsto_pi_nhds

omit [TopologicalSpace X] in
/-- Theorem 3.8(a), componentwise convergence along a filter. -/
theorem tendsto_coordinates {n : ℕ} (f : X → Fin n → ℝ) (a : Fin n → ℝ)
    (l : Filter X) :
    Tendsto f l (𝓝 a) ↔ ∀ i, Tendsto (fun x => f x i) l (𝓝 (a i)) :=
  tendsto_pi_nhds

/-- Theorem 3.7. The punctured filter is bottom at an isolated point. -/
theorem continuous_iff_punctured_limit (f : X → Y) (x : X) :
    ContinuousAt f x ↔ Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
  continuousAt_iff_punctured_nhds

omit [TopologicalSpace X] in
/-- Theorem 3.8(b), arithmetic of real limits along the same filter. -/
theorem limit_arithmetic {f g : X → ℝ} {a b : ℝ} {l : Filter X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => f x + g x) l (𝓝 (a + b)) ∧
    Tendsto (fun x => f x - g x) l (𝓝 (a - b)) ∧
    Tendsto (fun x => f x * g x) l (𝓝 (a * b)) ∧
    (b ≠ 0 → Tendsto (fun x => f x / g x) l (𝓝 (a / b))) :=
  ⟨hf.add hg, hf.sub hg, hf.mul hg, fun hb => hf.div hg hb⟩

end Topology

section Compactness

variable {n : ℕ}

/-- Theorem 4.2. -/
theorem compact_interval (a b : ℝ) : IsCompact (Icc a b) := isCompact_Icc

/-- Corollary 4.4, a nonempty compact real set has a least and a greatest element. -/
theorem compact_real_extrema (s : Set ℝ) (h : IsCompact s) (hne : s.Nonempty) :
    (∃ a, IsLeast s a) ∧ (∃ b, IsGreatest s b) :=
  ⟨h.exists_isLeast hne, h.exists_isGreatest hne⟩

/-- Lemma 4.8, a closed rectangle in finite real coordinates is compact. -/
theorem compact_rectangle (a b : Fin n → ℝ) :
    IsCompact (Set.pi Set.univ (fun i => Icc (a i) (b i))) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- Theorems 4.3 and 4.9, Heine–Borel in finite coordinates with the sup metric. -/
theorem compact_iff_closed_bounded (s : Set (Fin n → ℝ)) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

/-- Theorem 4.5, compactness of the image. -/
theorem compact_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {f : X → Y} (hs : IsCompact s) (hf : ContinuousOn f s) :
    IsCompact (f '' s) :=
  hs.image_of_continuousOn hf

/-- Theorem 4.5, attainment of both extrema on a nonempty compact domain. -/
theorem extreme_values {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    (hf : ContinuousOn f s) :
    (∃ x ∈ s, IsMinOn f s x) ∧ (∃ x ∈ s, IsMaxOn f s x) :=
  ⟨hs.exists_isMinOn hne hf, hs.exists_isMaxOn hne hf⟩

/-- Theorem 4.6, an open set containing a compact set contains a uniform thickening. -/
theorem compact_thickening {X : Type*} [MetricSpace X] {s U : Set X}
    (hs : IsCompact s) (hU : IsOpen U) (h : s ⊆ U) :
    ∃ ε > 0, Metric.cthickening ε s ⊆ U :=
  hs.exists_cthickening_subset_open hU h

/-- Theorem 4.7. -/
theorem uniform_continuity {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {s : Set X} {f : X → Y} (hs : IsCompact s) (hf : ContinuousOn f s) :
    UniformContinuousOn f s :=
  hs.uniformContinuousOn_of_continuous hf

/-- Theorem 4.10. The order hypothesis ensures the interval is nonempty. -/
theorem connected_interval {a b : ℝ} (hab : a ≤ b) : IsConnected (Icc a b) :=
  isConnected_Icc hab

/-- Theorem 4.11, continuous images of connected sets are connected. -/
theorem connected_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {f : X → Y} (hs : IsConnected s) (hf : ContinuousOn f s) :
    IsConnected (f '' s) :=
  hs.image f hf

/-- The real-valued consequence of Theorem 4.11, intermediate values on a connected domain. -/
theorem intermediate_value {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → ℝ} {a b : X} (hs : IsConnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hf : ContinuousOn f s) : Icc (f a) (f b) ⊆ f '' s :=
  hs.isPreconnected.intermediate_value ha hb hf

end Compactness

end Munkres.Chapter01

#print axioms Munkres.Chapter01.cramer_rule
#print axioms Munkres.Chapter01.compact_iff_closed_bounded
#print axioms Munkres.Chapter01.intermediate_value
