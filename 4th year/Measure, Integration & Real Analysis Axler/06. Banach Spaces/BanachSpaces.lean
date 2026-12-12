import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-! # Axler, Measure, Integration & Real Analysis, Chapter 6 -/

open Set Function

namespace Axler.Chapter06

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Theorem 6.69 over the reals. -/
theorem hahn_banach (S : Submodule ℝ E) (f : S →L[ℝ] ℝ) :
    ∃ g : E →L[ℝ] ℝ, (∀ x : S, g x = f x) ∧ ‖g‖ = ‖f‖ :=
  Real.exists_extension_norm_eq S f

/-- Theorem 6.81. -/
theorem open_mapping [CompleteSpace E] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT : Surjective T) : IsOpenMap T :=
  T.isOpenMap hT

/-- Theorem 6.83. The inverse is packaged with the original map as a
continuous linear equivalence. -/
theorem bounded_inverse [CompleteSpace E] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT : Bijective T) :
    ∃ e : E ≃L[ℝ] F, ∀ x, e x = T x := by
  have hi := (LinearMap.ker_eq_bot (f := T.toLinearMap)).mpr hT.1
  have hs := LinearMap.range_eq_top.mpr hT.2
  refine ⟨ContinuousLinearEquiv.ofBijective T hi hs, ?_⟩
  intro x
  exact DFunLike.congr_fun (ContinuousLinearEquiv.coe_ofBijective T hi hs) x

/-- Theorem 6.85. -/
theorem closed_graph [CompleteSpace E] [CompleteSpace F]
    (T : E →ₗ[ℝ] F) (h : IsClosed (T.graph : Set (E × F))) : Continuous T :=
  T.continuous_of_isClosed_graph h

/-- Theorem 6.86. -/
theorem uniform_boundedness [CompleteSpace E] {ι : Type*} (T : ι → E →L[ℝ] F)
    (h : ∀ x, ∃ C : ℝ, ∀ i, ‖T i x‖ ≤ C) : ∃ C : ℝ, ∀ i, ‖T i‖ ≤ C :=
  banach_steinhaus h

/-- Exercise 6A.2. -/
theorem finite_closed {X : Type*} [MetricSpace X] {s : Set X} (h : s.Finite) :
    IsClosed s :=
  h.isClosed

/-- Exercise 6E.1. -/
theorem dense_iff_meets_open {X : Type*} [TopologicalSpace X] {s : Set X} :
    Dense s ↔ ∀ U : Set X, IsOpen U → U.Nonempty → (U ∩ s).Nonempty :=
  dense_iff_inter_open

/-- Exercise 6E.2. -/
theorem empty_interior_iff {X : Type*} [TopologicalSpace X] {s : Set X} :
    interior s = ∅ ↔ Dense sᶜ :=
  interior_eq_empty_iff_dense_compl

/-- Exercise 6E.4. -/
theorem interior_intersection {X : Type*} [TopologicalSpace X] (s t : Set X) :
    interior s ∩ interior t = interior (s ∩ t) :=
  (interior_inter : interior (s ∩ t) = interior s ∩ interior t).symm

end Axler.Chapter06
