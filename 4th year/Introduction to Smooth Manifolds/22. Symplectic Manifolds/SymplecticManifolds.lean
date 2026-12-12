import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! # Lee, Introduction to Smooth Manifolds, Chapter 22

Linear symplectic orthogonality, the matrix criterion, and injectivity of
the differential when the pulled-back form is nondegenerate.
-/

open Function
open scoped Manifold Matrix

namespace Lee.Chapter22

section Linear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- An isotropic subspace is precisely one on which the form vanishes. -/
theorem isotropic_iff_restriction_zero (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (S : Submodule ℝ V) :
    (∀ u ∈ S, ∀ v ∈ S, ω u v = 0) ↔
      ∀ u v : S, ω u.val v.val = 0 := by
  constructor
  · intro h u v
    exact h u u.property v v.property
  · intro h u hu v hv
    exact h ⟨u, hu⟩ ⟨v, hv⟩

/-- Problem 22-4, the linear statement underlying the immersion criterion. -/
theorem injective_of_nondegenerate_pullback (A : V →ₗ[ℝ] W) (ω : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h : ∀ v : V, (∀ w : V, ω (A v) (A w) = 0) → v = 0) :
    Injective A := by
  apply (LinearMap.ker_eq_bot (f := A)).mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hz : A v = 0 := hv
  exact h v (fun w ↦ by simp [hz])

end Linear

/-- Problem 22-3(b), with coordinates ordered as all position coordinates
followed by all momentum coordinates. -/
theorem mem_symplectic_group_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Z ∈ Matrix.symplecticGroup ι ℝ ↔ Zᵀ * Matrix.J ι ℝ * Z = Matrix.J ι ℝ :=
  SymplecticGroup.mem_iff'

section Manifold

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

/-- Problem 22-4. For a smooth map the stated hypothesis gives an injective
differential at every point, hence an immersion in the finite-dimensional setting. -/
theorem manifold_differential_injective (f : M → N)
    (ω : (y : N) → TangentSpace J y →ₗ[ℝ] TangentSpace J y →ₗ[ℝ] ℝ)
    (h : ∀ x (v : TangentSpace I x),
      (∀ w : TangentSpace I x, ω (f x) (mfderiv I J f x v) (mfderiv I J f x w) = 0) →
        v = 0) :
    ∀ x, Injective (mfderiv I J f x) :=
  fun x ↦ injective_of_nondegenerate_pullback (mfderiv I J f x).toLinearMap (ω (f x)) (h x)

end Manifold

end Lee.Chapter22
