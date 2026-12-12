import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Lee, Introduction to Smooth Manifolds, Chapter 17

The quotient construction and the algebraic argument that cochain homotopic
maps induce equal maps on cohomology.
-/

namespace Lee.Chapter17

open LinearMap

variable {A B C D E F : Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The boundaries, regarded as a submodule of the cocycles. -/
def boundaries (d₀ : A →ₗ[ℝ] B) (d₁ : B →ₗ[ℝ] C) : Submodule ℝ (ker d₁) :=
  (range d₀).comap (ker d₁).subtype

/-- Cohomology in one degree of a real cochain complex. -/
abbrev Cohomology (d₀ : A →ₗ[ℝ] B) (d₁ : B →ₗ[ℝ] C) :=
  ker d₁ ⧸ boundaries d₀ d₁

theorem class_eq_zero_iff_exact (d₀ : A →ₗ[ℝ] B) (d₁ : B →ₗ[ℝ] C)
    (b : ker d₁) :
    (boundaries d₀ d₁).mkQ b = 0 ↔ ∃ a, d₀ a = b.val :=
  Submodule.Quotient.mk_eq_zero _

/-- A linear map on cocycles that preserves boundaries descends to cohomology. -/
def induced {d₀ : A →ₗ[ℝ] B} {d₁ : B →ₗ[ℝ] C}
    {e₀ : D →ₗ[ℝ] E} {e₁ : E →ₗ[ℝ] F}
    (f : ker d₁ →ₗ[ℝ] ker e₁) (hf : ∀ z ∈ boundaries d₀ d₁, f z ∈ boundaries e₀ e₁) :
    Cohomology d₀ d₁ →ₗ[ℝ] Cohomology e₀ e₁ :=
  (boundaries d₀ d₁).mapQ (boundaries e₀ e₁) f hf

/-- The algebraic step in Proposition 17.10. A cochain homotopy makes the
difference exact on every cocycle. -/
theorem induced_eq_of_exact_difference
    {d₀ : A →ₗ[ℝ] B} {d₁ : B →ₗ[ℝ] C}
    {e₀ : D →ₗ[ℝ] E} {e₁ : E →ₗ[ℝ] F}
    (f g : ker d₁ →ₗ[ℝ] ker e₁)
    (hf : ∀ z ∈ boundaries d₀ d₁, f z ∈ boundaries e₀ e₁)
    (hg : ∀ z ∈ boundaries d₀ d₁, g z ∈ boundaries e₀ e₁)
    (h : ∀ z : ker d₁, ∃ a, e₀ a = (f z).val - (g z).val) :
    induced f hf = induced g hg := by
  apply (boundaries d₀ d₁).quot_hom_ext
  intro z
  change (boundaries e₀ e₁).mkQ (f z) = (boundaries e₀ e₁).mkQ (g z)
  apply sub_eq_zero.mp
  rw [← map_sub, class_eq_zero_iff_exact]
  exact h z

end Lee.Chapter17
