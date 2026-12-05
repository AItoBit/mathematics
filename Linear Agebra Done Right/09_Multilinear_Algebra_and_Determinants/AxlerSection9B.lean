import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Determinant

/-! # Axler §9B — Alternating multilinear forms

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section9B

open scoped BigOperators
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem vanishes_on_dependent_family (A : V [⋀^ι]→ₗ[F] F) (v : ι → V)
    (h : ¬ LinearIndependent F v) : A v = 0 := A.map_linearDependent v h

theorem repeated_argument_vanishes (A : V [⋀^ι]→ₗ[F] F) (v : ι → V)
    {i j : ι} (h : v i = v j) (hne : i ≠ j) : A v = 0 :=
  A.map_eq_zero_of_eq v h hne

theorem swap_changes_sign [DecidableEq ι] (A : V [⋀^ι]→ₗ[F] F) (v : ι → V)
    {i j : ι} (h : i ≠ j) : A (v ∘ Equiv.swap i j) = -A v := A.map_swap v h

theorem permutation_changes_by_sign [DecidableEq ι] [Fintype ι]
    (A : V [⋀^ι]→ₗ[F] F) (v : ι → V) (σ : Equiv.Perm ι) :
    A (v ∘ σ) = Equiv.Perm.sign σ • A v := A.map_perm v σ

theorem zero_of_arity_exceeds_dimension [FiniteDimensional F V] [Fintype ι]
    (A : V [⋀^ι]→ₗ[F] F) (h : Module.finrank F V < Fintype.card ι) : A = 0 := by
  ext v
  exact A.map_linearDependent v fun hv => (not_le_of_gt h) hv.fintype_card_le_finrank

theorem top_degree_form_is_multiple_of_determinant [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F V) (A : V [⋀^ι]→ₗ[F] F) :
    A = A b • b.det := A.eq_smul_basis_det b

end Axler.Section9B
