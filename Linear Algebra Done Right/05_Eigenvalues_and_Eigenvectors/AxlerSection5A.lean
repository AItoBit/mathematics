import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Axler §5A — Invariant subspaces
Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section5A

open Module Module.End Polynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem eigenvector_iff (T : End F V) (a : F) (v : V) :
    T.HasEigenvector a v ↔ T v = a • v ∧ v ≠ 0 := by
  rw [hasEigenvector_iff, mem_eigenspace_iff]

theorem eigenvectors_at_distinct_values_independent {ι : Type*}
    (T : End F V) (a : ι → F) (ha : Function.Injective a) (v : ι → V)
    (hv : ∀ i, T.HasEigenvector (a i) (v i)) : LinearIndependent F v :=
  T.eigenvectors_linearIndependent' a ha v hv

theorem polynomial_acts_on_eigenvector (T : End F V) (a : F) (v : V)
    (hv : T.HasEigenvector a v) (p : F[X]) : aeval T p v = p.eval a • v :=
  aeval_apply_of_hasEigenvector hv

theorem kernel_invariant_of_commute (S T : End F V) (h : Commute S T) :
    Set.MapsTo S (LinearMap.ker T : Set V) (LinearMap.ker T : Set V) := by
  intro v hv
  change T (S v) = 0
  change T v = 0 at hv
  have he : S (T v) = T (S v) := LinearMap.congr_fun h.eq v
  rw [← he, hv, map_zero]

theorem range_invariant_of_commute (S T : End F V) (h : Commute S T) :
    Set.MapsTo S (LinearMap.range T : Set V) (LinearMap.range T : Set V) := by
  rintro v ⟨x, rfl⟩
  exact ⟨S x, (LinearMap.congr_fun h.eq x).symm⟩

end Axler.Section5A
