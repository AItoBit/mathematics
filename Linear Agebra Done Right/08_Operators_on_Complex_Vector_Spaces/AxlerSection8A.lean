import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Axler §8A — Generalized eigenvectors and nilpotent operators

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section8A

open Module Module.End Polynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem iterated_kernels_increasing (T : End F V) {m n : ℕ} (h : m ≤ n) :
    LinearMap.ker (T ^ m) ≤ LinearMap.ker (T ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [add_comm m k, pow_add]
  change (T ^ k) ((T ^ m) x) = 0
  rw [hx, map_zero]

theorem stabilized_generalized_eigenspace [FiniteDimensional F V] (T : End F V) (a : F) :
    T.maxGenEigenspace a = T.genEigenspace a (finrank F V) :=
  T.maxGenEigenspace_eq_genEigenspace_finrank a

theorem nilpotent_power_at_dimension [FiniteDimensional F V]
    (T : End F V) (h : IsNilpotent T) : T ^ finrank F V = 0 := by
  rw [← aeval_X_pow (R := F) T, ← h.charpoly_eq_X_pow_finrank]
  exact T.aeval_self_charpoly

theorem nilpotent_eigenvalue_eq_zero (T : End F V) (h : IsNilpotent T) (a : F)
    (ha : T.HasEigenvalue a) : a = 0 :=
  (ha.isNilpotent_of_isNilpotent h).eq_zero

end Axler.Section8A
