import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Axler §8B — Generalized eigenspace decomposition

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section8B

open Module Module.End Polynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem generalized_eigenspaces_direct_and_spanning [IsAlgClosed F] [FiniteDimensional F V]
    (T : End F V) :
    iSupIndep T.maxGenEigenspace ∧ (⨆ a, T.maxGenEigenspace a) = ⊤ :=
  ⟨T.independent_genEigenspace ⊤, T.iSup_maxGenEigenspace_eq_top⟩

theorem multiplicity_is_generalized_eigenspace_dimension [FiniteDimensional F V]
    (T : End F V) (a : F) :
    finrank F (T.maxGenEigenspace a) = T.charpoly.rootMultiplicity a :=
  T.finrank_maxGenEigenspace_eq a

theorem cayley_hamilton [FiniteDimensional F V] (T : End F V) :
    aeval T T.charpoly = 0 := T.aeval_self_charpoly

theorem characteristic_multiple_of_minimal [FiniteDimensional F V] (T : End F V) :
    minpoly F T ∣ T.charpoly := T.minpoly_dvd_charpoly

end Axler.Section8B
