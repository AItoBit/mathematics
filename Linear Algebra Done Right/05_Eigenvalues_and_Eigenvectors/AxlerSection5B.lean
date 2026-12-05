import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Axler §5B — The minimal polynomial -/

namespace Axler.Section5B

open Module Module.End Polynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem complex_operator_has_eigenvalue {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W] (T : End ℂ W) :
    ∃ a : ℂ, T.HasEigenvalue a := exists_eigenvalue T

theorem eigenvalue_iff_root_of_minimal_polynomial [FiniteDimensional F V]
    (T : End F V) (a : F) : T.HasEigenvalue a ↔ (minpoly F T).IsRoot a :=
  hasEigenvalue_iff_isRoot

theorem annihilator_iff_minimal_polynomial_dvd (T : End F V) (p : F[X]) :
    aeval T p = 0 ↔ minpoly F T ∣ p := by
  constructor
  · exact minpoly.dvd F T
  · rintro ⟨q, rfl⟩
    rw [map_mul, minpoly.aeval, zero_mul]

theorem minimal_polynomial_degree_le_dimension [FiniteDimensional F V] (T : End F V) :
    (minpoly F T).natDegree ≤ finrank F V := by
  rw [← T.charpoly_natDegree]
  exact natDegree_le_of_dvd T.minpoly_dvd_charpoly T.charpoly_monic.ne_zero

theorem minimal_polynomial_monic [FiniteDimensional F V] (T : End F V) :
    (minpoly F T).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)

end Axler.Section5B
