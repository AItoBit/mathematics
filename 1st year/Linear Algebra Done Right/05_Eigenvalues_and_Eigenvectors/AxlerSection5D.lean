import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Axler §5D — Diagonalizable operators -/

namespace Axler.Section5D

open Module Module.End BigOperators
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem eigenspaces_independent (T : End F V) : iSupIndep T.eigenspace :=
  T.eigenspaces_iSupIndep

theorem eigenbasis_of_enough_distinct_eigenvalues [FiniteDimensional F V]
    {ι : Type*} [Fintype ι] (T : End F V) (a : ι → F) (ha : Function.Injective a)
    (h : ∀ i, T.HasEigenvalue (a i)) (hn : Fintype.card ι = finrank F V) :
    ∃ b : Basis ι F V, ∀ i, T.HasEigenvector (a i) (b i) := by
  classical
  choose v hv using fun i => (h i).exists_hasEigenvector
  have he (i) : T.HasEigenvector (a i) (v i) := ⟨(hv i).1, (hv i).2⟩
  have hi := T.eigenvectors_linearIndependent' a ha v he
  let b := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' hn).ge
  refine ⟨b, fun i => ?_⟩
  simpa only [b, Basis.coe_mk] using he i

theorem gershgorin {K ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (a : K) (ha : HasEigenvalue (Matrix.toLin' A) a) :
    ∃ i, a ∈ Metric.closedBall (A i i) (∑ j ∈ Finset.univ.erase i, ‖A i j‖) :=
  eigenvalue_mem_ball ha

end Axler.Section5D
