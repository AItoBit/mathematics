import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Trace

/-! # Axler §8D — Trace

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section8D

open Module Module.End Polynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem trace_is_cyclic (S T : End F V) :
    LinearMap.trace F V (S * T) = LinearMap.trace F V (T * S) :=
  LinearMap.trace_mul_comm F S T

theorem trace_additive (S T : End F V) :
    LinearMap.trace F V (S + T) = LinearMap.trace F V S + LinearMap.trace F V T :=
  (LinearMap.trace F V).map_add S T

theorem trace_eq_sum_eigenvalues [IsAlgClosed F] [FiniteDimensional F V] (T : End F V) :
    LinearMap.trace F V T = T.charpoly.roots.sum := by
  classical
  let b := Module.Free.chooseBasis F V
  rw [LinearMap.trace_eq_matrix_trace F b, ← T.charpoly_toMatrix b]
  exact Matrix.trace_eq_sum_roots_charpoly _

theorem identity_is_not_commutator [CharZero F] [FiniteDimensional F V] [Nontrivial V]
    (S T : End F V) : S * T - T * S ≠ 1 := by
  intro h
  have ht := congrArg (LinearMap.trace F V) h
  rw [map_sub, trace_is_cyclic S T, sub_self, LinearMap.trace_one] at ht
  exact (Nat.cast_ne_zero.mpr (ne_of_gt (finrank_pos (R := F) (M := V)))) ht.symm

end Axler.Section8D
