import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Axler §5C — Upper-triangular matrices -/

namespace Axler.Section5C

open Polynomial Matrix BigOperators
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] [LinearOrder ι]

theorem upper_triangular_characteristic_polynomial (A : Matrix ι ι F)
    (h : A.BlockTriangular id) :
    A.charpoly = ∏ i, (X - C (A i i)) := A.charpoly_of_upperTriangular h

theorem diagonal_product_annihilates_upper_triangular (A : Matrix ι ι F)
    (h : A.BlockTriangular id) :
    aeval A (∏ i, (X - C (A i i))) = 0 := by
  rw [← A.charpoly_of_upperTriangular h, A.aeval_self_charpoly]

theorem root_of_upper_triangular_charpoly_iff (A : Matrix ι ι F)
    (h : A.BlockTriangular id) (a : F) :
    A.charpoly.IsRoot a ↔ ∃ i, A i i = a := by
  classical
  rw [A.charpoly_of_upperTriangular h, IsRoot.def, eval_prod]
  simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  exact exists_congr (fun _ => eq_comm)

theorem upper_triangular_eigenvalues (A : Matrix ι ι F)
    (h : A.BlockTriangular id) (a : F) :
    Module.End.HasEigenvalue (Matrix.toLin' A) a ↔ ∃ i, A i i = a := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  exact root_of_upper_triangular_charpoly_iff A h a

end Axler.Section5C
