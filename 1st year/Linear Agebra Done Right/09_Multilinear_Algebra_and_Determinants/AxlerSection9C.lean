import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Axler §9C — Determinants

Selected results from Sheldon Axler's *Linear Algebra Done Right*, fourth edition.
-/

namespace Axler.Section9C

open scoped BigOperators
open Matrix
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

theorem determinant_multiplicative (A B : Matrix ι ι F) :
    (A * B).det = A.det * B.det := Matrix.det_mul A B

theorem determinant_transpose (A : Matrix ι ι F) :
    A.transpose.det = A.det := Matrix.det_transpose A

theorem determinant_upper_triangular [LinearOrder ι] (A : Matrix ι ι F)
    (h : A.BlockTriangular id) : A.det = ∏ i, A i i := Matrix.det_of_upperTriangular h

theorem invertible_iff_det_nonzero (A : Matrix ι ι F) :
    IsUnit A ↔ A.det ≠ 0 := A.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero

theorem vandermonde_determinant {n : ℕ} (z : Fin n → F) :
    (Matrix.vandermonde z).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) :=
  Matrix.det_vandermonde z

theorem determinant_is_product_of_eigenvalues [IsAlgClosed F] (A : Matrix ι ι F) :
    A.det = A.charpoly.roots.prod := Matrix.det_eq_prod_roots_charpoly A

end Axler.Section9C
