import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §2.4 — The Four Fundamental Subspaces
Fourth edition. Column and row spaces, the two nullspaces, and rank-nullity.
-/
namespace Strang.Section02_04
open Matrix
open scoped Matrix

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

abbrev columnSpace (A : Matrix m n K) := LinearMap.range A.mulVecLin
abbrev rowSpace (A : Matrix m n K) := LinearMap.range Aᵀ.mulVecLin
abbrev nullspace (A : Matrix m n K) := LinearMap.ker A.mulVecLin
abbrev leftNullspace (A : Matrix m n K) := LinearMap.ker Aᵀ.mulVecLin

omit [Fintype m] in
theorem column_rank_nullity (A : Matrix m n K) :
    Module.finrank K (columnSpace A) + Module.finrank K (nullspace A) =
      Fintype.card n := by
  simpa only [Module.finrank_pi] using A.mulVecLin.finrank_range_add_finrank_ker

omit [Fintype n] in
theorem row_rank_nullity (A : Matrix m n K) :
    Module.finrank K (rowSpace A) + Module.finrank K (leftNullspace A) =
      Fintype.card m := column_rank_nullity Aᵀ

theorem row_column_dimension (A : Matrix m n K) :
    Module.finrank K (rowSpace A) = Module.finrank K (columnSpace A) :=
  A.rank_transpose

/-- A null vector has zero dot product with every row of A. -/
theorem null_orthogonal_to_rows (A : Matrix m n K) (x : n → K) (hx : x ∈ nullspace A)
    (y : n → K) (hy : y ∈ rowSpace A) : x ⬝ᵥ y = 0 := by
  rcases hy with ⟨u, hu⟩
  change Aᵀ *ᵥ u = y at hu
  change A *ᵥ x = 0 at hx
  rw [← hu, dotProduct_comm x, ← Matrix.vecMul_transpose, transpose_transpose,
    ← Matrix.dotProduct_mulVec, hx]
  simp

/-- A left-null vector is orthogonal to each vector in the column space. -/
theorem left_null_orthogonal_to_columns (A : Matrix m n K) (x : m → K)
    (hx : x ∈ leftNullspace A) (y : m → K) (hy : y ∈ columnSpace A) :
    x ⬝ᵥ y = 0 := by
  apply null_orthogonal_to_rows Aᵀ x hx y
  simpa only [rowSpace, transpose_transpose] using hy

/-- Exercise 2. The first matrix has a three-parameter nullspace. -/
theorem exercise02_null (y z : ℝ) :
    (y + 4*z = 0 ∧ 2*y + 8*z = 0) ↔ y = -4*z := by
  constructor
  · rintro ⟨h₁,h₂⟩
    linarith
  · intro h
    exact ⟨by linarith,by linarith⟩

/-- Exercise 2. The first matrix has a one-parameter left nullspace. -/
theorem exercise02_left_null (s t : ℝ) :
    (s + 2*t = 0 ∧ 4*s + 8*t = 0) ↔ s = -2*t := by
  constructor
  · rintro ⟨h₁,h₂⟩
    linarith
  · intro h
    exact ⟨by linarith,by linarith⟩

end Strang.Section02_04
