import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.StarOrdered

/-! # Strang Appendix F — Linear Algebra in a Nutshell
Fourth edition. Equivalent nonsingularity criteria and affine solution families.
-/
namespace Strang.AppendixF
open Matrix
open scoped Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem invertible_iff_det (A : Matrix n n K) : IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem invertible_iff_independent_columns (A : Matrix n n K) :
    IsUnit A ↔ LinearIndependent K A.col :=
  Matrix.mulVec_injective_iff_isUnit.symm.trans Matrix.mulVec_injective_iff

theorem invertible_iff_independent_rows (A : Matrix n n K) :
    IsUnit A ↔ LinearIndependent K A.row :=
  Matrix.linearIndependent_rows_iff_isUnit.symm

theorem invertible_iff_unique_solution (A : Matrix n n K) :
    IsUnit A ↔ ∀ b : n → K, ∃! x : n → K, A *ᵥ x = b := by
  constructor
  · intro h b
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h b
    exact ⟨x,hx,fun y hy => Matrix.mulVec_injective_iff_isUnit.mpr h (hy.trans hx.symm)⟩
  · intro h
    exact Matrix.mulVec_surjective_iff_isUnit.mp
      (fun b => ExistsUnique.exists (h b))

theorem invertible_full_rank (A : Matrix n n K) (h : IsUnit A) :
    A.rank = Fintype.card n := A.rank_of_isUnit h

/-- A singular matrix has a nonzero homogeneous solution. -/
theorem singular_nonzero_kernel (A : Matrix n n K) (h : ¬ IsUnit A) :
    ∃ z : n → K, z ≠ 0 ∧ A *ᵥ z = 0 := by
  have hn : ¬ Function.Injective A.mulVec :=
    fun hinj => h (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨u,v,huv,he⟩ := Function.not_injective_iff.mp hn
  exact ⟨u-v,sub_ne_zero.mpr he,by rw [Matrix.mulVec_sub, huv, sub_self]⟩

/-- Every solution of a singular consistent system belongs to a nonconstant
one-parameter family of solutions. Over the reals this gives infinitely many. -/
theorem singular_solution_line (A : Matrix n n K) (b x : n → K) (h : ¬ IsUnit A)
    (hx : A *ᵥ x = b) :
    ∃ z : n → K, z ≠ 0 ∧ (∀ t : K, A *ᵥ (x+t • z) = b) ∧
      Function.Injective (fun t : K => x+t • z) := by
  obtain ⟨z,hn,hz⟩ := singular_nonzero_kernel A h
  refine ⟨z,hn,fun t => ?_,?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx, hz, smul_zero, add_zero]
  · intro s t he
    have hst : (s-t) • z = 0 := by
      rw [sub_smul, add_left_cancel he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hst).resolve_right hn)

/-- The real Gram matrix of an invertible matrix is positive definite. -/
theorem invertible_gram_positive (A : Matrix n n ℝ) (h : IsUnit A) :
    (Aᵀ*A).PosDef := by
  have hp := (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit h)
  simpa using hp

/-- Original exercise. A singular two-by-two system with different exact solutions. -/
theorem exercise_singular_consistent :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1,2;2,4]
    let b : Fin 2 → ℚ := ![3,6]
    A.det = 0 ∧ A *ᵥ ![3,0] = b ∧ A *ᵥ ![1,1] = b ∧
    (![3,0] : Fin 2 → ℚ) ≠ ![1,1] := by
  decide +kernel

end Strang.AppendixF
