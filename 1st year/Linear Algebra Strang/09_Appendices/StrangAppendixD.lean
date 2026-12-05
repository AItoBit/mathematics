import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic

/-! # Strang Appendix D — Glossary
Fourth edition. Lean counterparts of selected glossary entries and verification exercises.
-/
namespace Strang.AppendixD
open Matrix
open scoped Matrix

variable {K m n : Type*} [Field K] [Fintype n]

abbrev columnSpace (A : Matrix m n K) := LinearMap.range A.mulVecLin
abbrev nullSpace (A : Matrix m n K) := LinearMap.ker A.mulVecLin

theorem solvable_iff_columnSpace (A : Matrix m n K) (b : m → K) :
    (∃ x : n → K, A *ᵥ x = b) ↔ b ∈ columnSpace A := Iff.rfl

theorem kernel_is_zero_fiber (A : Matrix m n K) (x : n → K) :
    x ∈ nullSpace A ↔ A *ᵥ x = 0 := Iff.rfl

/-- An affine map adds a translation to the linear matrix action. -/
def affineAction (A : Matrix m n K) (t : m → K) (x : n → K) := A *ᵥ x + t

theorem affine_difference (A : Matrix m n K) (t : m → K) (x y : n → K) :
    affineAction A t x - affineAction A t y = A *ᵥ (x-y) := by
  rw [affineAction, affineAction, add_sub_add_right_eq_sub, Matrix.mulVec_sub]

/-- Original exercise. A symmetric adjacency matrix represents an undirected four-cycle. -/
theorem exercise_adjacency :
    let A : Matrix (Fin 4) (Fin 4) ℕ := !![0,1,0,1;1,0,1,0;0,1,0,1;1,0,1,0]
    Aᵀ = A ∧ A.trace = 0 ∧ (A*A) 0 2 = 2 := by
  decide +kernel

end Strang.AppendixD
