import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang §2.1 — Vector Spaces and Subspaces
Fourth edition. Column spaces, nullspaces, and selected subspace exercises.
-/
namespace Strang.Section02_01
open Matrix
open scoped Matrix

variable {K m n : Type*} [Field K] [Fintype n]

theorem column_space_eq_span (A : Matrix m n K) :
    LinearMap.range A.mulVecLin = Submodule.span K (Set.range A.col) :=
  A.range_mulVecLin

theorem mem_nullspace (A : Matrix m n K) (x : n → K) :
    x ∈ LinearMap.ker A.mulVecLin ↔ A *ᵥ x = 0 := Iff.rfl

/-- Exercise 2(a). The coordinate plane is the kernel of a linear map. -/
def firstCoordinatePlane : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.ker (LinearMap.proj 0)

theorem firstCoordinatePlane_mem (x : Fin 3 → ℝ) :
    x ∈ firstCoordinatePlane ↔ x 0 = 0 := Iff.rfl

/-- Exercise 2(b). Zero violates the defining equation of the shifted plane. -/
theorem shifted_plane_not_subspace :
    ¬ ∃ S : Submodule ℝ (Fin 3 → ℝ), ∀ x, x ∈ S ↔ x 0 = 1 := by
  rintro ⟨S, h⟩
  have hz : (0 : ℝ) = 1 := (h 0).mp S.zero_mem
  exact zero_ne_one hz

/-- Exercise 2(c). The union of the other two coordinate planes fails addition. -/
theorem union_of_planes_not_subspace :
    ¬ ∃ S : Submodule ℝ (Fin 3 → ℝ), ∀ x, x ∈ S ↔ x 1 * x 2 = 0 := by
  rintro ⟨S, h⟩
  have hu : ![0, 1, 0] ∈ S := (h _).mpr (mul_zero 1)
  have hv : ![0, 0, 1] ∈ S := (h _).mpr (zero_mul 1)
  have hs := (h _).mp (S.add_mem hu hv)
  change (1 + 0) * (0 + 1) = (0 : ℝ) at hs
  simp at hs

/-- Exercise 2(d). The specified two generators fill this plane. -/
theorem two_generator_plane (x y z : ℝ) :
    (∃ s t : ℝ, x = s + 2*t ∧ y = s ∧ z = t) ↔ x = y + 2*z := by
  constructor
  · rintro ⟨s, t, hx, rfl, rfl⟩
    exact hx
  · intro h
    exact ⟨y, z, h, rfl, rfl⟩

end Strang.Section02_01
