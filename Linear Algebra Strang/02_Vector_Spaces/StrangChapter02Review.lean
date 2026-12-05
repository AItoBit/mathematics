import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Strang Chapter 2 — Review Exercises
Fourth edition. Numbers follow the review set as printed.
-/
namespace Strang.Chapter02Review
open Matrix
open scoped Matrix

/-- Review 1.1(a). Unique coordinates in ((0,1,0,0),(0,0,1,0),(2,0,0,1)). -/
theorem review01a (x y z t : ℝ) :
    x = 2*t ↔ ∃! c : ℝ × ℝ × ℝ, x = 2*c.2.2 ∧ y = c.1 ∧ z = c.2.1 ∧ t = c.2.2 := by
  constructor
  · intro h
    refine ⟨(y,z,t),⟨h,rfl,rfl,rfl⟩,?_⟩
    rintro ⟨a,b,c⟩ ⟨_,ha,hb,hc⟩
    dsimp at ha hb hc
    rw [ha,hb,hc]
  · rintro ⟨⟨a,b,c⟩,⟨hx,_,_,ht⟩,_⟩
    exact hx.trans (congrArg (fun r : ℝ => 2*r) ht.symm)

/-- Review 1.1(b). The free coordinates are y and z. -/
theorem review01b (x y z t : ℝ) :
    (x+y+z = 0 ∧ z+t = 0) ↔ x = -y-z ∧ t = -z := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

/-- Review 1.3(b). Zero belongs to the intersection. -/
theorem review03b {V : Type*} [AddCommGroup V] [Module ℝ V] (S T : Submodule ℝ V) :
    (0 : V) ∈ S ⊓ T := ⟨S.zero_mem,T.zero_mem⟩

/-- Review 1.3(e). Independent columns remain independent upon squaring. -/
theorem review03e {K n : Type*} [Field K] [Fintype n] (A : Matrix n n K)
    (h : LinearIndependent K A.col) : LinearIndependent K (A*A).col := by
  have hi := Matrix.mulVec_injective_iff.mpr h
  apply Matrix.mulVec_injective_iff.mp
  intro x y hxy
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
  exact hi (hi hxy)

/-- Review 1.4. The echelon matrix has its pivots in columns 1 and 3. -/
theorem review04 :
    (!![1, 0, 0; 1, 1, 0; 2, 3, 1] : Matrix (Fin 3) (Fin 3) ℚ) *
      (!![1, 2, 0, 2, 1; -1, -2, 1, 1, 0; 1, 2, -3, -7, -2] : Matrix (Fin 3) (Fin 5) ℚ) =
      !![1, 2, 0, 2, 1; 0, 0, 1, 3, 1; 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Review 1.5. Nullspace coordinates of the rectangular matrix B. -/
theorem review05_B (x y z t : ℝ) :
    (z+2*t = 0 ∧ x+y+z = 0) ↔ z = -2*t ∧ x = 2*t-y := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

end Strang.Chapter02Review
