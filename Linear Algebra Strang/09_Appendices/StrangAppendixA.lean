import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel

/-! # Strang Appendix A — Intersection, Sum, and Product of Spaces
Fourth edition. Selected results and exercises on subspaces and products.
-/
namespace Strang.AppendixA
open scoped TensorProduct Kronecker Matrix

section Subspaces
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem dimension_identity [FiniteDimensional K V] (S T : Submodule K V) :
    Module.finrank K ↥(S ⊔ T) + Module.finrank K ↥(S ⊓ T) =
      Module.finrank K S + Module.finrank K T :=
  Submodule.finrank_sup_add_finrank_inf_eq S T

/-- Exercise 1. Dimension bounds when the ambient space has dimension 13. -/
theorem exercise01 [FiniteDimensional K V] (S T : Submodule K V)
    (hV : Module.finrank K V = 13) (hS : Module.finrank K S = 7)
    (hT : Module.finrank K T = 8) :
    2 ≤ Module.finrank K ↥(S ⊓ T) ∧ Module.finrank K ↥(S ⊓ T) ≤ 7 ∧
    8 ≤ Module.finrank K ↥(S ⊔ T) ∧ Module.finrank K ↥(S ⊔ T) ≤ 13 := by
  have h := dimension_identity S T
  have h₁ := Submodule.finrank_mono (inf_le_left : S ⊓ T ≤ S)
  have h₂ := Submodule.finrank_mono (le_sup_right : T ≤ S ⊔ T)
  have h₃ := Submodule.finrank_le (S ⊔ T)
  omega

/-- Exercise 6. Trivial intersection gives unique summands. -/
theorem direct_sum_unique (S T : Submodule K V) (h : S ⊓ T = ⊥)
    {v₁ v₂ w₁ w₂ : V} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S)
    (hw₁ : w₁ ∈ T) (hw₂ : w₂ ∈ T) (he : v₁+w₁ = v₂+w₂) :
    v₁ = v₂ ∧ w₁ = w₂ := by
  have hd : v₁-v₂ = w₂-w₁ := by
    calc
      v₁-v₂ = (v₁+w₁)-(v₂+w₁) := by abel
      _ = (v₂+w₂)-(v₂+w₁) := by rw [he]
      _ = w₂-w₁ := by abel
  have hz : v₁-v₂ ∈ S ⊓ T := ⟨S.sub_mem hv₁ hv₂, hd ▸ T.sub_mem hw₂ hw₁⟩
  have hv : v₁ = v₂ := sub_eq_zero.mp (by simpa [h] using hz)
  exact ⟨hv, add_left_cancel (hv ▸ he)⟩

theorem cartesian_dimension [FiniteDimensional K V] [FiniteDimensional K W] :
    Module.finrank K (V × W) = Module.finrank K V + Module.finrank K W :=
  Module.finrank_prod

theorem tensor_distributes (a b : V) (c : W) :
    (a+b) ⊗ₜ[K] c = a ⊗ₜ[K] c + b ⊗ₜ[K] c :=
  TensorProduct.add_tmul a b c

end Subspaces

/-- A counterexample to the rank-additivity claim as printed in exercise 8. -/
theorem exercise08_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℚ := 1
    (A+A).rank ≠ A.rank+A.rank := by
  dsimp only
  simp only [Matrix.rank_one, Fintype.card_fin]
  have h := Matrix.rank_le_width ((1 : Matrix (Fin 1) (Fin 1) ℚ)+1)
  omega

/-- Exercise 9. The vector (6,3,6) lies in both column spaces. -/
theorem exercise09_common_column :
    let A : Matrix (Fin 3) (Fin 2) ℚ := !![1,5;3,0;2,4]
    let B : Matrix (Fin 3) (Fin 2) ℚ := !![3,0;0,1;0,2]
    A *ᵥ ![1,1] = ![6,3,6] ∧ B *ᵥ ![2,3] = ![6,3,6] := by
  decide +kernel

/-- Exercise 10. Kronecker products preserve inverse certificates. -/
theorem exercise10 {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A Ai : Matrix m m R) (B Bi : Matrix n n R) (hA : A*Ai = 1) (hB : B*Bi = 1) :
    (A ⊗ₖ B)*(Ai ⊗ₖ Bi) = 1 := by
  rw [← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

end Strang.AppendixA
