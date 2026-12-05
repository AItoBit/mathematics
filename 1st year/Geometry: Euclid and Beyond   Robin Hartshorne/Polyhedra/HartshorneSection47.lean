import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.NormNum

/-! # Hartshorne §47 — Symmetry groups of polyhedra

Orders of the permutation group models A₄, S₄, A₅ for the rotation groups.
The identifications with geometric rotations are separate from these order computations.
-/

namespace Hartshorne.Section47

theorem tetrahedral_rotation_model_order :
    Fintype.card (alternatingGroup (Fin 4)) = 12 := by
  rw [card_alternatingGroup]
  decide

theorem octahedral_rotation_model_order :
    Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  norm_num [Fintype.card_perm, Nat.factorial]

theorem icosahedral_rotation_model_order :
    Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup]
  decide

/-- In the tetrahedral vertex metric, every permutation preserves the common
edge length. This is the finite metric step in Proposition 47.1. -/
theorem tetrahedral_vertex_permutation_isometry {D : Type*}
    (dist : Fin 4 → Fin 4 → D) (zero edge : D)
    (hdiag : ∀ x, dist x x = zero) (hedge : ∀ x y, x ≠ y → dist x y = edge)
    (σ : Equiv.Perm (Fin 4)) (x y : Fin 4) :
    dist (σ x) (σ y) = dist x y := by
  by_cases h : x = y
  · subst y
    rw [hdiag, hdiag]
  · rw [hedge _ _ (fun h' => h (σ.injective h')), hedge _ _ h]

end Hartshorne.Section47
