import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Hartshorne §45 — Euler's and Cauchy's theorems

Euler's invariant for count data obtained by triangular attachments, and the
Gram-matrix identity behind edge-length rigidity of a tetrahedron.
-/

namespace Hartshorne.Section45

inductive TriangleAttachmentCounts : ℕ → ℕ → ℕ → Prop
  | triangle : TriangleAttachmentCounts 3 3 1
  | attachAlongOne {V E F} : TriangleAttachmentCounts V E F →
      TriangleAttachmentCounts (V + 1) (E + 2) (F + 1)
  | attachAlongTwo {V E F} : TriangleAttachmentCounts V E F →
      TriangleAttachmentCounts V (E + 1) (F + 1)

theorem disk_euler {V E F : ℕ} (h : TriangleAttachmentCounts V E F) :
    V + F = E + 1 := by
  induction h <;> omega

theorem cap_by_face {V E F : ℕ} (h : TriangleAttachmentCounts V E F) :
    V + (F + 1) = E + 2 := by
  have := disk_euler h
  omega

theorem triangulated_counts (V E F : ℕ) (hEuler : V + F = E + 2)
    (hEdges : 3 * F = 2 * E) :
    E + 6 = 3 * V ∧ F + 4 = 2 * V := by
  omega

theorem recover_dot_product (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    2 * (x₁*y₁ + x₂*y₂ + x₃*y₃) =
      (x₁^2 + x₂^2 + x₃^2) + (y₁^2 + y₂^2 + y₃^2) -
        ((x₁-y₁)^2 + (x₂-y₂)^2 + (x₃-y₃)^2) := by
  ring

/-- The double-counting contradiction in the all-edges-marked case of §45.5.
Here N counts edge incidences on nontriangular faces and T counts sign changes. -/
theorem all_edges_marked_impossible (V E F₃ Flarge N T : ℕ)
    (hEuler : V + F₃ + Flarge = E + 2) (hEdges : 2 * E = 3 * F₃ + N)
    (hLarge : 4 * Flarge ≤ N) (hVertices : 4 * V ≤ T)
    (hFaces : T ≤ 2 * F₃ + N) : False := by
  omega

end Hartshorne.Section45
