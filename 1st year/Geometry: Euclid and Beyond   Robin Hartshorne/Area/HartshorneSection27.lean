import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.NumberTheory.Niven

/-! # Hartshorne §27 — Hilbert's Third Problem

The rational tensor model for edge data: lengths are tensored with angle
classes modulo rational multiples of π. We verify edge calculations and
the simple-tensor obstruction. The geometric dissection theorem is outside
these algebraic certificates.
-/
namespace Hartshorne.Area.Section27
open scoped TensorProduct

abbrev PiLine : Submodule ℚ ℝ := Submodule.span ℚ {Real.pi}
abbrev Angle := ℝ ⧸ PiLine
abbrev Dehn := ℝ ⊗[ℚ] Angle

noncomputable def edge (length angle : ℝ) : Dehn := length ⊗ₜ[ℚ] PiLine.mkQ angle

theorem edge_angle_add (l a b : ℝ) : edge l (a+b) = edge l a + edge l b := by
  simp [edge,TensorProduct.tmul_add]

theorem edge_length_add (l m a : ℝ) : edge (l+m) a = edge l a + edge m a := by
  simp [edge,TensorProduct.add_tmul]

theorem quotient_zero_of_mem (a : ℝ) (h : a ∈ PiLine) : PiLine.mkQ a = 0 := by
  have he : a ∈ LinearMap.ker PiLine.mkQ := by rwa [Submodule.ker_mkQ]
  exact LinearMap.mem_ker.mp he

theorem edge_pi (l : ℝ) : edge l Real.pi = 0 := by
  rw [edge, quotient_zero_of_mem Real.pi (Submodule.subset_span (by simp))]
  simp

/-- Example 27.1.1. A right angle contributes zero, so all twelve cube
edges contribute zero. -/
theorem cube_edges (a : ℝ) : 12 • edge a (Real.pi/2) = 0 := by
  have h : Real.pi/2 ∈ PiLine := by
    have he := PiLine.smul_mem (1/2:ℚ) (Submodule.subset_span (by simp : Real.pi ∈ ({Real.pi} : Set ℝ)))
    change ((1/2:ℚ):ℝ)*Real.pi ∈ PiLine at he
    convert he using 1
    push_cast
    ring
  simp [edge,quotient_zero_of_mem _ h]

/-- The vertical edges of a right triangular prism cancel by the angle sum. -/
theorem prism_vertical_edges (h a b c : ℝ) (hs : a+b+c = Real.pi) :
    edge h a+edge h b+edge h c = 0 := by
  rw [← edge_angle_add, ← edge_angle_add, hs, edge_pi]

/-- Lemma 27.4 in the rational tensor model. A nonzero length and an
angle outside the rational π-line give a nonzero simple tensor. -/
theorem edge_nonzero (l a : ℝ) (hl : l ≠ 0) (ha : a ∉ PiLine) :
    edge l a ≠ 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hl
  intro h
  have he := congrArg (fun z : Dehn =>
    TensorProduct.lid ℚ Angle (TensorProduct.map f (LinearMap.id : Angle →ₗ[ℚ] Angle) z)) h
  have hz : PiLine.mkQ a = 0 := by
    simpa [edge,hf] using he
  apply ha
  have hh : a ∈ LinearMap.ker PiLine.mkQ := LinearMap.mem_ker.mpr hz
  rwa [Submodule.ker_mkQ] at hh

theorem edge_vanishes_iff (l a : ℝ) :
    edge l a = 0 ↔ l = 0 ∨ a ∈ PiLine := by
  constructor
  · intro he
    by_cases hl : l = 0
    · exact Or.inl hl
    · right
      by_contra ha
      exact edge_nonzero l a hl ha he
  · rintro (rfl | ha)
    · simp [edge]
    · simp [edge,quotient_zero_of_mem _ ha]

/-- The uniform contribution of six edges is nonzero under the angle
hypothesis used for the regular tetrahedron. -/
theorem six_equal_edges_nonzero (l a : ℝ) (hl : l ≠ 0) (ha : a ∉ PiLine) :
    edge (6*l) a ≠ 0 := by
  apply edge_nonzero _ _ _ ha
  exact mul_ne_zero (by norm_num) hl

/-- Niven's theorem verifies the angle hypothesis for the regular
tetrahedron: its interior dihedral angle has cosine 1/3. -/
theorem tetrahedral_angle_not_rational_pi (a : ℝ) (hcos : Real.cos a = 1/3) :
    a ∉ PiLine := by
  intro ha
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp ha
  have hr : a = (q:ℝ)*Real.pi := hq.symm
  have h := niven ⟨q,hr⟩ ⟨(1/3:ℚ),by simpa using hcos⟩
  rw [hcos] at h
  norm_num at h

/-- A cube and the regular tetrahedral edge datum have different values. -/
theorem tetrahedron_cube_distinct (l c a : ℝ) (hl : l ≠ 0) (hcos : Real.cos a = 1/3) :
    edge (6*l) a ≠ 12 • edge c (Real.pi/2) := by
  rw [cube_edges]
  exact six_equal_edges_nonzero l a hl (tetrahedral_angle_not_rational_pi a hcos)

end Hartshorne.Area.Section27
