import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hartshorne §43 — Characterization of Hilbert planes

A normalization lemma in the real Poincaré model. Positive affine coordinate
changes preserve the upper half-plane and its distance invariant.
-/

namespace Hartshorne.Section43

structure UpperPoint where
  x : ℝ
  y : ℝ
  height_pos : 0 < y

def affine (s t : ℝ) (hs : 0 < s) (p : UpperPoint) : UpperPoint :=
  ⟨s * p.x + t, s * p.y, mul_pos hs p.height_pos⟩

/-- For curvature −1 this is the hyperbolic cosine of the distance. -/
noncomputable def coshDistance (p q : UpperPoint) : ℝ :=
  1 + ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2) / (2 * p.y * q.y)

theorem affine_preserves_coshDistance (s t : ℝ) (hs : 0 < s) (p q : UpperPoint) :
    coshDistance (affine s t hs p) (affine s t hs q) = coshDistance p q := by
  unfold coshDistance affine
  dsimp only
  have hp := p.height_pos.ne'
  have hq := q.height_pos.ne'
  have hs' := hs.ne'
  field_simp
  ring

theorem normalize_height_and_abscissa (p : UpperPoint) :
    ∃ (s t : ℝ) (hs : 0 < s), (affine s t hs p).x = 0 ∧ (affine s t hs p).y = 1 := by
  refine ⟨1 / p.y, -(1 / p.y * p.x), one_div_pos.mpr p.height_pos, ?_, ?_⟩
  · simp [affine]
  · simp [affine, p.height_pos.ne']

/-- Field isomorphisms preserve the equation of each boundary-centered circle. -/
theorem transport_semicircle {F K : Type*} [Field F] [Field K]
    (e : F ≃+* K) (x y center radius : F) :
    (x - center) ^ 2 + y ^ 2 = radius ^ 2 ↔
      (e x - e center) ^ 2 + (e y) ^ 2 = (e radius) ^ 2 := by
  rw [← map_sub, ← map_pow, ← map_pow, ← map_add, ← map_pow]
  exact e.injective.eq_iff.symm

end Hartshorne.Section43
