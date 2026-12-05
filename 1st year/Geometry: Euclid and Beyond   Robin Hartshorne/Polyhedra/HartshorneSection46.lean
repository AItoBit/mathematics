import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Hartshorne §46 — Semiregular and face-regular polyhedra

Incidence equations for rectification and for a uniform vertex figure (3,4,3,4).
-/

namespace Hartshorne.Section46

/-- In rectification, old edges become vertices, corners become edges, and old
vertices and old faces become faces. The resulting Euler count follows algebraically. -/
theorem rectification_euler (V E F newV newE newF : ℕ)
    (h : V + F = E + 2)
    (hv : newV = E) (he : newE = 2 * E) (hf : newF = V + F) :
    newV + newF = newE + 2 := by
  omega

/-- A vertex figure (3,4,3,4) has valence four and two incidences of each face type. -/
theorem cuboctahedron_counts (V E triangles squares : ℕ)
    (he : 4 * V = 2 * E) (ht : 3 * triangles = 2 * V)
    (hs : 4 * squares = 2 * V) (hEuler : V + triangles + squares = E + 2) :
    V = 12 ∧ E = 24 ∧ triangles = 8 ∧ squares = 6 := by
  omega

/-- A vertex figure (3,5,3,5) has valence four and two incidences of each face type. -/
theorem icosidodecahedron_counts (V E triangles pentagons : ℕ)
    (he : 4 * V = 2 * E) (ht : 3 * triangles = 2 * V)
    (hp : 5 * pentagons = 2 * V) (hEuler : V + triangles + pentagons = E + 2) :
    V = 30 ∧ E = 60 ∧ triangles = 20 ∧ pentagons = 12 := by
  omega

/-- With all face angles at least one third of a straight angle, strict convexity
forces at most five faces at each vertex. Angles are measured in units of π. -/
theorem vertex_valence_le_five (q : ℕ) (angleSum : ℚ)
    (hMin : (q : ℚ) / 3 ≤ angleSum) (hConvex : angleSum < 2) : q ≤ 5 := by
  by_contra! h
  have hq : (6 : ℚ) ≤ q := by exact_mod_cast h
  linarith

end Hartshorne.Section46
