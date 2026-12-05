import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Apostol, Calculus II, Chapter 7 — Linear systems
Cayley–Hamilton, the difference of forced solutions, and the contraction principle.
-/

namespace Apostol.Chapter07.Systems

open Polynomial

theorem cayley_hamilton {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι F) : aeval A A.charpoly = 0 := A.aeval_self_charpoly

/-- The difference of two solutions driven by the same forcing is homogeneous. -/
theorem difference_of_forced_solutions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (Y Z Q : ℝ → E) (t : ℝ)
    (hY : HasDerivAt Y (A t (Y t) + Q t) t)
    (hZ : HasDerivAt Z (A t (Z t) + Q t) t) :
    HasDerivAt (fun s => Y s - Z s) (A t (Y t - Z t)) t := by
  simpa only [add_sub_add_right_eq_sub, map_sub] using hY.sub hZ

theorem contraction_unique_fixed_point {E : Type*} [MetricSpace E] [CompleteSpace E]
    [Nonempty E] (f : E → E) (k : NNReal) (h : ContractingWith k f) :
    ∃! x : E, f x = x :=
  ⟨ContractingWith.fixedPoint f h, h.fixedPoint_isFixedPt, fun _ hx => h.fixedPoint_unique hx⟩

end Apostol.Chapter07.Systems
