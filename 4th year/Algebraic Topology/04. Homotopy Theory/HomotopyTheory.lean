import Mathlib.Topology.Homotopy.HomotopyGroup

/-! # Hatcher, Algebraic Topology, Chapter 4: Homotopy Theory -/

open ContinuousMap
open scoped Topology.Homotopy Topology
namespace Hatcher.Chapter04

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X}

/-- Section 4.1, Exercise 1. Concatenations in distinct directions interchange. -/
theorem interchange [DecidableEq N] {i j : N} (h : i ≠ j)
    (a b c d : Ω^ N X x) :
    GenLoop.transAt j (GenLoop.transAt i a b) (GenLoop.transAt i c d) =
      GenLoop.transAt i (GenLoop.transAt j a c) (GenLoop.transAt j b d) :=
  GenLoop.transAt_distrib h.symm a b c d

/-- Section 4.1, Exercise 1. The choice of concatenation axis disappears
after passing to relative homotopy classes. -/
theorem axes_homotopic [DecidableEq N] (i j : N) (a b : Ω^ N X x) :
    GenLoop.Homotopic (GenLoop.transAt i a b) (GenLoop.transAt j a b) :=
  Quotient.exact (HomotopyGroup.transAt_indep j a b)

/-- Section 4.1, Exercise 1. The higher homotopy groups are abelian. -/
theorem higher_homotopy_comm (n : ℕ) (a b : π_ (n + 2) X x) : a * b = b * a :=
  mul_comm _ _

/-- Postcomposition of a generalized loop with a continuous map. -/
def postcomposeLoop (f : C(X, Y)) (p : Ω^ N X x) : Ω^ N Y (f x) :=
  ⟨f.comp p.val, fun t ht ↦ congrArg f (GenLoop.boundary p t ht)⟩

/-- Section 4.1. The induced map on homotopy classes of based cube maps. -/
def induced (f : C(X, Y)) : HomotopyGroup N X x → HomotopyGroup N Y (f x) :=
  Quotient.map (postcomposeLoop f) (fun _ _ h ↦ ContinuousMap.HomotopicRel.comp_continuousMap h f)

/-- The induced maps compose. -/
theorem induced_comp (f : C(X, Y)) (g : C(Y, Z)) (p : HomotopyGroup N X x) :
    induced (g.comp f) p = induced g (induced f p) := by
  induction p using Quotient.inductionOn
  rfl

/-- The identity induces the identity on based homotopy classes. -/
theorem induced_id (p : HomotopyGroup N X x) : induced (ContinuousMap.id X) p = p := by
  induction p using Quotient.inductionOn
  rfl

/-- Section 4.1. Degree zero records path components. -/
def pathComponents (x : X) : π_ 0 X x ≃ ZerothHomotopy X :=
  HomotopyGroup.pi0EquivZerothHomotopy

end Hatcher.Chapter04
