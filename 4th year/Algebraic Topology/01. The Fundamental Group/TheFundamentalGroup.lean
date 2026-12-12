import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Hatcher, Algebraic Topology, Chapter 1: The Fundamental Group -/

open CategoryTheory
namespace Hatcher.Chapter01

universe u
variable {X : Type u} [TopologicalSpace X]

attribute [local instance] Path.Homotopic.setoid

/-- Section 1.1, Exercise 1. Cancel the common right-hand path class using the
groupoid inverse. -/
theorem path_cancel_right {x y z : X} {p₀ p₁ : Path x y} {q₀ q₁ : Path y z}
    (hpq : (p₀.trans q₀).Homotopic (p₁.trans q₁)) (hq : q₀.Homotopic q₁) :
    p₀.Homotopic p₁ := by
  let a := FundamentalGroupoid.mk x
  let b := FundamentalGroupoid.mk y
  let c := FundamentalGroupoid.mk z
  let P₀ : a ⟶ b := ⟦p₀⟧
  let P₁ : a ⟶ b := ⟦p₁⟧
  let Q₀ : b ⟶ c := ⟦q₀⟧
  let Q₁ : b ⟶ c := ⟦q₁⟧
  have he : P₀ ≫ Q₀ = P₁ ≫ Q₁ := by
    change (⟦p₀.trans q₀⟧ : Path.Homotopic.Quotient x z) = ⟦p₁.trans q₁⟧
    exact Quotient.sound hpq
  rw [show Q₀ = Q₁ from Quotient.sound hq] at he
  exact Quotient.exact ((cancel_mono Q₁).mp he)

/-- The corresponding cancellation law for a common left-hand path. -/
theorem path_cancel_left {x y z : X} {p₀ p₁ : Path x y} {q₀ q₁ : Path y z}
    (hpq : (p₀.trans q₀).Homotopic (p₁.trans q₁)) (hp : p₀.Homotopic p₁) :
    q₀.Homotopic q₁ := by
  let a := FundamentalGroupoid.mk x
  let b := FundamentalGroupoid.mk y
  let c := FundamentalGroupoid.mk z
  let P₀ : a ⟶ b := ⟦p₀⟧
  let P₁ : a ⟶ b := ⟦p₁⟧
  let Q₀ : b ⟶ c := ⟦q₀⟧
  let Q₁ : b ⟶ c := ⟦q₁⟧
  have he : P₀ ≫ Q₀ = P₁ ≫ Q₁ := by
    change (⟦p₀.trans q₀⟧ : Path.Homotopic.Quotient x z) = ⟦p₁.trans q₁⟧
    exact Quotient.sound hpq
  rw [show P₀ = P₁ from Quotient.sound hp] at he
  exact Quotient.exact ((cancel_epi P₁).mp he)

/-- Section 1.1, Exercise 2. The basepoint-change isomorphism depends only on
the endpoint-preserving homotopy class of the path. -/
theorem basepoint_change_homotopic {x y : X} {p q : Path x y} (h : p.Homotopic q) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p =
      FundamentalGroup.fundamentalGroupMulEquivOfPath q := by
  exact congrArg (fun k : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y ↦
    Aut.autMulEquivOfIso (asIso k)) (Quotient.sound h)

/-- Section 1.1. A path-connected space has isomorphic fundamental groups
at any two basepoints. -/
noncomputable def changeBasepoint [PathConnectedSpace X] (x y : X) :
    FundamentalGroup X x ≃* FundamentalGroup X y :=
  FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y

/-- Section 1.1. Every loop in a simply connected space is homotopic to the
constant loop with the same basepoint. -/
theorem loop_homotopic_constant [SimplyConnectedSpace X] {x : X} (p : Path x x) :
    p.Homotopic (Path.refl x) :=
  SimplyConnectedSpace.paths_homotopic _ _

/-- A path-connected space is simply connected if every based loop is
nullhomotopic through based loops. -/
theorem simply_connected_of_based_loops [PathConnectedSpace X]
    (h : ∀ (x : X) (p : Path x x), p.Homotopic (Path.refl x)) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, ?_⟩
  intro x y p q
  let a := FundamentalGroupoid.mk x
  let b := FundamentalGroupoid.mk y
  let P : a ⟶ b := ⟦p⟧
  let Q : a ⟶ b := ⟦q⟧
  let R : b ⟶ a := ⟦q.symm⟧
  have he : P ≫ R = Q ≫ R := by
    change (⟦p.trans q.symm⟧ : Path.Homotopic.Quotient x x) = ⟦q.trans q.symm⟧
    exact Quotient.sound ((h x (p.trans q.symm)).trans (h x (q.trans q.symm)).symm)
  exact Quotient.exact ((cancel_mono R).mp he)

end Hatcher.Chapter01
