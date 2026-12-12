import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Connected.PathConnected

/-! # Hatcher, Algebraic Topology, Chapter 3: Cohomology -/

namespace Hatcher.Chapter03

variable {A B C G : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup G]

/-- Section 3.1. The coboundary is precomposition with the chain boundary. -/
def coboundary (d : B →+ A) (φ : A →+ G) : B →+ G := φ.comp d

/-- The equation ∂∂ = 0 dualizes to δδ = 0. -/
theorem coboundary_squared (d₁ : B →+ A) (d₂ : C →+ B) (h : d₁.comp d₂ = 0)
    (φ : A →+ G) : coboundary d₂ (coboundary d₁ φ) = 0 := by
  ext x
  have hz : d₁ (d₂ x) = 0 := DFunLike.congr_fun h x
  change φ (d₁ (d₂ x)) = 0
  rw [hz, map_zero]

/-- Precomposition reverses the order of composition. -/
theorem pullback_comp (f : A →+ B) (g : B →+ C) (φ : C →+ G) :
    φ.comp (g.comp f) = (φ.comp g).comp f := rfl

/-- Pullback commutes with coboundary for a commutative square of boundaries. -/
theorem pullback_coboundary {D : Type*} [AddCommGroup D]
    (dX : B →+ A) (dY : D →+ C) (f₀ : A →+ C) (f₁ : B →+ D)
    (h : f₀.comp dX = dY.comp f₁) (φ : C →+ G) :
    coboundary dX (φ.comp f₀) = (coboundary dY φ).comp f₁ := by
  change φ.comp (f₀.comp dX) = φ.comp (dY.comp f₁)
  rw [h]

/-- Section 3.1, Exercise 8(c), algebraic step. A split surjection identifies its
domain with the product of its codomain and its kernel. -/
def splitting (p : B →+ A) (s : A →+ B) (hs : ∀ a, p (s a) = a) :
    B ≃+ A × p.ker where
  toFun b := (p b, ⟨b - s (p b), by
    change p (b - s (p b)) = 0
    rw [map_sub, hs, sub_self]⟩)
  invFun q := s q.1 + q.2.val
  left_inv b := by
    change s (p b) + (b - s (p b)) = b
    abel
  right_inv := by
    rintro ⟨a, ⟨b, hb⟩⟩
    have hb' : p b = 0 := hb
    have hp : p (s a + b) = a := by rw [map_add, hs, hb', add_zero]
    apply Prod.ext hp
    exact Subtype.ext (show s a + b - s (p (s a + b)) = b by rw [hp]; abel)
  map_add' b c := by
    apply Prod.ext (p.map_add b c)
    apply Subtype.ext
    change b + c - s (p (b + c)) = (b - s (p b)) + (c - s (p c))
    rw [map_add, map_add]
    abel

/-- Section 3.1, Exercise 3. Multiplication by two in Z/4 has image equal
to kernel, the repeating step of the free resolution. -/
theorem zmod_four_periodic_exact (x : ZMod 4) :
    (2 : ZMod 4) * x = 0 ↔ ∃ y : ZMod 4, 2 * y = x := by
  revert x
  decide

/-- After applying Hom(-, Z/2), the repeated multiplication-by-two differential
vanishes. -/
theorem zmod_four_resolution_dual_zero (φ : ZMod 4 →+ ZMod 2) (x : ZMod 4) :
    φ (2 * x) = 0 := by
  rw [two_mul, map_add]
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  exact h _

section PathCochains

variable {X : Type*} [TopologicalSpace X]
variable (φ : ∀ {a b : X}, Path a b → G)
variable (hadd : ∀ {a b c : X} (p : Path a b) (q : Path b c),
  φ (p.trans q) = φ p + φ q)

include hadd in
/-- Section 3.1, Exercise 5(d), using the cocycle's path-additivity property.
On a path-connected space an endpoint-dependent additive path cochain is a
coboundary. -/
theorem endpoint_cochain_is_coboundary [PathConnectedSpace X] (base : X)
    (hendpoint : ∀ {a b : X} (p q : Path a b), φ p = φ q) :
    ∃ u : X → G, ∀ {a b : X} (p : Path a b), φ p = u b - u a := by
  let q (a : X) := PathConnectedSpace.somePath base a
  refine ⟨fun a ↦ φ (q a), ?_⟩
  intro a b p
  have h := hendpoint ((q a).trans p) (q b)
  rw [hadd] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

end PathCochains

end Hatcher.Chapter03
