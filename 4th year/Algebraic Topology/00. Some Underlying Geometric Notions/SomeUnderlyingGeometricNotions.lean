import Mathlib.Topology.Homotopy.Contractible

/-! # Hatcher, Algebraic Topology, Chapter 0: Some Underlying Geometric Notions -/

open ContinuousMap
open scoped unitInterval

namespace Hatcher.Chapter00

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Exercise 3(b). Homotopy is an equivalence relation on continuous maps. -/
theorem homotopic_equivalence : Equivalence (Homotopic (X := X) (Y := Y)) :=
  ⟨Homotopic.refl, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

/-- Exercise 3(c). A homotopy transports a homotopy inverse to the other map. -/
def replaceByHomotopic (e : X ≃ₕ Y) {f : C(X, Y)} (h : f.Homotopic e.toFun) : X ≃ₕ Y where
  toFun := f
  invFun := e.invFun
  left_inv := (h.hcomp (Homotopic.refl _)).trans e.left_inv
  right_inv := ((Homotopic.refl _).hcomp h).trans e.right_inv

/-- Exercise 4. A weak deformation retraction induces a homotopy equivalence
whose forward map is the subspace inclusion. -/
def weakDeformationEquiv (A : Set X) {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f)
    (hend : ∀ x, f x ∈ A) (hstay : ∀ (t : I) (a : A), H (t, a.val) ∈ A) :
    A ≃ₕ X where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  invFun := ⟨fun x ↦ ⟨f x, hend x⟩, f.continuous.subtype_mk _⟩
  left_inv := ⟨({
    toFun := fun p ↦ ⟨H (p.1, p.2.val), hstay p.1 p.2⟩
    continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun a ↦ Subtype.ext (H.apply_zero a.val)
    map_one_left := fun a ↦ Subtype.ext (H.apply_one a.val)
  } : (ContinuousMap.id A).Homotopy
    ((⟨fun x ↦ ⟨f x, hend x⟩, f.continuous.subtype_mk _⟩ : C(X, A)).comp
      ⟨Subtype.val, continuous_subtype_val⟩)).symm⟩
  right_inv := ⟨H.symm⟩

/-- Exercise 9. A retract of a contractible space is contractible. -/
theorem retract_contractible [ContractibleSpace X] (i : C(Y, X)) (r : C(X, Y))
    (h : r.comp i = ContinuousMap.id Y) : ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic, ← h]
  exact ((id_nullhomotopic X).comp_left i).comp_right r

/-- Exercise 10. A contractible domain makes every outgoing continuous map nullhomotopic. -/
theorem contractible_iff_outgoing_null :
    ContractibleSpace X ↔ ∀ (Z : Type u) [TopologicalSpace Z] (f : C(X, Z)), f.Nullhomotopic := by
  constructor
  · intro h Z _ f
    exact (id_nullhomotopic X).comp_right f
  · intro h
    exact (contractible_iff_id_nullhomotopic X).mpr (h X (ContinuousMap.id X))

/-- Exercise 10. A contractible codomain makes every incoming continuous map nullhomotopic. -/
theorem contractible_iff_incoming_null :
    ContractibleSpace X ↔ ∀ (Z : Type u) [TopologicalSpace Z] (f : C(Z, X)), f.Nullhomotopic := by
  constructor
  · intro h Z _ f
    exact (id_nullhomotopic X).comp_left f
  · intro h
    exact (contractible_iff_id_nullhomotopic X).mpr (h X (ContinuousMap.id X))

/-- Exercise 11, first assertion. A left and a right inverse up to homotopy
suffice even if they are initially given by different maps. -/
def equivOfTwoInverses (f : C(X, Y)) (g h : C(Y, X))
    (hr : (f.comp g).Homotopic (ContinuousMap.id Y))
    (hl : (h.comp f).Homotopic (ContinuousMap.id X)) : X ≃ₕ Y where
  toFun := f
  invFun := g
  left_inv := by
    have hgh : g.Homotopic h :=
      ((Homotopic.refl g).hcomp hl).symm.trans (hr.hcomp (Homotopic.refl h))
    exact ((Homotopic.refl f).hcomp hgh).trans hl
  right_inv := hr

/-- Exercise 11, general case. Homotopy equivalences on both composites
supply the two inverses up to homotopy of the middle map. -/
def equivOfEquivComposites (f : C(X, Y)) (g h : C(Y, X))
    (eR : Y ≃ₕ Y) (eL : X ≃ₕ X)
    (hr : eR.toFun = f.comp g) (hl : eL.toFun = h.comp f) : X ≃ₕ Y :=
  equivOfTwoInverses f (g.comp eR.invFun) (eL.invFun.comp h)
    (by simpa only [hr, ContinuousMap.comp_assoc] using eR.right_inv)
    (by simpa only [hl, ContinuousMap.comp_assoc] using eL.left_inv)

end Hatcher.Chapter00
