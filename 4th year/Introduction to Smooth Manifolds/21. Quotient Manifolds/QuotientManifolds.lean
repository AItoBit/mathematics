import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Lee, Introduction to Smooth Manifolds, Chapter 21 -/

namespace Lee.Chapter21

/-- Orbit projections are open quotient maps. -/
theorem orbit_projection_open_quotient {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] :
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X)) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- Second countability descends to the orbit space. -/
theorem orbit_second_countable {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] [SecondCountableTopology X] :
    SecondCountableTopology (Quotient (MulAction.orbitRel G X)) :=
  ContinuousConstSMul.secondCountableTopology

/-- Problem 21-18, valid for any preconnected topological group. -/
theorem discrete_normal_commutes {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PreconnectedSpace G] (H : Subgroup G)
    [H.Normal] [DiscreteTopology H] (n : H) (g : G) :
    g * n.val = n.val * g := by
  let f : G → H := fun x ↦ ⟨x * n.val * x⁻¹, (inferInstance : H.Normal).conj_mem _ n.property x⟩
  have hc : Continuous f :=
    ((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk _
  have he : f g = f 1 := PreconnectedSpace.constant inferInstance hc
  have he' : g * n.val * g⁻¹ = n.val := by simpa [f] using congrArg Subtype.val he
  calc
    g * n.val = (g * n.val * g⁻¹) * g := by simp [mul_assoc]
    _ = n.val * g := by rw [he']

end Lee.Chapter21
