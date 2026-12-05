import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §19 — Addition and Multiplication of Line Segments

Cartesian certificates for the operations underlying segment arithmetic.
Lengths are represented by positive scalars on a chosen unit axis.
-/
namespace Hartshorne.Segments.Section19

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Laying off consecutive segment lengths on an oriented line gives their sum. -/
theorem segment_addition (o a b : K) :
    ∃! c : K, c-(o+a) = b := by
  refine ⟨o+(a+b),by ring,?_⟩
  intro c hc
  linarith

/-- The product construction in Proposition 19.2. A horizontal base b
and a slope a determine a unique positive height. -/
theorem segment_product (a b : K) (ha : 0 < a) (hb : 0 < b) :
    ∃! h : K, 0 < h ∧ h/b = a := by
  refine ⟨a*b, ⟨mul_pos ha hb, (div_eq_iff hb.ne').2 rfl⟩, ?_⟩
  rintro h ⟨_,he⟩
  exact (div_eq_iff hb.ne').1 he

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Exercise 19.4, Cartesian recovery of the scalar operations.
The nonzero base hypothesis is needed to read the slope as a quotient. -/
theorem exercise04_recover_operations (a b s p : K) (hb : b ≠ 0) :
    (s-a = b ∧ p/b = a) ↔ s = a+b ∧ p = a*b := by
  rw [div_eq_iff hb, sub_eq_iff_eq_add, add_comm b a]

/-- Proposition 19.2(5). The inverse construction is the unique
positive base for which the height on the slope-a line is 1. -/
theorem segment_inverse (a : K) (ha : 0 < a) :
    ∃! b : K, 0 < b ∧ a*b = 1 := by
  refine ⟨a⁻¹,⟨inv_pos.mpr ha,mul_inv_cancel₀ ha.ne'⟩,?_⟩
  rintro b ⟨_,hb⟩
  exact mul_left_cancel₀ ha.ne' (hb.trans (mul_inv_cancel₀ ha.ne').symm)

end Hartshorne.Segments.Section19
