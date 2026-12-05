import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Hartshorne §6 — Axioms of Incidence
Selected parts of Exercise 6.2, in the Cartesian plane over a field.
A line is a linear equation with nonzero normal, up to equality of point sets.
-/
namespace Hartshorne.Hilbert.Section06

structure Line (K : Type*) [Field K] where
  a : K
  b : K
  c : K
  normal_ne_zero : a ≠ 0 ∨ b ≠ 0

def On {K : Type*} [Field K] (L : Line K) (p : K × K) : Prop :=
  L.a*p.1 + L.b*p.2 = L.c

/-- Any distinct points determine a line, given by their perpendicular normal. -/
theorem line_through {K : Type*} [Field K] (p q : K × K) (h : p ≠ q) :
    ∃ L : Line K, On L p ∧ On L q := by
  have hn : q.2-p.2 ≠ 0 ∨ p.1-q.1 ≠ 0 := by
    by_contra he
    push_neg at he
    exact h (Prod.ext (sub_eq_zero.mp he.2) (sub_eq_zero.mp he.1).symm)
  refine ⟨⟨q.2-p.2,p.1-q.1,(q.2-p.2)*p.1+(p.1-q.1)*p.2,hn⟩,rfl,?_⟩
  unfold On
  ring

/-- Two lines with independent normals meet in a unique point. -/
theorem independent_lines_meet {K : Type*} [Field K] (L M : Line K)
    (h : L.a*M.b-L.b*M.a ≠ 0) :
    ∃! p : K × K, On L p ∧ On M p := by
  let d := L.a*M.b-L.b*M.a
  let x := (L.c*M.b-L.b*M.c)/d
  let y := (L.a*M.c-L.c*M.a)/d
  refine ⟨(x,y),⟨?_,?_⟩,?_⟩
  · unfold On
    dsimp [x,y,d]
    field_simp
    ring
  · change M.a*x+M.b*y = M.c
    apply mul_right_cancel₀ h
    rw [add_mul, mul_assoc, mul_assoc]
    have hx : x*d = L.c*M.b-L.b*M.c := div_mul_cancel₀ _ h
    have hy : y*d = L.a*M.c-L.c*M.a := div_mul_cancel₀ _ h
    change M.a*(x*d)+M.b*(y*d) = M.c*d
    rw [hx,hy]
    dsimp only [d]
    ring
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    change L.a*u+L.b*v = L.c at hu
    change M.a*u+M.b*v = M.c at hv
    apply Prod.ext
    · change u = x
      apply (eq_div_iff h).2
      linear_combination M.b*hu - L.b*hv
    · change v = y
      apply (eq_div_iff h).2
      linear_combination L.a*hv - M.a*hu

/-- The translate with the same normal through an external point is disjoint. -/
theorem parallel_translate {K : Type*} [Field K] (L : Line K)
    (p : K × K) (hp : ¬ On L p) :
    ∃ M : Line K, M.a = L.a ∧ M.b = L.b ∧ On M p ∧
      ∀ q, On M q → ¬ On L q := by
  refine ⟨⟨L.a,L.b,L.a*p.1+L.b*p.2,L.normal_ne_zero⟩,rfl,rfl,rfl,?_⟩
  intro q hq hL
  exact hp (hq.symm.trans hL)

end Hartshorne.Hilbert.Section06
