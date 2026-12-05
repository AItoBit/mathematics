import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Hartshorne §12 — Euclidean Planes
Cartesian proofs of the circumcenter property and of the real Archimedean
property. The triangle has a vertex at the origin.
-/
namespace Hartshorne.Hilbert.Section12

/-- Exercise 12.1. A noncollinear triangle has a unique circumcenter,
characterized by two equal-distance linear equations. -/
theorem exercise01_circumcenter (a b c d : ℝ) (h : a*d-b*c ≠ 0) :
    ∃! p : ℝ × ℝ, p.1^2+p.2^2 = (p.1-a)^2+(p.2-b)^2 ∧
      p.1^2+p.2^2 = (p.1-c)^2+(p.2-d)^2 := by
  let e := (a^2+b^2)/2
  let f := (c^2+d^2)/2
  let x := (e*d-b*f)/(a*d-b*c)
  let y := (a*f-e*c)/(a*d-b*c)
  have h₁ : a*x+b*y = e := by
    dsimp [x,y]
    field_simp
    ring
  have h₂ : c*x+d*y = f := by
    apply mul_right_cancel₀ h
    rw [add_mul, mul_assoc, mul_assoc]
    have hx : x*(a*d-b*c) = e*d-b*f := div_mul_cancel₀ _ h
    have hy : y*(a*d-b*c) = a*f-e*c := div_mul_cancel₀ _ h
    rw [hx,hy]
    ring
  refine ⟨(x,y),⟨?_,?_⟩,?_⟩
  · dsimp
    dsimp [e] at h₁
    nlinarith only [h₁]
  · dsimp
    dsimp [f] at h₂
    nlinarith only [h₂]
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u^2+v^2 = (u-a)^2+(v-b)^2 at hu
    change u^2+v^2 = (u-c)^2+(v-d)^2 at hv
    have he : a*u+b*v = e := by dsimp [e]; nlinarith only [hu]
    have hf : c*u+d*v = f := by dsimp [f]; nlinarith only [hv]
    apply Prod.ext
    · change u = x
      apply (eq_div_iff h).2
      linear_combination d*he-b*hf
    · change v = y
      apply (eq_div_iff h).2
      linear_combination a*hf-c*he

/-- The real segment-length model satisfies Archimedes' axiom. -/
theorem archimedean_segments (a b : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, b < n*a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
  exact ⟨n,(div_lt_iff₀ ha).mp hn⟩

end Hartshorne.Hilbert.Section12
