import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Tactic.Linarith

/-! # Hartshorne §18 — Non-Archimedean Geometry
An eventual-order calculation for the rational-function example, and a
separate concrete non-Archimedean witness in Mathlib's hyperreal field.
-/
namespace Hartshorne.Fields.Section18

/-- The eventual-order comparison behind Proposition 18.1:
the function t is eventually larger than every constant n. -/
theorem indeterminate_dominates_constant (n : ℕ) :
    ∃ b : ℝ, ∀ t : ℝ, b < t → (n : ℝ) < t := ⟨n, fun _ h => h⟩

/-- The infinite hyperreal gives an explicit pair of positive segment
lengths that fail the Archimedean comparison. -/
theorem hyperreal_counterexample :
    ∃ a b : Hyperreal, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, (n : Hyperreal)*a < b := by
  refine ⟨1,Hyperreal.omega,zero_lt_one,Hyperreal.omega_pos,fun n => ?_⟩
  simpa using Hyperreal.coe_lt_omega (n : ℝ)

/-- Exercise 18.1. All thirteen expressions in increasing order.
The bound t>10 certifies the comparisons in the eventual ordering. -/
theorem exercise01_order {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t : K) (ht : 10 < t) :
    0 < 1/(t+1) ∧ 1/(t+1) < 1/t ∧ 1/t < (t-1)/(t+1) ∧
      (t-1)/(t+1) < 1 ∧ (1:K) < 5 ∧ 5 < t/2 ∧ t/2 < t-1 ∧
      t-1 < t ∧ t < t+1/t ∧ t+1/t < t+1 ∧ t+1 < t^2-t ∧ t^2-t < t^2-1 := by
  have hp : 0 < t := by linarith
  have hq : 0 < t+1 := by linarith
  have hi : 0 < 1/t := div_pos zero_lt_one hp
  have hj : 1/t < 1 := (div_lt_iff₀ hp).2 (by linarith)
  refine ⟨div_pos zero_lt_one hq,one_div_lt_one_div_of_lt hp (by linarith),?_,
    (div_lt_iff₀ hq).2 (by linarith),by norm_num,by linarith,by linarith,
    by linarith,by linarith,by linarith,?_,by linarith⟩
  · apply (div_lt_div_iff₀ hp hq).2
    nlinarith [mul_pos hp (show 0 < t-3 by linarith)]
  · nlinarith [mul_pos hp (show 0 < t-3 by linarith)]

end Hartshorne.Fields.Section18
