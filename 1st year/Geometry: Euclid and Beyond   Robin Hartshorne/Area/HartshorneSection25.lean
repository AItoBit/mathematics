import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Hartshorne §25 — Quadratura Circuli
Quadratrix coordinates, two polygonal area computations, and the
numerical exhaustion implication of a uniform halving estimate.
-/
namespace Hartshorne.Area.Section25
open Filter
open scoped Topology

/-- Exercise 25.1(a). Equal-time angular and vertical motion determines
the quadratrix coordinates when the slope is nonzero. -/
theorem exercise01_quadratrix (x y θ : ℝ) (h : Real.tan θ ≠ 0)
    (hy : y = 2*θ/Real.pi) (hr : y = x*Real.tan θ) :
    x = 2*θ/(Real.pi*Real.tan θ) := by
  apply (eq_div_iff (mul_ne_zero Real.pi_ne_zero h)).2
  calc
    x*(Real.pi*Real.tan θ) = y*Real.pi := by rw [hr]; ring
    _ = 2*θ := by rw [hy, div_mul_cancel₀ _ Real.pi_ne_zero]

noncomputable def inscribedArea (n : ℕ) : ℝ :=
  (n:ℝ)/2 * Real.sin (2*Real.pi/n)

/-- Exercise 25.2(a), the first two regular polygons in the list. -/
theorem exercise02_hexagon_dodecagon :
    inscribedArea 6 = 3*Real.sqrt 3/2 ∧ inscribedArea 12 = 3 := by
  unfold inscribedArea
  norm_num
  rw [show 2*Real.pi/6 = Real.pi/3 by ring,
    show 2*Real.pi/12 = Real.pi/6 by ring,
    Real.sin_pi_div_three,Real.sin_pi_div_six]
  constructor <;> ring

/-- If each refinement bounds the next area gap by half of the current one, it
can be made smaller than any positive tolerance. -/
theorem halving_exhaustion (gap : ℕ → ℝ)
    (h : ∀ n, gap (n+1) ≤ gap n/2) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, gap n < ε := by
  have hb (n : ℕ) : gap n ≤ gap 0*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      linarith only [h n,ih]
  have hc : Tendsto (fun n : ℕ => gap 0*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |(1/2:ℝ)| < 1 by norm_num)).const_mul (gap 0)
  obtain ⟨n,hn⟩ := (hc.eventually (gt_mem_nhds hε)).exists
  exact ⟨n,(hb n).trans_lt hn⟩

end Hartshorne.Area.Section25
