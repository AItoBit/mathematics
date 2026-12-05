import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-!
# Apostol, Calculus II, Chapter 9: constant-coefficient transport

Theorem 9.1 in directional form. By linearity, the derivative applied to
`(a, b)` is the weighted sum of the two coordinate partial derivatives.
-/

namespace Apostol.Chapter09.PDE

private def characteristic (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  b • ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem characteristic_apply (a b : ℝ) (p : ℝ × ℝ) :
    characteristic a b p = b * p.1 - a * p.2 := rfl

private theorem constant_along_characteristics {f : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf : Differentiable ℝ f) (h : ∀ p, fderiv ℝ f p (a, b) = 0)
    (p : ℝ × ℝ) (t : ℝ) : f (p + t • (a, b)) = f p := by
  have hline (s : ℝ) :
      HasDerivAt (fun r : ℝ => f (p + r • (a, b))) 0 s := by
    have hpath : HasDerivAt (fun r : ℝ => p + r • (a, b)) (a, b) s := by
      simpa using ((hasDerivAt_id s).smul_const (a, b)).const_add p
    have hd := (hf (p + s • (a, b))).hasFDerivAt.comp_hasDerivAt s hpath
    rw [h] at hd
    exact hd
  simpa using is_const_of_deriv_eq_zero (fun s => (hline s).differentiableAt)
    (fun s => (hline s).deriv) t 0

/-- The transport equation with nonzero direction has precisely the solutions
obtained by composing a differentiable profile with `(x,y) ↦ bx - ay`. -/
theorem transport_iff_profile {f : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf : Differentiable ℝ f) (hab : a ≠ 0 ∨ b ≠ 0) :
    (∀ p, fderiv ℝ f p (a, b) = 0) ↔
      ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ ∀ p, f p = g (b * p.1 - a * p.2) := by
  constructor
  · intro h
    let d := a ^ 2 + b ^ 2
    have hd : d ≠ 0 := by
      rcases hab with ha | hb
      · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b))
      · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb))
    let representative (z : ℝ) : ℝ × ℝ := (b * z / d, -(a * z) / d)
    have hr : Differentiable ℝ representative := by
      unfold representative
      fun_prop
    refine ⟨f ∘ representative, hf.comp hr, ?_⟩
    rintro ⟨x, y⟩
    let z := b * x - a * y
    let t := (a * x + b * y) / d
    change f (x, y) = f (representative z)
    have hp : representative z + t • (a, b) = (x, y) := by
      apply Prod.ext
      · change b * z / d + t * a = x
        dsimp [z, t]
        field_simp [hd]
        dsimp [d]
        ring
      · change -(a * z) / d + t * b = y
        dsimp [z, t]
        field_simp [hd]
        dsimp [d]
        ring
    rw [← hp]
    exact constant_along_characteristics hf h (representative z) t
  · rintro ⟨g, hg, heq⟩ p
    let L := characteristic a b
    have he : f = g ∘ L := funext fun q => heq q
    have hL : L (a, b) = 0 := by
      change characteristic a b (a, b) = 0
      rw [characteristic_apply]
      ring
    rw [he, ((hg (L p)).hasFDerivAt.comp p L.hasFDerivAt).fderiv]
    exact (fderiv ℝ g (L p)).congr_arg hL |>.trans (map_zero _)

end Apostol.Chapter09.PDE
