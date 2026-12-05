import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Apostol, Calculus II, Chapter 8: scalar fields

Selected results on directional derivatives, gradients, the mean value theorem on
a segment, level curves, and symmetry of the second derivative.
-/

namespace Apostol.Chapter08.ScalarFields

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x v : E} {L : E →L[ℝ] ℝ}

/-- The derivative of a scalar field along an affine line is its total derivative
applied to the direction of that line. -/
theorem hasDerivAt_along_line {t : ℝ}
    (hf : HasFDerivAt f L (x + t • v)) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (L v) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact hf.comp_hasDerivAt t hline

/-- The directional derivative depends linearly on the direction. -/
theorem directional_deriv_add (hf : HasFDerivAt f L x) (u v : E) :
    deriv (fun t : ℝ => f (x + t • (u + v))) 0 =
      deriv (fun t : ℝ => f (x + t • u)) 0 +
        deriv (fun t : ℝ => f (x + t • v)) 0 := by
  rw [(hasDerivAt_along_line (x := x) (v := u + v) (t := 0) (by simpa using hf)).deriv,
    (hasDerivAt_along_line (x := x) (v := u) (t := 0) (by simpa using hf)).deriv,
    (hasDerivAt_along_line (x := x) (v := v) (t := 0) (by simpa using hf)).deriv,
    map_add]

/-- The endpoint increment is a directional derivative at an interior point of the segment. -/
theorem exists_segment_mean_value
    (hc : ContinuousOn (fun t : ℝ => f (x + t • v)) (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • v)) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, fderiv ℝ f (x + t • v) v = f (x + v) - f x := by
  obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope (fun t : ℝ => f (x + t • v))
    (show (0 : ℝ) < 1 from zero_lt_one) hc
    (fun t ht => (hasDerivAt_along_line (hd t ht).hasFDerivAt).differentiableAt.differentiableWithinAt)
  refine ⟨t, ht, ?_⟩
  rw [← (hasDerivAt_along_line (hd t ht).hasFDerivAt).deriv]
  simpa using heq

/-- A velocity vector of a differentiable curve in a level set lies in the kernel
of the total derivative. -/
theorem level_curve_velocity {γ : ℝ → E} {t c : ℝ}
    (hγ : HasDerivAt γ v t) (hf : HasFDerivAt f L (γ t))
    (hlevel : ∀ s, f (γ s) = c) : L v = 0 := by
  have hcomp : HasDerivAt (fun s => f (γ s)) (L v) t := hf.comp_hasDerivAt t hγ
  have heq : (fun s => f (γ s)) = fun _ : ℝ => c := funext hlevel
  rw [heq] at hcomp
  exact hcomp.unique (hasDerivAt_const t c)

/-- The second total derivative is symmetric under the sufficient hypothesis of
continuous second differentiability. -/
theorem second_derivative_swap (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
  hf.isSymmSndFDerivAt (by simp) u v

end NormedSpace

section InnerProductSpace

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {x v g : E}

/-- The directional derivative is the inner product with the gradient. -/
theorem directional_deriv_eq_inner_gradient (hf : HasGradientAt f g x) :
    deriv (fun t : ℝ => f (x + t • v)) 0 = ⟪g, v⟫_ℝ := by
  have hd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt.differentiableAt.hasFDerivAt
  rw [(hasDerivAt_along_line hd).deriv, hf.fderiv_apply]

/-- The gradient is orthogonal to the velocity of a curve in a level set. -/
theorem inner_gradient_velocity_eq_zero {γ : ℝ → E} {t c : ℝ}
    (hγ : HasDerivAt γ v t) (hf : HasGradientAt f g (γ t))
    (hlevel : ∀ s, f (γ s) = c) : ⟪g, v⟫_ℝ = 0 := by
  rw [← hf.fderiv_apply]
  exact level_curve_velocity hγ hf.hasFDerivAt.differentiableAt.hasFDerivAt hlevel

end InnerProductSpace

end Apostol.Chapter08.ScalarFields
