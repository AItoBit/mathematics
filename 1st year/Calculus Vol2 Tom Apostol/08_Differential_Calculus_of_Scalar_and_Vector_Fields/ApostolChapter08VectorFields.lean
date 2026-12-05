import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Apostol, Calculus II, Chapter 8: vector fields

Selected results on uniqueness and continuity, the total derivative of a
composition, and the matrix form of the chain rule in arbitrary finite bases.
-/

namespace Apostol.Chapter08.VectorFields

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : E → F} {g : F → G} {x : E}

/-- The total derivative of a vector field is unique. -/
theorem total_derivative_unique {L M : E →L[ℝ] F}
    (hL : HasFDerivAt f L x) (hM : HasFDerivAt f M x) : L = M :=
  hL.fderiv.symm.trans hM.fderiv

/-- A vector field with a total derivative is continuous at the same point. -/
theorem continuousAt_of_total_derivative {L : E →L[ℝ] F}
    (hf : HasFDerivAt f L x) : ContinuousAt f x :=
  hf.continuousAt

/-- The total derivative of a composition is the composition of total derivatives. -/
theorem total_derivative_comp (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) :
    fderiv ℝ (g ∘ f) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) :=
  (hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

/-- In chosen bases, the Jacobian entry in row `j` and column `i` is coordinate
`j` of the derivative in the direction of basis vector `i`. -/
theorem jacobian_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (b : Module.Basis ι ℝ E) (c : Module.Basis κ ℝ F) (i : ι) (j : κ) :
    LinearMap.toMatrix b c (fderiv ℝ f x).toLinearMap j i =
      c.repr (fderiv ℝ f x (b i)) j := by
  exact LinearMap.toMatrix_apply b c _ j i

/-- The Jacobian of a composition is the product of the two Jacobian matrices,
with the outer derivative evaluated at the image of the point. -/
theorem jacobian_comp {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Finite μ] [DecidableEq κ]
    (b : Module.Basis ι ℝ E) (c : Module.Basis κ ℝ F) (d : Module.Basis μ ℝ G)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    LinearMap.toMatrix b d (fderiv ℝ (g ∘ f) x).toLinearMap =
      LinearMap.toMatrix c d (fderiv ℝ g (f x)).toLinearMap *
        LinearMap.toMatrix b c (fderiv ℝ f x).toLinearMap := by
  rw [total_derivative_comp hf hg]
  exact LinearMap.toMatrix_comp b c d _ _

end Apostol.Chapter08.VectorFields
