import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! Selected results from Chapter 7 of Boyce, DiPrima, and Meade. -/

open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.Operator Matrix BigOperators Interval

namespace Boyce.Chapter07

variable {ι : Type*} [Fintype ι]

/-- A differentiable vector-valued curve solves x' = A(t)x + g(t). -/
def Solves (A : ℝ → Matrix ι ι ℝ) (g x : ℝ → ι → ℝ) : Prop :=
  ∀ t, HasDerivAt x (A t *ᵥ x t + g t) t

theorem superposition {A : ℝ → Matrix ι ι ℝ} {g h x y : ℝ → ι → ℝ}
    (hx : Solves A g x) (hy : Solves A h y) (a b : ℝ) :
    Solves A (fun t ↦ a • g t + b • h t) (fun t ↦ a • x t + b • y t) := by
  intro t
  have hd₁ := (hx t).const_smul a
  have hd₂ := (hy t).const_smul b
  convert hd₁.add hd₂ using 1
  simp only [mulVec_add, mulVec_smul, smul_add]
  abel

theorem difference_of_solutions {A : ℝ → Matrix ι ι ℝ} {g x y : ℝ → ι → ℝ}
    (hx : Solves A g x) (hy : Solves A g y) :
    Solves A (fun _ ↦ 0) (fun t ↦ x t - y t) := by
  intro t
  convert (hx t).sub (hy t) using 1
  simp [Matrix.mulVec_sub]

section MatrixFlow

variable [DecidableEq ι]

theorem initial_coordinates (M : Matrix ι ι ℝ) (h : M.det ≠ 0) (v : ι → ℝ) :
    ∃! c : ι → ℝ, M *ᵥ c = v := by
  have hu := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu) v
  exact ⟨c, hc, fun c' h' ↦ (Matrix.mulVec_injective_iff_isUnit.mpr hu) (h'.trans hc.symm)⟩

/-- Matrix multiplication by a fixed vector, viewed as a continuous linear map in the matrix. -/
noncomputable def applyVector (v : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
  ({ toFun := fun M ↦ M *ᵥ v
     map_add' := fun M N ↦ Matrix.add_mulVec M N v
     map_smul' := fun c M ↦ Matrix.smul_mulVec c M v } :
    Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ)).toContinuousLinearMap

theorem exponential_fundamental_derivative (A : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp (u • A)) (A * exp (t • A)) t :=
  hasDerivAt_exp_smul_const' A t

theorem exponential_fundamental_initial (A : Matrix ι ι ℝ) :
    exp ((0 : ℝ) • A) = 1 := by simp

theorem exponential_fundamental_nonsingular (A : Matrix ι ι ℝ) (t : ℝ) :
    (exp (t • A)).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (NormedSpace.isUnit_exp _))

theorem exponential_fundamental_inverse (A : Matrix ι ι ℝ) (t : ℝ) :
    exp ((-t) • A) = (exp (t • A))⁻¹ := by
  rw [neg_smul, Matrix.exp_neg]

theorem exponential_system_solution (A : Matrix ι ι ℝ) (t₀ : ℝ) (v : ι → ℝ) :
    Solves (fun _ ↦ A) (fun _ ↦ 0) (fun t ↦ exp ((t-t₀) • A) *ᵥ v) := by
  intro t
  have hd := (exponential_fundamental_derivative A (t-t₀)).scomp t
    ((hasDerivAt_id t).sub_const t₀)
  have hv := (applyVector v).hasFDerivAt.comp_hasDerivAt t hd
  simp only [one_smul] at hv
  change HasDerivAt (fun t ↦ exp ((t-t₀) • A) *ᵥ v)
    ((A * exp ((t-t₀) • A)) *ᵥ v) t at hv
  simpa only [add_zero, Matrix.mulVec_mulVec] using hv

theorem constant_homogeneous_ivp (A : Matrix ι ι ℝ) (t₀ : ℝ) (v : ι → ℝ) :
    ∃! x : ℝ → ι → ℝ, x t₀ = v ∧ Solves (fun _ ↦ A) (fun _ ↦ 0) x := by
  let y : ℝ → ι → ℝ := fun t ↦ exp ((t-t₀) • A) *ᵥ v
  have hy : Solves (fun _ ↦ A) (fun _ ↦ 0) y := exponential_system_solution A t₀ v
  have hy₀ : y t₀ = v := by simp [y]
  refine ⟨y, ⟨hy₀, hy⟩, ?_⟩
  intro x hx
  let L := A.mulVecLin.toContinuousLinearMap
  exact ODE_solution_unique_univ (s := fun _ ↦ Set.univ) (v := fun _ z ↦ A *ᵥ z)
    (fun _ ↦ L.lipschitzWith.lipschitzOnWith)
    (fun t ↦ ⟨by simpa only [add_zero] using hx.2 t, Set.mem_univ _⟩)
    (fun t ↦ ⟨by simpa only [add_zero] using hy t, Set.mem_univ _⟩)
    (hx.1.trans hy₀.symm)

end MatrixFlow

theorem real_eigenmode {A : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ}
    (hv : A *ᵥ v = r • v) :
    Solves (fun _ ↦ A) (fun _ ↦ 0) (fun t ↦ Real.exp (r*t) • v) := by
  intro t
  have hd := (((hasDerivAt_id t).const_mul r).exp).smul_const v
  change HasDerivAt (fun t ↦ Real.exp (r*t) • v) _ t at hd
  convert hd using 1
  rw [Matrix.mulVec_smul, hv, add_zero, smul_smul]
  simp [id_eq]

/-- The length-two generalized eigenvector formula for a repeated eigenvalue. -/
theorem jordan_chain_mode {A : Matrix ι ι ℝ} {r : ℝ} {v w : ι → ℝ}
    (hv : A *ᵥ v = r • v) (hw : A *ᵥ w = r • w + v) :
    Solves (fun _ ↦ A) (fun _ ↦ 0) (fun t ↦ Real.exp (r*t) • (w + t • v)) := by
  intro t
  have h₁ := ((hasDerivAt_id t).const_mul r).exp
  have h₂ := ((hasDerivAt_id t).smul_const v).const_add w
  have hd := h₁.smul h₂
  change HasDerivAt (fun t ↦ Real.exp (r*t) • (w + t • v)) _ t at hd
  convert hd using 1
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hv, hw, add_zero]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq, mul_one, one_mul]
  ring

/-- Real and imaginary parts solve a real system after scalar extension. -/
theorem real_imaginary_parts {A : ℝ → Matrix ι ι ℝ} {z : ℝ → ι → ℂ}
    (hz : ∀ t i, HasDerivAt (fun u ↦ z u i) (((A t).map Complex.ofReal *ᵥ z t) i) t) :
    Solves A (fun _ ↦ 0) (fun t i ↦ (z t i).re) ∧
      Solves A (fun _ ↦ 0) (fun t i ↦ (z t i).im) := by
  constructor
  · intro t
    rw [hasDerivAt_pi]
    intro i
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hz t i)
    simpa [Matrix.mulVec, dotProduct, Complex.mul_re, Function.comp_def] using h
  · intro t
    rw [hasDerivAt_pi]
    intro i
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hz t i)
    simpa [Matrix.mulVec, dotProduct, Complex.mul_im, Function.comp_def] using h

/-- Variation of parameters with the coefficient curve and its derivative supplied. -/
theorem variation_of_parameters {A Φ : ℝ → Matrix ι ι ℝ} {g c c' : ℝ → ι → ℝ}
    (hΦ : ∀ t i j, HasDerivAt (fun s ↦ Φ s i j) ((A t * Φ t) i j) t)
    (hc : ∀ t, HasDerivAt c (c' t) t)
    (hg : ∀ t, Φ t *ᵥ c' t = g t) :
    Solves A g (fun t ↦ Φ t *ᵥ c t) := by
  intro t
  rw [hasDerivAt_pi]
  intro i
  have hd := HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) ↦
    (hΦ t i j).mul (hasDerivAt_pi.mp (hc t) j))
  change HasDerivAt (fun t ↦ (Φ t *ᵥ c t) i) _ t at hd
  convert hd using 1
  change (A t *ᵥ (Φ t *ᵥ c t) + g t) i = _
  rw [Matrix.mulVec_mulVec, ← hg t]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

theorem variation_of_parameters_integral [DecidableEq ι]
    {A Φ : ℝ → Matrix ι ι ℝ} {g : ℝ → ι → ℝ}
    (hΦ : ∀ t i j, HasDerivAt (fun s ↦ Φ s i j) ((A t * Φ t) i j) t)
    (hdet : ∀ t, (Φ t).det ≠ 0)
    (hcont : Continuous (fun t ↦ (Φ t)⁻¹ *ᵥ g t))
    (t₀ : ℝ) (c₀ : ι → ℝ) :
    Solves A g (fun t ↦ Φ t *ᵥ (c₀ + ∫ s in t₀..t, (Φ s)⁻¹ *ᵥ g s)) := by
  apply variation_of_parameters (c' := fun t ↦ (Φ t)⁻¹ *ᵥ g t) hΦ
  · intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t₀ t)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add c₀
  · intro t
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t)),
      Matrix.one_mulVec]

theorem fundamental_matrix_initial_value [DecidableEq ι] {A Φ : ℝ → Matrix ι ι ℝ}
    (hΦ : ∀ t i j, HasDerivAt (fun s ↦ Φ s i j) ((A t * Φ t) i j) t)
    (t₀ : ℝ) (v : ι → ℝ) (hdet : (Φ t₀).det ≠ 0) :
    let x := fun t ↦ Φ t *ᵥ ((Φ t₀)⁻¹ *ᵥ v)
    x t₀ = v ∧ Solves A (fun _ ↦ 0) x := by
  refine ⟨?_, variation_of_parameters (c' := fun _ ↦ 0) hΦ
    (fun t ↦ hasDerivAt_const t _) (fun t ↦ Matrix.mulVec_zero _)⟩
  change Φ t₀ *ᵥ ((Φ t₀)⁻¹ *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

end Boyce.Chapter07
