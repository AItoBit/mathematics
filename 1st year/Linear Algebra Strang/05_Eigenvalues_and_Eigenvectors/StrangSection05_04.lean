import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FinCases

/-! # Strang §5.4 — Differential Equations and the Matrix Exponential
Fourth edition. Exponential modes and the explicit two-state differential system.
-/
namespace Strang.Section05_04
open Matrix
open scoped Matrix

theorem exponential_mode {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (v : n → ℝ) (l : ℝ) (h : A *ᵥ v = l • v)
    (t : ℝ) (i : n) :
    HasDerivAt (fun s => Real.exp (l*s) * v i)
      ((A *ᵥ (Real.exp (l*t) • v)) i) t := by
  have he := (((hasDerivAt_id t).const_mul l).exp).mul_const (v i)
  rw [Matrix.mulVec_smul, h]
  convert he using 1
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]

/-- Exercises 1–2. The constant mode and the decaying mode give the solution
with initial data (3,1). -/
noncomputable def diffusionX (t : ℝ) := 2 + Real.exp (-2*t)
noncomputable def diffusionY (t : ℝ) := 2 - Real.exp (-2*t)

theorem exercise01_eigenmodes :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![-1, 1; 1, -1]
    A *ᵥ ![1, 1] = 0 ∧ A *ᵥ ![1, -1] = ![-2, 2] := by
  decide +kernel

theorem exercise02_initial : diffusionX 0 = 3 ∧ diffusionY 0 = 1 := by
  norm_num [diffusionX, diffusionY]

theorem exercise02_ode (t : ℝ) :
    HasDerivAt diffusionX (-diffusionX t + diffusionY t) t ∧
    HasDerivAt diffusionY (diffusionX t - diffusionY t) t := by
  have he := ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  constructor
  · convert he.const_add 2 using 1
    simp [diffusionX, diffusionY]
    ring
  · convert he.const_sub 2 using 1
    simp [diffusionX, diffusionY]
    ring

/-- The closed-form evolution matrix has eigenvalues 1 and exp(-2t)
in the two independent modes of the diffusion system. -/
noncomputable def diffusionEvolution (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1+Real.exp (-2*t))/2, (1-Real.exp (-2*t))/2;
     (1-Real.exp (-2*t))/2, (1+Real.exp (-2*t))/2]

theorem exercise01_evolution_initial : diffusionEvolution 0 = 1 := by
  have h : diffusionEvolution 0 = (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    norm_num [diffusionEvolution]
  rw [h]
  exact Matrix.one_fin_two.symm

/-- Applying the evolution matrix splits arbitrary initial data into its
constant mean and exponentially decaying difference. -/
theorem diffusion_evolution_apply (t x y : ℝ) :
    diffusionEvolution t *ᵥ ![x,y] =
      ![(x+y)/2 + Real.exp (-2*t)*((x-y)/2),
        (x+y)/2 - Real.exp (-2*t)*((x-y)/2)] := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · change (1+Real.exp (-2*t))/2*x + (1-Real.exp (-2*t))/2*y = (x+y)/2 + Real.exp (-2*t)*((x-y)/2)
    ring
  · change (1-Real.exp (-2*t))/2*x + (1+Real.exp (-2*t))/2*y = (x+y)/2 - Real.exp (-2*t)*((x-y)/2)
    ring

theorem diffusion_general_solution (c d t : ℝ) :
    HasDerivAt (fun s => c + Real.exp (-2*s)*d)
      (-(c + Real.exp (-2*t)*d) + (c - Real.exp (-2*t)*d)) t ∧
    HasDerivAt (fun s => c - Real.exp (-2*s)*d)
      ((c + Real.exp (-2*t)*d) - (c - Real.exp (-2*t)*d)) t := by
  have he := (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).mul_const d
  constructor
  · convert he.const_add c using 1
    simp
    ring
  · convert he.const_sub c using 1
    simp
    ring

end Strang.Section05_04
