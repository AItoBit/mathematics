import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Strang §6.5 — The Finite Element Method
Fourth edition. One-dimensional hat-function assembly and selected exact discretizations.
-/
namespace Strang.Section06_05
open Matrix
open scoped Matrix

/-- On an interval of length h, an affine interpolant has these two local
stiffness coefficients: diagonal 1/h and off-diagonal -1/h. -/
theorem element_energy (h u v : ℝ) (hh : h ≠ 0) :
    h*((v-u)/h)^2 = u^2/h - 2*u*v/h + v^2/h := by
  field_simp
  ring

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

/-- Assembly on four equal elements with homogeneous endpoint values. -/
theorem uniform_dirichlet_assembly :
    let D : Matrix (Fin 4) (Fin 3) ℚ := !![1,0,0; -1,1,0; 0,-1,1; 0,0,-1]
    (4 : ℚ) • (Dᵀ*D) = (!![8,-4,0; -4,8,-4; 0,-4,8] : Mat3) := by
  decide +kernel

/-- Exercise 1. The computed coefficients equal x-x² at every interior node. -/
theorem exercise01 :
    let A : Mat3 := !![8,-4,0; -4,8,-4; 0,-4,8]
    let nodes : Fin 3 → ℚ := ![1/4,1/2,3/4]
    let u : Fin 3 → ℚ := fun i => nodes i - (nodes i)^2
    u = ![3/16,1/4,3/16] ∧ A *ᵥ u = ![1/2,1/2,1/2] := by
  decide +kernel

/-- Exercise 2, nodal solution. It matches (x−x³)/6 at the two interior nodes. -/
theorem exercise02_nodes :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![6,-3; -3,6]
    let nodes : Fin 2 → ℚ := ![1/3,2/3]
    let u : Fin 2 → ℚ := fun i => (nodes i - (nodes i)^3)/6
    u = ![4/81,5/81] ∧ A *ᵥ u = ![1/9,2/9] := by
  decide +kernel

/-- Exercise 3. A half-hat contributes the last diagonal 3 and load 1/3. -/
theorem exercise03 :
    let A : Mat3 := !![6,-3,0; -3,6,-3; 0,-3,3]
    A *ᵥ ![5/9,8/9,1] = ![2/3,2/3,1/3] := by
  decide +kernel

/-- Exercise 4. An off-center hat on intervals 1/4 and 3/4 matches the
exact solution at its interior node. -/
theorem exercise04 :
    (1/(1/4 : ℚ) + 1/(3/4 : ℚ)) * (3/16) = 1 ∧
    (3/16 : ℚ) = 1/4-(1/4)^2 := by
  decide +kernel

/-- Exercise 6. The best coefficient along (1,1,1) is 1/3. -/
theorem exercise06 (t : ℝ) :
    3*t^2/2-t = (3/2)*(t-1/3)^2-1/6 := by
  ring

/-- Exercise 8. The two generalized eigenvectors for the assembled mass
and stiffness matrices have eigenvalues 54/5 and 54. -/
theorem exercise08 :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![6,-3; -3,6]
    let M : Matrix (Fin 2) (Fin 2) ℚ := !![2/9,1/18; 1/18,2/9]
    A *ᵥ ![1,1] = (54/5 : ℚ) • (M *ᵥ ![1,1]) ∧
    A *ᵥ ![1,-1] = (54 : ℚ) • (M *ᵥ ![1,-1]) := by
  decide +kernel

end Strang.Section06_05
