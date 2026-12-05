import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring.RingNF

/-! # Strang §7.4 — Iterative Methods for Ax = b
Fourth edition. Stationary iterations, geometric error decay, and selected problems.
-/
namespace Strang.Section07_04
open Matrix Filter
open scoped Matrix Topology

/-- For A=S-T, a solution of Ax=b is a fixed point of the split update Sx=Tx+b. -/
theorem split_fixed_point {R m n : Type*} [Ring R] [Fintype n]
    (S T : Matrix m n R) (b : m → R) (x : n → R) :
    (S-T) *ᵥ x = b ↔ S *ᵥ x = T *ᵥ x + b := by
  rw [Matrix.sub_mulVec, sub_eq_iff_eq_add, add_comm b]

/-- After k stationary steps, the error is M^k applied to the initial error. -/
theorem stationary_error {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (c x : n → R) (u : ℕ → n → R)
    (h : ∀ k, u (k+1) = M *ᵥ u k + c) (hx : M *ᵥ x + c = x) (k : ℕ) :
    u k-x = M^k *ᵥ (u 0-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      u (k+1)-x = (M *ᵥ u k + c) - (M *ᵥ x + c) := by
        rw [h, hx]
      _ = M *ᵥ (u k-x) := by rw [add_sub_add_right_eq_sub, Matrix.mulVec_sub]
      _ = M^(k+1) *ᵥ (u 0-x) := by rw [ih, Matrix.mulVec_mulVec, pow_succ']

/-- The coefficient of any error mode with |λ|<1 decays to zero. -/
theorem scalar_mode_converges (l c : ℝ) (h : |l| < 1) :
    Tendsto (fun k : ℕ => c*l^k) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).const_mul c

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℚ

def jacobi : Mat3 := !![0,1/2,0; 1/2,0,1/2; 0,1/2,0]
def gaussSeidel : Mat3 := !![0,1/2,0; 0,1/4,1/2; 0,1/8,1/4]

/-- Exercise 1, iteration matrices. Verify the two triangular solves
D J = -L-U and (D+L) G = -U. -/
theorem exercise01_matrices :
    (!![2,0,0; 0,2,0; 0,0,2] : Mat3)*jacobi = !![0,1,0; 1,0,1; 0,1,0] ∧
    (!![2,0,0; -1,2,0; 0,-1,2] : Mat3)*gaussSeidel = !![0,1,0; 0,0,1; 0,0,0] := by
  decide +kernel

/-- Exercise 1, characteristic equations. The Jacobi spectral radius is
√(1/2), and Gauss–Seidel has eigenvalues 0, 0, and 1/2. -/
theorem exercise01_characteristic (l : ℚ) :
    (jacobi - l • (1 : Mat3)).det = -l*(l^2-1/2) ∧
    (gaussSeidel - l • (1 : Mat3)).det = l^2*(1/2-l) := by
  constructor
  · simp [jacobi, Matrix.det_fin_three, Matrix.cons_val]
    ring
  · simp [gaussSeidel, Matrix.det_fin_three, Matrix.cons_val]
    ring

/-- Exercises 2–3. The sine mode identity at an interior point.
With zero endpoint samples this gives the stated stencil eigenvalues. -/
theorem sine_mode_stencil (t h : ℝ) :
    (Real.sin (t-h) + Real.sin (t+h))/2 = Real.cos h*Real.sin t ∧
    2*Real.sin t - Real.sin (t-h) - Real.sin (t+h) =
      (2-2*Real.cos h)*Real.sin t := by
  rw [Real.sin_sub, Real.sin_add]
  constructor <;> ring

end Strang.Section07_04
