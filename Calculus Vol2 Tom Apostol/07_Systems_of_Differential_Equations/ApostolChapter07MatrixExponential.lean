import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing

/-! # Apostol, Calculus II, Chapter 7 — The matrix exponential

Selected results from §§7.5–7.9 and §7.15. We use Mathlib's matrix
operator norm to differentiate matrix-valued functions.
-/

namespace Apostol.Chapter07

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def flow (A : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ := exp (t • A)

theorem flow_zero (A : Matrix ι ι ℝ) : flow A 0 = 1 := by simp [flow]

theorem exponential_add_of_commuting_matrices (A B : Matrix ι ι ℝ) (h : Commute A B) :
    exp (A + B) = exp A * exp B := Matrix.exp_add_of_commute A B h

theorem flow_add (A : Matrix ι ι ℝ) (s t : ℝ) :
    flow A (s + t) = flow A s * flow A t := by
  unfold flow
  rw [add_smul]
  exact exponential_add_of_commuting_matrices _ _ (((Commute.refl A).smul_left s).smul_right t)

theorem flow_mul_flow_neg (A : Matrix ι ι ℝ) (t : ℝ) :
    flow A t * flow A (-t) = 1 := by rw [← flow_add, add_neg_cancel, flow_zero]

theorem flow_invertible (A : Matrix ι ι ℝ) (t : ℝ) : IsUnit (flow A t) :=
  Matrix.isUnit_exp (t • A)

theorem flow_derivative (A : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (flow A) (A * flow A t) t := hasDerivAt_exp_smul_const' A t

theorem homogeneous_matrix_initial_value (A B : Matrix ι ι ℝ) :
    ∃! Y : ℝ → Matrix ι ι ℝ,
      Y 0 = B ∧ ∀ t, HasDerivAt Y (A * Y t) t := by
  refine ⟨fun t => flow A t * B, ⟨by simp [flow_zero], ?_⟩, ?_⟩
  · intro t
    simpa only [mul_assoc] using (flow_derivative A t).mul_const B
  · rintro Y ⟨h0, hY⟩
    have hz (t : ℝ) : HasDerivAt (fun s => flow A (-s) * Y s) 0 t := by
      have he : HasDerivAt (fun s : ℝ => flow A (-s)) (flow A (-t) * (-A)) t := by
        simpa only [flow, smul_neg, neg_smul] using
          (hasDerivAt_exp_smul_const (-A) t)
      convert he.mul (hY t) using 1
      noncomm_ring
    have hc (t : ℝ) : flow A (-t) * Y t = B := by
      have ht := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
        (fun t => (hz t).deriv) t 0
      simpa only [neg_zero, flow_zero, one_mul, h0] using ht
    funext t
    calc
      Y t = flow A t * (flow A (-t) * Y t) := by
        rw [← mul_assoc, flow_mul_flow_neg, one_mul]
      _ = flow A t * B := by rw [hc]

/-- Differentiation in the variation-of-constants formula, for a given primitive. -/
theorem variation_of_constants (A : Matrix ι ι ℝ) (G Q : ℝ → Matrix ι ι ℝ) (t : ℝ)
    (hG : HasDerivAt G (flow A (-t) * Q t) t) :
    HasDerivAt (fun s => flow A s * G s)
      (A * (flow A t * G t) + Q t) t := by
  have hd := (flow_derivative A t).mul hG
  simpa only [← mul_assoc, flow_mul_flow_neg, one_mul, add_comm] using hd

end Apostol.Chapter07
