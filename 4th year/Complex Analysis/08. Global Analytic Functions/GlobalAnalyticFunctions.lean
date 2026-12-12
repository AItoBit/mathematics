import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.Norm
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Ahlfors, Complex Analysis, Chapter 8

The identity principle behind uniqueness of analytic continuation, and the
coefficient equations for the Airy equation (w'' = zw).
-/

open Set Filter
open scoped Topology

namespace Ahlfors.Chapter08

/-- Two analytic representatives on a connected domain agree there when
their coincidence set accumulates at a point of the domain. -/
theorem analytic_continuation_unique {U : Set ℂ} {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hU : IsPreconnected U) (hz : z₀ ∈ U)
    (he : ∃ᶠ z in 𝓝[≠] z₀, f z = g z) : EqOn f g U :=
  hf.eqOn_of_preconnected_of_frequently_eq hg hU hz he

/-- The formal coefficient equations obtained by matching the coefficients of
(z^n) in (w'' = zw). -/
def AiryRecurrence (a : ℕ → ℂ) : Prop :=
  a 2 = 0 ∧ ∀ n : ℕ, ((n : ℂ) + 3) * ((n : ℂ) + 2) * a (n + 3) = a n

/-- Section 4.1, Exercise 1. The two free coefficients are the constant
and linear terms. -/
noncomputable def airyCoefficients (a₀ a₁ : ℂ) : ℕ → ℂ
  | 0 => a₀
  | 1 => a₁
  | 2 => 0
  | n + 3 => airyCoefficients a₀ a₁ n / (((n : ℂ) + 3) * ((n : ℂ) + 2))

theorem airy_coefficients_recurrence (a₀ a₁ : ℂ) :
    AiryRecurrence (airyCoefficients a₀ a₁) := by
  refine ⟨rfl, fun n ↦ ?_⟩
  have h₃ : (n : ℂ) + 3 ≠ 0 := by norm_cast
  have h₂ : (n : ℂ) + 2 ≠ 0 := by norm_cast
  rw [airyCoefficients]
  field_simp

/-- The formal solution is uniquely fixed by its first two coefficients. -/
theorem airy_coefficients_unique {a : ℕ → ℂ} (ha : AiryRecurrence a) :
    a = airyCoefficients (a 0) (a 1) := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact ha.1
    | n + 3 =>
      have h₃ : (n : ℂ) + 3 ≠ 0 := by norm_cast
      have h₂ : (n : ℂ) + 2 ≠ 0 := by norm_cast
      rw [airyCoefficients, ← ih n (by omega)]
      apply (eq_div_iff (mul_ne_zero h₃ h₂)).mpr
      simpa only [mul_comm (a (n + 3))] using ha.2 n

/-- The two standard formal solutions are linearly independent, as seen
by evaluating their constant and linear coefficients. -/
theorem airy_standard_independent (c d : ℂ)
    (h : ∀ n, c * airyCoefficients 1 0 n + d * airyCoefficients 0 1 n = 0) :
    c = 0 ∧ d = 0 := by
  exact ⟨by simpa [airyCoefficients] using h 0, by simpa [airyCoefficients] using h 1⟩

end Ahlfors.Chapter08
