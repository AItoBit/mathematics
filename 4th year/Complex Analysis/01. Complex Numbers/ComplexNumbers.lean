import Mathlib.Data.Complex.Trigonometric
import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Ahlfors, Complex Analysis, Chapter 1

Complex arithmetic and absolute value (§1), and the trigonometric
representation and stereographic projection (§2).
-/

open Complex
open scoped ComplexConjugate

namespace Ahlfors.Chapter01

theorem squared_modulus_product (z w : ℂ) :
    normSq (z * w) = normSq z * normSq w :=
  normSq_mul z w

theorem squared_modulus_parallelogram (z w : ℂ) :
    normSq (z + w) + normSq (z - w) = 2 * (normSq z + normSq w) := by
  rw [normSq_add, normSq_sub]
  ring

/-- §1.1. Real and imaginary parts of the reciprocal. -/
theorem reciprocal_components (z : ℂ) :
    (z⁻¹).re = z.re / normSq z ∧ (z⁻¹).im = -z.im / normSq z :=
  ⟨inv_re z, inv_im z⟩

/-- §1.4. The Möbius expression commutes with complex conjugation. -/
theorem conjugate_cayley (z : ℂ) :
    conj ((z - 1) / (z + 1)) = (conj z - 1) / (conj z + 1) := by
  simp

/-- §1.4. The equation involving both the unknown and its conjugate has
exactly one solution when the coefficients have distinct squared moduli. -/
theorem solve_conjugate_linear {a b c : ℂ} (h : normSq a ≠ normSq b) :
    ∃! z : ℂ, a * z + b * conj z + c = 0 := by
  let D : ℂ := (normSq a : ℂ) - normSq b
  have hD : D ≠ 0 := by
    exact sub_ne_zero.mpr (fun he ↦ h (ofReal_injective he))
  have hd : a * conj a - b * conj b = D := by rw [mul_conj, mul_conj]
  let z := (b * conj c - conj a * c) / D
  have hcd : conj D = D := by simp [D]
  refine ⟨z, ?_, ?_⟩
  · change a * ((b * conj c - conj a * c) / D) +
      b * conj ((b * conj c - conj a * c) / D) + c = 0
    simp only [map_div₀, map_sub, map_mul, conj_conj, hcd]
    field_simp
    linear_combination c * hd.symm
  · intro w hw
    have hwc := congrArg (fun x : ℂ ↦ conj x) hw
    simp only [map_add, map_mul, map_zero, conj_conj] at hwc
    have hz : D * w = b * conj c - conj a * c := by
      linear_combination conj a * hw - b * hwc - w * hd
    exact (eq_div_iff hD).2 (by simpa [mul_comm] using hz)

/-- The stereographic inverse parametrizes the unit sphere. -/
theorem stereographic_inverse_on_sphere (z : ℂ) :
    (2 * z.re / (1 + normSq z)) ^ 2 +
      (2 * z.im / (1 + normSq z)) ^ 2 +
      ((normSq z - 1) / (1 + normSq z)) ^ 2 = 1 := by
  have hn : 1 + normSq z ≠ 0 := by linarith [normSq_nonneg z]
  field_simp
  rw [normSq_apply]
  ring

/-- §2.2, exercise 1, the triple-angle identity. -/
theorem cosine_triple (θ : ℝ) :
    Real.cos (3 * θ) = Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2 := by
  rw [show 3 * θ = (θ + θ) + θ by ring, Real.cos_add, Real.cos_add, Real.sin_add]
  ring

end Ahlfors.Chapter01
