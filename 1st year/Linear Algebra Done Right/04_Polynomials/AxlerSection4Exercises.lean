import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange

/-! # Axler Chapter 4 — Selected exercises -/

namespace Axler.Chapter4.Exercises

open Polynomial
open scoped ComplexConjugate Classical

theorem exercise1a (z : ℂ) : z + conj z = ((2 * z.re : ℝ) : ℂ) := Complex.add_conj z

theorem exercise1h (w z : ℂ) : ‖w * z‖ = ‖w‖ * ‖z‖ := norm_mul w z

theorem exercise2_reverse_triangle (w z : ℂ) : |‖w‖ - ‖z‖| ≤ ‖w - z‖ :=
  abs_norm_sub_norm_le w z

theorem exercise3_real_part_recovers_functional
    {V : Type*} [AddCommGroup V] [Module ℂ V] (φ : V →ₗ[ℂ] ℂ) (v : V) :
    φ v = ((φ v).re : ℂ) - Complex.I * ((φ (Complex.I • v)).re : ℂ) := by
  rw [map_smul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem exercise7_interpolation {F : Type*} [Field F] {m : ℕ}
    (z w : Fin (m + 1) → F) (hz : Function.Injective z) :
    ∃! p : F[X], p.degree < (m + 1 : ℕ) ∧ ∀ i, p.eval (z i) = w i := by
  let s : Finset (Fin (m + 1)) := Finset.univ
  have hinj : Set.InjOn z (s : Set (Fin (m + 1))) := hz.injOn
  refine ⟨Lagrange.interpolate s z w, ?_, ?_⟩
  · have h := (Lagrange.eq_interpolate_iff (r := w) hinj).mpr rfl
    simpa [s] using h
  · intro p hp
    apply (Lagrange.eq_interpolate_iff (r := w) hinj).mp
    simpa [s] using hp

end Axler.Chapter4.Exercises
