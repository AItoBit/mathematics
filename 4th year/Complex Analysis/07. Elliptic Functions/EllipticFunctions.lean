import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-! # Ahlfors, Complex Analysis, Chapter 7 -/

open Function Set
open scoped Matrix

namespace Ahlfors.Chapter07

/-- Section 1.1: the exponential parameter for a nonzero real period. -/
theorem factors_through_exponential {f : ℂ → ℂ} {h : ℝ} (hh : h ≠ 0)
    (hf : Periodic f (h : ℂ)) :
    ∃ g : ℂ → ℂ, ∀ z, g (Periodic.qParam h z) = f z :=
  ⟨Periodic.cuspFunction h f, Periodic.eq_cuspFunction hh hf⟩

/-- Section 2.1: the integral span of two periods consists of periods. -/
theorem period_int_combination {f : ℂ → ℂ} {ω₁ ω₂ : ℂ}
    (h₁ : Periodic f ω₁) (h₂ : Periodic f ω₂) (m n : ℤ) :
    Periodic f (m • ω₁ + n • ω₂) :=
  (h₁.zsmul m).add_period (h₂.zsmul n)

/-- The parallelogram reduction and Liouville argument for a pole-free
doubly periodic function. The spanning hypothesis specifies that the
two periods generate the complex plane over the reals. -/
theorem entire_doubly_periodic_constant {f : ℂ → ℂ} {ω₁ ω₂ : ℂ}
    (hf : Differentiable ℂ f) (h₁ : Periodic f ω₁) (h₂ : Periodic f ω₂)
    (hspan : ∀ z : ℂ, ∃ x y : ℝ, z = x • ω₁ + y • ω₂) :
    ∃ a : ℂ, ∀ z, f z = a := by
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let p : ℝ × ℝ → ℂ := fun xy ↦ xy.1 • ω₁ + xy.2 • ω₂
  have hp : Continuous p :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hk : IsCompact ((f ∘ p) '' K) :=
    (isCompact_Icc.prod isCompact_Icc).image (hf.continuous.comp hp)
  apply hf.exists_const_forall_eq_of_bounded
  apply hk.isBounded.subset
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, y, he⟩ := hspan z
  refine ⟨(Int.fract x, Int.fract y),
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
  have hz : p (Int.fract x, Int.fract y) + (⌊x⌋ • ω₁ + ⌊y⌋ • ω₂) = z := by
    rw [he]
    change (x - (⌊x⌋ : ℝ)) • ω₁ + (y - (⌊y⌋ : ℝ)) • ω₂ +
      (⌊x⌋ • ω₁ + ⌊y⌋ • ω₂) = x • ω₁ + y • ω₂
    rw [sub_smul, sub_smul, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
    abel
  exact ((period_int_combination h₁ h₂ ⌊x⌋ ⌊y⌋ (p (Int.fract x, Int.fract y))).symm.trans
    (congrArg f hz))

/-- The algebraic collinearity step in the determinant identity of
Section 3.3, Exercise 7. The two secant relations encode a shared slope. -/
theorem addition_determinant_of_secants {x₁ x₂ x₃ y₁ y₂ y₃ m : ℂ}
    (h₂ : y₂ - y₁ = m * (x₂ - x₁))
    (h₃ : y₃ - y₁ = m * (x₃ - x₁)) :
    Matrix.det !![x₁, y₁, 1; x₂, y₂, 1; x₃, y₃, 1] = 0 := by
  simp [Matrix.det_fin_three]
  
  linear_combination (x₃ - x₁) * h₂.symm + (x₂ - x₁) * h₃

end Ahlfors.Chapter07
