import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Hartshorne §34 — Neutral geometry

Angle-defect arithmetic for a triangle cut by a segment from a vertex.
-/

namespace Hartshorne.Section34

noncomputable def defect (a b c : ℝ) : ℝ := Real.pi - (a + b + c)

theorem defect_split (a₁ a₂ b c d₁ d₂ : ℝ)
    (hd : d₁ + d₂ = Real.pi) :
    defect (a₁ + a₂) b c = defect a₁ b d₁ + defect a₂ d₂ c := by
  unfold defect
  linarith

theorem zero_defect_of_nonnegative_parts (a₁ a₂ b c d₁ d₂ : ℝ)
    (hd : d₁ + d₂ = Real.pi)
    (h : defect (a₁ + a₂) b c = 0)
    (h₁ : 0 ≤ defect a₁ b d₁) (h₂ : 0 ≤ defect a₂ d₂ c) :
    defect a₁ b d₁ = 0 ∧ defect a₂ d₂ c = 0 := by
  have hs := defect_split a₁ a₂ b c d₁ d₂ hd
  constructor <;> linarith

end Hartshorne.Section34
