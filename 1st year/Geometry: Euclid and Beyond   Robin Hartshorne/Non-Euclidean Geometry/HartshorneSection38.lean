import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Hartshorne §38 — Circles determined by three conditions

Existence and uniqueness of the normalized Cartesian circle equation through three noncollinear
points. Its coefficients are (u, v, w) in x² + y² + ux + vy + w = 0.
-/

namespace Hartshorne.Section38

theorem three_points_determine_coefficients
    (x₁ y₁ x₂ y₂ x₃ y₃ u v w U V W : ℝ)
    (hnt : (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁) ≠ 0)
    (h₁ : x₁^2 + y₁^2 + u*x₁ + v*y₁ + w = 0)
    (h₂ : x₂^2 + y₂^2 + u*x₂ + v*y₂ + w = 0)
    (h₃ : x₃^2 + y₃^2 + u*x₃ + v*y₃ + w = 0)
    (H₁ : x₁^2 + y₁^2 + U*x₁ + V*y₁ + W = 0)
    (H₂ : x₂^2 + y₂^2 + U*x₂ + V*y₂ + W = 0)
    (H₃ : x₃^2 + y₃^2 + U*x₃ + V*y₃ + W = 0) :
    u = U ∧ v = V ∧ w = W := by
  let D := (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)
  have hu : D * (u - U) = 0 := by
    dsimp [D]
    linear_combination (y₃ - y₁) * (h₂ - H₂ - h₁ + H₁) -
      (y₂ - y₁) * (h₃ - H₃ - h₁ + H₁)
  have hv : D * (v - V) = 0 := by
    dsimp [D]
    linear_combination (x₂ - x₁) * (h₃ - H₃ - h₁ + H₁) -
      (x₃ - x₁) * (h₂ - H₂ - h₁ + H₁)
  have eu : u = U := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hnt)
  have ev : v = V := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hnt)
  refine ⟨eu, ev, sub_eq_zero.mp ?_⟩
  rw [eu, ev] at h₁
  linear_combination h₁ - H₁

theorem three_points_have_circle_equation (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ)
    (hnt : (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁) ≠ 0) :
    ∃ u v w : ℝ,
      x₁^2 + y₁^2 + u*x₁ + v*y₁ + w = 0 ∧
      x₂^2 + y₂^2 + u*x₂ + v*y₂ + w = 0 ∧
      x₃^2 + y₃^2 + u*x₃ + v*y₃ + w = 0 := by
  let D := (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)
  let b₂ := x₁^2 + y₁^2 - (x₂^2 + y₂^2)
  let b₃ := x₁^2 + y₁^2 - (x₃^2 + y₃^2)
  let u := (b₂ * (y₃ - y₁) - b₃ * (y₂ - y₁)) / D
  let v := ((x₂ - x₁) * b₃ - (x₃ - x₁) * b₂) / D
  let w := -(x₁^2 + y₁^2 + u*x₁ + v*y₁)
  have hd : D ≠ 0 := hnt
  have h₂ : u * (x₂ - x₁) + v * (y₂ - y₁) = b₂ := by
    dsimp only [u, v]
    field_simp
    dsimp [D]
    ring
  have h₃ : u * (x₃ - x₁) + v * (y₃ - y₁) = b₃ := by
    dsimp only [u, v]
    field_simp
    dsimp [D]
    ring
  refine ⟨u, v, w, ?_, ?_, ?_⟩
  · exact add_neg_cancel _
  · dsimp only [w]
    dsimp only [b₂] at h₂
    linear_combination h₂
  · dsimp only [w]
    dsimp only [b₃] at h₃
    linear_combination h₃

end Hartshorne.Section38
