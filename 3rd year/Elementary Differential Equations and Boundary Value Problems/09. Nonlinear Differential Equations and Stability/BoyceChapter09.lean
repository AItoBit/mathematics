import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected results from Chapter 9 of Boyce, DiPrima, and Meade. -/

namespace Boyce.Chapter09

def Equilibrium (F G : ℝ → ℝ → ℝ) (x y : ℝ) : Prop := F x y = 0 ∧ G x y = 0

theorem constant_equilibrium {F G : ℝ → ℝ → ℝ} {x y : ℝ} (h : Equilibrium F G x y)
    (t : ℝ) :
    HasDerivAt (fun _ ↦ x) (F x y) t ∧ HasDerivAt (fun _ ↦ y) (G x y) t := by
  rw [h.1, h.2]
  exact ⟨hasDerivAt_const t x, hasDerivAt_const t y⟩

theorem characteristic_trace_determinant (a b c d r : ℝ) :
    (r-a)*(r-d)-b*c = r^2-(a+d)*r+(a*d-b*c) := by ring

theorem competition_positive_nullclines {a b c d e f x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    Equilibrium (fun u v ↦ u*(a-b*u-c*v)) (fun u v ↦ v*(d-e*u-f*v)) x y ↔
      b*x+c*y=a ∧ e*x+f*y=d := by
  simp only [Equilibrium, mul_eq_zero, hx.ne', hy.ne', false_or]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem predator_prey_coexistence {a α c γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0) :
    Equilibrium (fun x y ↦ x*(a-α*y)) (fun x y ↦ y*(-c+γ*x)) (c/γ) (a/α) := by
  unfold Equilibrium
  constructor <;> field_simp <;> ring

noncomputable def predatorEnergy (a α c γ x y : ℝ) : ℝ :=
  a * Real.log y - α*y + c * Real.log x - γ*x

theorem predator_energy_derivative {x y : ℝ → ℝ} {a α c γ t : ℝ}
    (hx : 0 < x t) (hy : 0 < y t)
    (hX : HasDerivAt x (x t*(a-α*y t)) t)
    (hY : HasDerivAt y (y t*(-c+γ*x t)) t) :
    HasDerivAt (fun s ↦ predatorEnergy a α c γ (x s) (y s)) 0 t := by
  have h := (((((Real.hasDerivAt_log hy.ne').comp t hY).const_mul a).sub
    (hY.const_mul α)).add (((Real.hasDerivAt_log hx.ne').comp t hX).const_mul c)).sub
    (hX.const_mul γ)
  change HasDerivAt (fun s ↦ predatorEnergy a α c γ (x s) (y s)) _ t at h
  convert h using 1
  field_simp [hx.ne', hy.ne']; ring

theorem predator_energy_conserved {x y : ℝ → ℝ} {a α c γ : ℝ}
    (hx : ∀ t, 0 < x t) (hy : ∀ t, 0 < y t)
    (hX : ∀ t, HasDerivAt x (x t*(a-α*y t)) t)
    (hY : ∀ t, HasDerivAt y (y t*(-c+γ*x t)) t) (s t : ℝ) :
    predatorEnergy a α c γ (x s) (y s) = predatorEnergy a α c γ (x t) (y t) := by
  have hd u := predator_energy_derivative (hx u) (hy u) (hX u) (hY u)
  exact is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
    (fun u ↦ (hd u).deriv) s t

theorem quadratic_positive_definite (a b c : ℝ) :
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < a*x^2+b*x*y+c*y^2) ↔
      0 < a ∧ 0 < 4*a*c-b^2 := by
  constructor
  · intro h
    have ha : 0 < a := by simpa using h 1 0 (Or.inl one_ne_zero)
    have hd := h (-b) (2*a) (Or.inr (mul_ne_zero (by norm_num) ha.ne'))
    have he : a*(-b)^2+b*(-b)*(2*a)+c*(2*a)^2 = a*(4*a*c-b^2) := by ring
    rw [he] at hd
    exact ⟨ha, pos_of_mul_pos_right hd ha.le⟩
  · rintro ⟨ha, hd⟩ x y hxy
    have he : 4*a*(a*x^2+b*x*y+c*y^2) = (2*a*x+b*y)^2+(4*a*c-b^2)*y^2 := by ring
    have hpos : 0 < (2*a*x+b*y)^2+(4*a*c-b^2)*y^2 := by
      by_cases hy : y = 0
      · have hx := hxy.resolve_right (not_not.mpr hy)
        have hp : (2:ℝ)*a*x ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hx
        simpa [hy] using sq_pos_of_ne_zero hp
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
    rw [← he] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)

theorem lyapunov_nonincrease {V D : ℝ → ℝ} (hV : ∀ t, HasDerivAt V (D t) t)
    (hD : ∀ t, D t ≤ 0) : Antitone V :=
  antitone_of_deriv_nonpos (fun t ↦ (hV t).differentiableAt)
    (fun t ↦ (hV t).deriv.symm ▸ hD t)

theorem lyapunov_quadratic_bound {V D R : ℝ → ℝ} {m M : ℝ}
    (hm : 0 < m) (hV : ∀ t, HasDerivAt V (D t) t) (hD : ∀ t, D t ≤ 0)
    (hl : ∀ t, m * R t ≤ V t) (hu : V 0 ≤ M * R 0) {t : ℝ} (ht : 0 ≤ t) :
    R t ≤ (M * R 0)/m := by
  apply (le_div_iff₀ hm).mpr
  simpa only [mul_comm] using (hl t).trans (((lyapunov_nonincrease hV hD) ht).trans hu)

theorem pendulum_energy_derivative {x v : ℝ → ℝ} {k d t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-k*Real.sin (x t)-d*v t) t) :
    HasDerivAt (fun s ↦ v s^2/2 + k*(1-Real.cos (x s))) (-d*v t^2) t := by
  have h := ((hv.pow 2).div_const 2).add ((hx.cos.const_sub 1).const_mul k)
  convert h using 1
  ring

theorem radial_identity (x y : ℝ) :
    x*(x+y-x*(x^2+y^2))+y*(-x+y-y*(x^2+y^2)) =
      (x^2+y^2)*(1-(x^2+y^2)) := by ring

theorem unit_circle_trajectory (t : ℝ) :
    let x := Real.cos t
    let y := -Real.sin t
    HasDerivAt Real.cos (x+y-x*(x^2+y^2)) t ∧
      HasDerivAt (fun s ↦ -Real.sin s) (-x+y-y*(x^2+y^2)) t := by
  dsimp only
  rw [neg_sq, Real.cos_sq_add_sin_sq]
  constructor
  · convert Real.hasDerivAt_cos t using 1
    ring
  · convert (Real.hasDerivAt_sin t).neg using 1
    ring

theorem unit_circle_periodic :
    ∀ t : ℝ, (Real.cos (t+2*Real.pi), -Real.sin (t+2*Real.pi)) =
      (Real.cos t, -Real.sin t) := by
  intro t
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The two nonzero Lorenz equilibria use the two signs of u. -/
theorem lorenz_nonzero_equilibrium {b r u : ℝ} (σ : ℝ) (hu : u^2 = b*(r-1)) :
    σ*(u-u) = 0 ∧ r*u-u-u*(r-1) = 0 ∧ u*u-b*(r-1) = 0 := by
  refine ⟨by ring, by ring, ?_⟩
  rw [← sq, hu, sub_self]

end Boyce.Chapter09
